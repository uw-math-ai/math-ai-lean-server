//! Global `BuildGate` and `BuildManager`: pre-build RAM shedding (`plan_pre_build_shed`),
//! warm-LSP PID preservation (`notify_if_warm(..., close_open_files=true)`), blocking `/build`
//! and async `/builds` (`202` / `wait=true` `200`), idempotent cancel, and total queue+run timeout (`P1-5`).

use crate::host::{monotonic_ms, utc_now_iso8601};
use crate::lsp_proc::WATCHED_FILE_CHANGED;
use crate::pool::LspPool;
use crate::projects::{ProjectManager, build_mount_plan_with_promoted_root, overlay_import_graph};
use crate::sandbox::{
    ProcessGroupGuard, Sandbox, apply_fs_ops, copy_dir_cow, kill_process_group,
    list_layer_dir_from_map, terminate_tokio_child, write_file_atomic,
};
use crate::workspaces::{WorkspaceRecord, purge_module_artifacts, scan_workspace_import_graph};
use lean_kernel::imports::{
    artifact_relpaths_for_module, compute_reverse_import_closure, module_to_rel_stem,
    relpath_to_module,
};
use lean_kernel::mount::DirRole;
use lean_kernel::scheduler::{BuildAdmission, HostMemSnapshot, ResourceScheduler};
use lean_kernel::sizing::plan_pre_build_shed;
use lean_kernel::types::{ApiError, BuildId, RelPath};
use lean_kernel::validation::LeanModuleName;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex as StdMutex};
use std::time::{Duration, Instant};
use tokio::io::AsyncReadExt;
use tokio::sync::{Mutex as TokioMutex, Notify, Semaphore};

const MAX_BUILD_LOG_BYTES: usize = 64 * 1024 * 1024;

/// Memory reader returning `(total_bytes, available_bytes)`.
pub use crate::host::MemoryReader;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuildState {
    Queued,
    Running,
    Succeeded,
    Failed,
    Cancelled,
}

impl BuildState {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Queued => "queued",
            Self::Running => "running",
            Self::Succeeded => "succeeded",
            Self::Failed => "failed",
            Self::Cancelled => "cancelled",
        }
    }

    pub const fn is_terminal(self) -> bool {
        matches!(self, Self::Succeeded | Self::Failed | Self::Cancelled)
    }
}

struct BuildJobInner {
    state: BuildState,
    exit_code: Option<i32>,
    reason: Option<String>,
    cancel_requested: bool,
    child_pid: Option<u32>,
    started_at: Option<String>,
    finished_at: Option<String>,
    elapsed_s: Option<f64>,
    invalidated: Option<Value>,
    pre_build_shed: (usize, usize),
    lean_threads: Option<usize>,
}

/// Live record for an in-flight or completed build.
pub struct BuildJob {
    pub build_id: BuildId,
    pub workspace_id: String,
    pub project_name: String,
    pub targets: Vec<String>,
    pub log_path: PathBuf,
    pub created_at: String,
    inner: StdMutex<BuildJobInner>,
    done: Notify,
}

impl BuildJob {
    pub fn snapshot_json(&self) -> Value {
        let st = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        let state_s = st.state.as_str();
        let mut obj = json!({
            "ok": st.state == BuildState::Succeeded,
            "build_id": self.build_id.as_str(),
            "workspace_id": self.workspace_id,
            "project": self.project_name,
            "state": state_s,
            "status": state_s,
            "targets": self.targets,
            "exit_code": st.exit_code,
            "reason": st.reason,
            "created_at": self.created_at,
            "started_at": st.started_at,
            "finished_at": st.finished_at,
            "elapsed_s": st.elapsed_s,
            "pre_build_shed": {
                "closed_files": st.pre_build_shed.0,
                "evicted_sessions": st.pre_build_shed.1,
            },
        });
        if let Some(ref inv) = st.invalidated
            && let Some(map) = obj.as_object_mut()
        {
            map.insert("invalidated".to_owned(), inv.clone());
        }
        if let Some(threads) = st.lean_threads
            && let Some(map) = obj.as_object_mut()
        {
            map.insert("lean_threads".to_owned(), json!(threads));
        }
        obj
    }

    pub fn is_terminal(&self) -> bool {
        self.inner
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .state
            .is_terminal()
    }

    async fn wait_terminal(&self) {
        loop {
            // P1-1: Pin & enable `notified` BEFORE checking `is_terminal()`!
            let notified = self.done.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();
            if self.is_terminal() {
                break;
            }
            notified.await;
        }
    }
}

/// Request options for starting a workspace build.
#[derive(Debug, Clone)]
pub struct BuildRequest {
    pub targets: Vec<String>,
    pub old: bool,
    pub timeout_s: f64,
    pub invalidate_dependents_of: Option<Vec<String>>,
    pub lean_threads: Option<usize>,
}

struct ActiveBuildGuard {
    counter: Arc<AtomicUsize>,
    notify: Arc<Notify>,
}

impl Drop for ActiveBuildGuard {
    fn drop(&mut self) {
        self.counter.fetch_sub(1, Ordering::AcqRel);
        self.notify.notify_waiters();
    }
}

/// Coordinates bounded concurrent builds, pre-build RAM shedding, log capture, and cancellation.
pub struct BuildManager {
    builds_dir: PathBuf,
    gate: Arc<Semaphore>,
    explicit_build_slots: Option<usize>,
    effective_cpus: usize,
    shed_lock: TokioMutex<()>,
    admit_lock: TokioMutex<()>,
    admit_notify: Arc<Notify>,
    active_builds: Arc<AtomicUsize>,
    max_retained: usize,
    headroom_mb: u64,
    jobs: StdMutex<HashMap<String, Arc<BuildJob>>>,
    order: StdMutex<VecDeque<String>>,
    queued_order: StdMutex<VecDeque<String>>,
    sandbox: Sandbox,
    lsp_pool: Arc<LspPool>,
    project_manager: Arc<ProjectManager>,
    scheduler: Arc<StdMutex<ResourceScheduler>>,
    memory_reader: MemoryReader,
}

/// RAII guard cancelling a blocking build if the caller future is dropped (e.g. HTTP disconnect).
struct CancelBuildOnDrop {
    mgr: Arc<BuildManager>,
    build_id: String,
    armed: bool,
}

impl Drop for CancelBuildOnDrop {
    fn drop(&mut self) {
        if self.armed {
            let _ = self.mgr.cancel(&self.build_id, "client_disconnected");
        }
    }
}

impl BuildManager {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        work_root: &Path,
        build_slots: usize,
        explicit_build_slots: Option<usize>,
        effective_cpus: usize,
        max_retained: usize,
        headroom_mb: u64,
        sandbox: Sandbox,
        lsp_pool: Arc<LspPool>,
        project_manager: Arc<ProjectManager>,
        scheduler: Arc<StdMutex<ResourceScheduler>>,
        memory_reader: MemoryReader,
    ) -> Result<Self, ApiError> {
        let builds_dir = work_root.join("builds");
        fs::create_dir_all(&builds_dir).map_err(|e| {
            ApiError::server_error(
                500,
                "builds_dir_init_failed",
                false,
                format!("failed creating {}: {e}", builds_dir.display()),
            )
        })?;
        Ok(Self {
            builds_dir,
            gate: Arc::new(Semaphore::new(build_slots.max(1))),
            explicit_build_slots,
            effective_cpus: effective_cpus.max(1),
            shed_lock: TokioMutex::new(()),
            admit_lock: TokioMutex::new(()),
            admit_notify: Arc::new(Notify::new()),
            active_builds: Arc::new(AtomicUsize::new(0)),
            max_retained: max_retained.max(16),
            headroom_mb,
            jobs: StdMutex::new(HashMap::new()),
            order: StdMutex::new(VecDeque::new()),
            queued_order: StdMutex::new(VecDeque::new()),
            sandbox,
            lsp_pool,
            project_manager,
            scheduler,
            memory_reader,
        })
    }

    /// Expose `(active_builds, admit_notify)` so `CheckGate` can dynamically throttle
    /// concurrent LSP checks while `lake build` jobs are running on host CPUs.
    pub fn active_builds_handle(&self) -> (Arc<AtomicUsize>, Arc<Notify>) {
        (
            Arc::clone(&self.active_builds),
            Arc::clone(&self.admit_notify),
        )
    }

    fn has_running_for_workspace(&self, ws_id: &str) -> bool {
        let jobs = self.jobs.lock().unwrap_or_else(|e| e.into_inner());
        jobs.values().any(|j| {
            j.workspace_id == ws_id
                && j.inner.lock().unwrap_or_else(|e| e.into_inner()).state == BuildState::Running
        })
    }

    fn is_first_eligible_fifo(&self, build_id: &str) -> bool {
        let jobs = self.jobs.lock().unwrap_or_else(|e| e.into_inner());
        let mut q = self.queued_order.lock().unwrap_or_else(|e| e.into_inner());
        q.retain(|id| {
            jobs.get(id).is_some_and(|j| {
                let st = j.inner.lock().unwrap_or_else(|e| e.into_inner());
                !st.cancel_requested && st.state == BuildState::Queued
            })
        });
        let running_ws: HashSet<&str> = jobs
            .values()
            .filter(|j| {
                j.inner.lock().unwrap_or_else(|e| e.into_inner()).state == BuildState::Running
            })
            .map(|j| j.workspace_id.as_str())
            .collect();
        for id in q.iter() {
            if let Some(j) = jobs.get(id)
                && !running_ws.contains(j.workspace_id.as_str())
            {
                return id == build_id;
            }
        }
        false
    }

    fn remove_from_queued_order(&self, build_id: &str) {
        let mut q = self.queued_order.lock().unwrap_or_else(|e| e.into_inner());
        q.retain(|id| id != build_id);
    }

    fn validate_build_target(raw: &str) -> Result<String, ApiError> {
        if raw.is_empty() || raw.starts_with('-') {
            return Err(ApiError::bad_request(
                "invalid_build_target",
                format!("invalid build target: {raw:?}"),
            ));
        }
        if let Some((mod_part, facet_part)) = raw.split_once(':') {
            LeanModuleName::parse(mod_part)?;
            let facet_ok = !facet_part.is_empty()
                && facet_part
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-'));
            if !facet_ok {
                return Err(ApiError::bad_request(
                    "invalid_build_target",
                    format!("invalid build target facet: {raw:?}"),
                ));
            }
            return Ok(raw.to_owned());
        }
        LeanModuleName::parse(raw)?;
        Ok(raw.to_owned())
    }

    /// Submit an async build job returning immediately with `state="queued"`.
    pub fn submit(
        self: &Arc<Self>,
        ws_rec: Arc<WorkspaceRecord>,
        req: BuildRequest,
    ) -> Result<Arc<BuildJob>, ApiError> {
        if req.timeout_s <= 0.0 || !req.timeout_s.is_finite() {
            return Err(ApiError::bad_request(
                "invalid_request",
                "timeout_s must be a positive number",
            ));
        }
        let mut validated_targets = Vec::with_capacity(req.targets.len());
        for t in &req.targets {
            validated_targets.push(Self::validate_build_target(t)?);
        }
        if let Some(ref inv) = req.invalidate_dependents_of {
            for item in inv {
                if item.ends_with(".lean") {
                    RelPath::parse_writable(item)?;
                } else {
                    LeanModuleName::parse(item)?;
                }
            }
        }

        let short = &uuid::Uuid::new_v4().simple().to_string()[..12];
        let build_id = BuildId::parse(&format!("b-{short}"))?;
        let log_path = self.builds_dir.join(format!("{}.log", build_id.as_str()));
        let _ = File::create(&log_path);

        let project = ws_rec.project();
        let job = Arc::new(BuildJob {
            build_id: build_id.clone(),
            workspace_id: ws_rec.workspace_id.as_str().to_owned(),
            project_name: project.name.as_str().to_owned(),
            targets: validated_targets.clone(),
            log_path,
            created_at: utc_now_iso8601(),
            inner: StdMutex::new(BuildJobInner {
                state: BuildState::Queued,
                exit_code: None,
                reason: None,
                cancel_requested: false,
                child_pid: None,
                started_at: None,
                finished_at: None,
                elapsed_s: None,
                invalidated: None,
                pre_build_shed: (0, 0),
                lean_threads: None,
            }),
            done: Notify::new(),
        });

        // Supersede any already-queued builds for this workspace when the workspace already has
        // either a running build or multiple queued builds, so retrying agents keep at most
        // one queued follow-up build instead of piling up duplicates while still allowing an
        // immediate back-to-back pair `(running, queued)` on a fresh workspace.
        let stale_queued: Vec<String> = {
            let jobs = self.jobs.lock().unwrap_or_else(|e| e.into_inner());
            let has_running = jobs.values().any(|j| {
                j.workspace_id == ws_rec.workspace_id.as_str()
                    && j.inner.lock().unwrap_or_else(|e| e.into_inner()).state
                        == BuildState::Running
            });
            let mut queued_ids: Vec<String> = jobs
                .iter()
                .filter(|(_, j)| {
                    j.workspace_id == ws_rec.workspace_id.as_str()
                        && j.inner.lock().unwrap_or_else(|e| e.into_inner()).state
                            == BuildState::Queued
                })
                .map(|(k, _)| k.clone())
                .collect();
            if !has_running && queued_ids.len() <= 1 {
                queued_ids.clear();
            }
            queued_ids
        };
        for old_id in stale_queued {
            let _ = self.cancel(&old_id, "superseded");
        }

        {
            let mut jobs = self.jobs.lock().unwrap_or_else(|e| e.into_inner());
            let mut order = self.order.lock().unwrap_or_else(|e| e.into_inner());
            jobs.insert(build_id.as_str().to_owned(), Arc::clone(&job));
            order.push_back(build_id.as_str().to_owned());
            if self.explicit_build_slots.is_none() {
                self.queued_order
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .push_back(build_id.as_str().to_owned());
            }
            while jobs.len() > self.max_retained {
                let victim_pos = order
                    .iter()
                    .position(|id| jobs.get(id).is_some_and(|j| j.is_terminal()));
                let Some(pos) = victim_pos else { break };
                if let Some(old_id) = order.remove(pos)
                    && let Some(old_job) = jobs.remove(&old_id)
                {
                    let _ = fs::remove_file(&old_job.log_path);
                }
            }
        }

        let mgr = Arc::clone(self);
        let job_clone = Arc::clone(&job);
        let req_eff = BuildRequest {
            targets: validated_targets,
            ..req
        };
        tokio::spawn(async move {
            mgr.execute_job(job_clone, ws_rec, req_eff).await;
        });

        Ok(job)
    }

    /// Submit and block until completion, wrapping BOTH `BuildGate` acquire AND build execution
    /// under a single total `timeout_s` (`P1-5`).
    pub async fn run_blocking(
        self: &Arc<Self>,
        ws_rec: Arc<WorkspaceRecord>,
        req: BuildRequest,
    ) -> Result<Value, ApiError> {
        let total_timeout = Duration::from_secs_f64(req.timeout_s.max(0.05));
        let t0 = Instant::now();
        let job = self.submit(ws_rec, req)?;
        let build_id = job.build_id.as_str().to_owned();
        let mut cancel_on_drop = CancelBuildOnDrop {
            mgr: Arc::clone(self),
            build_id: build_id.clone(),
            armed: true,
        };

        if tokio::time::timeout(total_timeout, job.wait_terminal())
            .await
            .is_err()
        {
            cancel_on_drop.armed = false;
            let _ = self.cancel(&build_id, "timeout");
            let _ = tokio::time::timeout(Duration::from_secs(3), job.wait_terminal()).await;
            return Err(ApiError::timeout(
                "build_timeout",
                format!(
                    "build {build_id} timed out after {:.1}s (queue + execution)",
                    total_timeout.as_secs_f64()
                ),
            ));
        }

        cancel_on_drop.armed = false;
        let mut resp = self.get_build_json(&build_id, 0, 262_144)?;
        if let Some(map) = resp.as_object_mut() {
            map.insert(
                "elapsed_ms".to_owned(),
                json!((t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0),
            );
        }
        Ok(resp)
    }

    async fn shed_memory_before_build(&self) -> (usize, usize) {
        let _guard = self.shed_lock.lock().await;
        if self.headroom_mb == 0 {
            return (0, 0);
        }
        let headroom_bytes = self.headroom_mb.saturating_mul(1024 * 1024);
        let (_, avail) = (self.memory_reader)();
        if avail >= headroom_bytes {
            return (0, 0);
        }
        let idle_by_pss = self.lsp_pool.idle_sessions_by_pss_desc().await;
        let plan = plan_pre_build_shed(avail, headroom_bytes, &idle_by_pss);
        let mut closed_files = 0usize;
        if plan.close_idle_files {
            closed_files = self.lsp_pool.close_all_idle_files().await;
        }
        let mut evicted_sessions = 0usize;
        for key in plan.evict_session_keys {
            let (_, cur_avail) = (self.memory_reader)();
            if cur_avail >= headroom_bytes {
                break;
            }
            if self.lsp_pool.evict(&key, true, false).await {
                evicted_sessions += 1;
            }
        }
        (closed_files, evicted_sessions)
    }

    async fn execute_job(
        &self,
        job: Arc<BuildJob>,
        ws_rec: Arc<WorkspaceRecord>,
        req: BuildRequest,
    ) {
        let total_budget = Duration::from_secs_f64(req.timeout_s.max(0.05));
        let deadline = Instant::now() + total_budget;

        let (_static_permit, _active_guard, eff_lean_threads) = if self
            .explicit_build_slots
            .is_some()
        {
            // Explicit `--build-slots N`: preserve exact static slot cap under total timeout budget.
            let permit = {
                let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
                    self.finish_job(
                        &job,
                        BuildState::Failed,
                        None,
                        Some("timeout".to_owned()),
                        0.0,
                    );
                    return;
                };
                match tokio::time::timeout(rem, Arc::clone(&self.gate).acquire_owned()).await {
                    Ok(Ok(p)) => p,
                    Ok(Err(_)) => {
                        self.finish_job(
                            &job,
                            BuildState::Cancelled,
                            None,
                            Some("gate_closed".to_owned()),
                            0.0,
                        );
                        return;
                    }
                    Err(_) => {
                        self.finish_job(
                            &job,
                            BuildState::Failed,
                            None,
                            Some("timeout".to_owned()),
                            0.0,
                        );
                        return;
                    }
                }
            };

            let active_before = self.active_builds.fetch_add(1, Ordering::AcqRel);
            let active_guard = ActiveBuildGuard {
                counter: Arc::clone(&self.active_builds),
                notify: Arc::clone(&self.admit_notify),
            };
            let (_, busy_lsp) = self.lsp_pool.stats().await;
            let threads = req.lean_threads.unwrap_or_else(|| {
                ResourceScheduler::plan_build_threads(self.effective_cpus, active_before, busy_lsp)
            });

            {
                let mut st = job.inner.lock().unwrap_or_else(|e| e.into_inner());
                if st.cancel_requested || st.state.is_terminal() {
                    if !st.state.is_terminal() {
                        st.state = BuildState::Cancelled;
                        st.finished_at = Some(utc_now_iso8601());
                    }
                    drop(st);
                    job.done.notify_waiters();
                    drop(active_guard);
                    drop(permit);
                    return;
                }
                st.state = BuildState::Running;
                st.started_at = Some(utc_now_iso8601());
                st.lean_threads = Some(threads);
            }

            let shed = self.shed_memory_before_build().await;
            if let Ok(mut st) = job.inner.lock() {
                st.pre_build_shed = shed;
            }
            (Some(permit), active_guard, threads)
        } else {
            // Dynamic zero-knob RAM-gated build admission via `ResourceScheduler::plan_build_admission`.
            loop {
                // P1-1: Pin & enable both notifications BEFORE acquiring `admit_lock`!
                let admit_notified = self.admit_notify.notified();
                tokio::pin!(admit_notified);
                admit_notified.as_mut().enable();
                let pool_notified = self.lsp_pool.notified();
                tokio::pin!(pool_notified);
                pool_notified.as_mut().enable();

                let decision_outcome = {
                    let _admit = self.admit_lock.lock().await;
                    {
                        let mut st = job.inner.lock().unwrap_or_else(|e| e.into_inner());
                        if st.cancel_requested || st.state.is_terminal() {
                            if !st.state.is_terminal() {
                                st.state = BuildState::Cancelled;
                                st.finished_at = Some(utc_now_iso8601());
                            }
                            drop(st);
                            job.done.notify_waiters();
                            return;
                        }
                    }

                    // Per-workspace single-flight guard + strict FIFO queue fairness: never admit
                    // two concurrent running builds for the same workspace, and always admit the
                    // oldest eligible queued build first so `integrator` and earlier agents never starve.
                    let admission = if self.has_running_for_workspace(&job.workspace_id)
                        || !self.is_first_eligible_fifo(job.build_id.as_str())
                    {
                        BuildAdmission::Wait
                    } else {
                        let (workers, watchdogs) = self.lsp_pool.collect_scheduler_metrics().await;
                        let (total_bytes, avail_bytes) = (self.memory_reader)();
                        let active = self.active_builds.load(Ordering::Acquire);
                        // Use learned EWMA worker PSS (inheriting across freshly promoted layers).
                        let est_build_pss = {
                            let sched = self.scheduler.lock().unwrap_or_else(|e| e.into_inner());
                            sched.est_build_pss_for_project(&job.project_name)
                        };
                        let sched = self.scheduler.lock().unwrap_or_else(|e| e.into_inner());
                        sched.plan_build_admission(
                            HostMemSnapshot {
                                total_bytes,
                                avail_bytes,
                                now_ms: monotonic_ms(),
                            },
                            self.effective_cpus,
                            active,
                            None,
                            est_build_pss,
                            &workers,
                            &watchdogs,
                        )
                    };

                    match admission {
                        BuildAdmission::Admit {
                            lean_threads,
                            close_docs,
                            evict_watchdogs,
                        } => {
                            self.remove_from_queued_order(job.build_id.as_str());
                            let threads = req.lean_threads.unwrap_or(lean_threads);
                            self.active_builds.fetch_add(1, Ordering::AcqRel);
                            let active_guard = ActiveBuildGuard {
                                counter: Arc::clone(&self.active_builds),
                                notify: Arc::clone(&self.admit_notify),
                            };
                            // Wake the next FIFO waiter in case another slot is also open.
                            self.admit_notify.notify_waiters();

                            // Shed idle FileWorkers FIRST via `didClose`, then stale Watchdogs.
                            let (mut closed_files, mut evicted_sessions) = self
                                .lsp_pool
                                .apply_scheduler_evictions(&close_docs, &evict_watchdogs)
                                .await;

                            // If live available RAM is still below required headroom after closing
                            // scheduled idle docs, close any remaining idle docs first and only then
                            // evict idle Watchdogs largest-PSS-first.
                            if self.headroom_mb > 0 {
                                let headroom_bytes = self.headroom_mb.saturating_mul(1024 * 1024);
                                let (_, cur_avail) = (self.memory_reader)();
                                if cur_avail < headroom_bytes {
                                    closed_files += self.lsp_pool.close_all_idle_files().await;
                                    let (_, after_close_avail) = (self.memory_reader)();
                                    if after_close_avail < headroom_bytes {
                                        let idle_by_pss =
                                            self.lsp_pool.idle_sessions_by_pss_desc().await;
                                        let plan = plan_pre_build_shed(
                                            after_close_avail,
                                            headroom_bytes,
                                            &idle_by_pss,
                                        );
                                        for key in plan.evict_session_keys {
                                            let (_, now_avail) = (self.memory_reader)();
                                            if now_avail >= headroom_bytes {
                                                break;
                                            }
                                            if self.lsp_pool.evict(&key, true, false).await {
                                                evicted_sessions += 1;
                                            }
                                        }
                                    }
                                }
                            }

                            {
                                let mut st = job.inner.lock().unwrap_or_else(|e| e.into_inner());
                                if st.cancel_requested || st.state.is_terminal() {
                                    if !st.state.is_terminal() {
                                        st.state = BuildState::Cancelled;
                                        st.finished_at = Some(utc_now_iso8601());
                                    }
                                    drop(st);
                                    job.done.notify_waiters();
                                    drop(active_guard);
                                    return;
                                }
                                st.state = BuildState::Running;
                                st.started_at = Some(utc_now_iso8601());
                                st.lean_threads = Some(threads);
                                st.pre_build_shed = (closed_files, evicted_sessions);
                            }

                            Some((active_guard, threads))
                        }
                        BuildAdmission::Wait => None,
                    }
                };

                if let Some((active_guard, threads)) = decision_outcome {
                    break (None, active_guard, threads);
                }

                let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
                    self.finish_job(
                        &job,
                        BuildState::Failed,
                        None,
                        Some("timeout".to_owned()),
                        0.0,
                    );
                    return;
                };
                // P1-1: Also wake every 1s to re-poll external host/cgroup RAM availability!
                let wait_step = rem.min(Duration::from_secs(1));
                let timed_out_step = tokio::time::timeout(wait_step, async {
                    tokio::select! {
                        _ = &mut admit_notified => {}
                        _ = &mut pool_notified => {}
                    }
                })
                .await
                .is_err();
                if timed_out_step && Instant::now() >= deadline {
                    self.finish_job(
                        &job,
                        BuildState::Failed,
                        None,
                        Some("timeout".to_owned()),
                        0.0,
                    );
                    return;
                }
            }
        };

        let t0 = Instant::now();

        let _fs = ws_rec.fs_lock.lock().await;
        if ws_rec.reclaimed.load(Ordering::Acquire) {
            self.finish_job(
                &job,
                BuildState::Failed,
                None,
                Some("workspace_reclaimed".to_owned()),
                t0.elapsed().as_secs_f64(),
            );
            return;
        }

        let project = ws_rec.project();
        let mut target_list = req.targets.clone();
        let base_manifest = self
            .project_manager
            .get_or_scan_manifest(&project)
            .await
            .ok();
        let (overlay_keys, cur_trie) = {
            let meta = ws_rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            (
                meta.overlay_files.keys().cloned().collect::<BTreeSet<_>>(),
                meta.trie.clone(),
            )
        };
        let layer_paths = self.project_manager.layer_paths_map();

        // Phase 2B P0-1 Symlink Safety: split `.lake/build` artifact paths (and `.lake/config` if
        // still symlinked) for `targets` + `overlay_files` + `invalidate_dependents_of` + their
        // reverse-import closure BEFORE purging or running `lake build`, ensuring `lake build`
        // writes ONLY into `ws_path` and NEVER through a symlink into an immutable layer!
        let ws_path = ws_rec.path.clone();
        let proj_path = project.path.clone();
        let inv_owned = req.invalidate_dependents_of.clone().unwrap_or_default();
        let targets_for_split = target_list.clone();
        let split_res = tokio::task::spawn_blocking(move || -> Result<_, ApiError> {
            let (mod_imports, mod_to_file, src_dirs) = match base_manifest {
                Some(ref bm) => overlay_import_graph(bm, &ws_path, &overlay_keys),
                None => scan_workspace_import_graph(&ws_path),
            };

            let mut seed_modules: BTreeSet<String> = BTreeSet::new();
            let mut has_non_module_or_empty_target = targets_for_split.is_empty();

            if targets_for_split.is_empty() {
                // P0-2: Empty `targets` builds default targets across the workspace — expand all
                // local modules so NO `.lake/build` artifact can be written through a symlink!
                seed_modules.extend(mod_to_file.keys().cloned());
            } else {
                for t in &targets_for_split {
                    let m = t.split_once(':').map_or(t.as_str(), |(m, _)| m);
                    seed_modules.insert(m.to_owned());
                    if !mod_to_file.contains_key(m) {
                        has_non_module_or_empty_target = true;
                        let prefix_dot = format!("{m}.");
                        let mut matched_any = false;
                        for local_mod in mod_to_file.keys() {
                            if local_mod == m || local_mod.starts_with(&prefix_dot) {
                                seed_modules.insert(local_mod.clone());
                                matched_any = true;
                            }
                        }
                        if !matched_any {
                            // E.g. `lean_exe` target name not matching a module prefix: split all
                            // local modules defensively so no symlink target can be mutated.
                            seed_modules.extend(mod_to_file.keys().cloned());
                        }
                    }
                }
            }

            let mut overlay_mods: BTreeSet<String> = BTreeSet::new();
            for ov in &overlay_keys {
                if ov.ends_with(".lean")
                    && ov != "lakefile.lean"
                    && let Some(m) = relpath_to_module(ov, &src_dirs)
                {
                    overlay_mods.insert(m.clone());
                    if targets_for_split.is_empty() {
                        seed_modules.insert(m);
                    }
                }
            }
            for item in &inv_owned {
                if item.ends_with(".lean") {
                    if let Some(m) = relpath_to_module(item, &src_dirs) {
                        seed_modules.insert(m);
                    }
                } else {
                    seed_modules.insert(item.clone());
                }
            }

            let closure = if !inv_owned.is_empty() {
                Some(compute_reverse_import_closure(
                    &mod_imports,
                    &mod_to_file,
                    &inv_owned,
                    &src_dirs,
                ))
            } else {
                None
            };
            if let Some(ref c) = closure {
                seed_modules.extend(c.affected_modules.iter().cloned());
            }

            // P0-2: Compute forward transitive local imports of `seed_modules` (which already
            // includes explicit targets + `invalidate_dependents_of` reverse closure, or all
            // local modules when `targets` is empty). Do NOT compute reverse closure of unmodified
            // forward dependencies: `lake build <targets>` only ever writes `targets` and their
            // forward transitive local deps, never unrelated downstream modules!
            let mut forward_deps: BTreeSet<String> = BTreeSet::new();
            let mut fqueue: VecDeque<String> = seed_modules.iter().cloned().collect();
            let mut fseen: BTreeSet<String> = seed_modules.clone();
            while let Some(cur) = fqueue.pop_front() {
                if let Some(imps) = mod_imports.get(&cur) {
                    for imp in imps {
                        if mod_to_file.contains_key(imp) && fseen.insert(imp.clone()) {
                            forward_deps.insert(imp.clone());
                            fqueue.push_back(imp.clone());
                        }
                    }
                }
            }

            let mut all_split_mods: BTreeSet<String> = seed_modules.clone();
            all_split_mods.extend(forward_deps.iter().cloned());

            // Modules whose stale base `.olean`s should be removed (not preserved via copy) when
            // splitting: modified overlays, their reverse dependents, and explicit invalidations.
            let mut purge_or_overlay_mods: BTreeSet<String> = overlay_mods.clone();
            if !overlay_mods.is_empty() {
                let ov_vec: Vec<String> = overlay_mods.iter().cloned().collect();
                let ov_rev =
                    compute_reverse_import_closure(&mod_imports, &mod_to_file, &ov_vec, &src_dirs);
                purge_or_overlay_mods.extend(ov_rev.affected_modules);
            }
            if let Some(ref c) = closure {
                purge_or_overlay_mods.extend(c.affected_modules.iter().cloned());
            }

            // P0-1: Track newly compiled forward dependency modules whose `.olean` did not exist
            // in the base layer before build so `meta.built_local_modules` stays sound!
            let base_has_olean = |m: &str| -> bool {
                let stem = module_to_rel_stem(m);
                proj_path
                    .join(format!(".lake/build/lib/lean/{stem}.olean"))
                    .is_file()
                    || proj_path
                        .join(format!(".lake/build/lib/{stem}.olean"))
                        .is_file()
            };
            let mut newly_built_or_targeted_mods: BTreeSet<String> = BTreeSet::new();
            for m in &all_split_mods {
                let is_target_or_ov = seed_modules.contains(m) || purge_or_overlay_mods.contains(m);
                if is_target_or_ov || !base_has_olean(m) {
                    newly_built_or_targeted_mods.insert(m.clone());
                }
            }

            let mut trie = cur_trie;
            // P0-2: Ensure `.lake`, `.lake/build`, and `.lake/build/{lib,lib/lean,ir,bin}` are
            // always real `SplitDir`s before `lake build` runs!
            let mut dir_split_ops = Vec::new();
            for dir_rel in [
                ".lake",
                ".lake/build",
                ".lake/build/lib",
                ".lake/build/lib/lean",
                ".lake/build/ir",
                ".lake/build/bin",
            ] {
                dir_split_ops.extend(trie.split_dir(dir_rel, |lid, dir| {
                    list_layer_dir_from_map(&layer_paths, lid, dir)
                }));
            }
            if !dir_split_ops.is_empty() {
                apply_fs_ops(&ws_path, &dir_split_ops, &layer_paths).map_err(|e| {
                    ApiError::server_error(
                        500,
                        "build_split_failed",
                        false,
                        format!("failed splitting .lake/build dirs for build: {e}"),
                    )
                })?;
            }

            let base_layer_id = trie.base_layer_id().to_owned();
            let mut writable_build_paths: BTreeSet<String> = BTreeSet::new();
            let mut preserve_base_copy_paths: BTreeSet<String> = BTreeSet::new();

            for m in &all_split_mods {
                let preserve_existing = !purge_or_overlay_mods.contains(m);
                for art in artifact_relpaths_for_module(m) {
                    if preserve_existing {
                        preserve_base_copy_paths.insert(art.clone());
                    }
                    writable_build_paths.insert(art);
                }
                // P0-2: Stem-prefix discovery inside `.lake/build/{lib/lean,lib,ir}/<ParentDir>`
                // guarantees NO existing artifact symlink (e.g. `Bar.c.o.export.trace`,
                // `libFoo.a`, or future Lake suffixes) can remain symlinked to the base layer!
                let stem = module_to_rel_stem(m);
                let (parent_sub, leaf) = match stem.rsplit_once('/') {
                    Some((p, l)) => (Some(p), l),
                    None => (None, stem.as_str()),
                };
                let leaf_dot = format!("{leaf}.");
                for root_sub in [".lake/build/lib/lean", ".lake/build/lib", ".lake/build/ir"] {
                    let dir_rel = match parent_sub {
                        Some(p) => format!("{root_sub}/{p}"),
                        None => root_sub.to_owned(),
                    };
                    for entry in list_layer_dir_from_map(&layer_paths, &base_layer_id, &dir_rel) {
                        if entry == leaf || entry.starts_with(&leaf_dot) {
                            let full = format!("{dir_rel}/{entry}");
                            if preserve_existing {
                                preserve_base_copy_paths.insert(full.clone());
                            }
                            writable_build_paths.insert(full);
                        }
                    }
                }
            }

            // P0-2: For empty, `lean_lib`, or `lean_exe` targets, also split any top-level files
            // inside `.lake/build/lib` (e.g. `libFoo.a`, `libFoo.so`) and `.lake/build/bin/*`.
            if has_non_module_or_empty_target {
                for root_sub in [".lake/build/lib", ".lake/build/bin"] {
                    for entry in list_layer_dir_from_map(&layer_paths, &base_layer_id, root_sub) {
                        if root_sub == ".lake/build/lib" && entry == "lean" {
                            continue;
                        }
                        let full = format!("{root_sub}/{entry}");
                        let src_cand = proj_path.join(&full);
                        if src_cand.is_file() {
                            preserve_base_copy_paths.insert(full.clone());
                            writable_build_paths.insert(full);
                        }
                    }
                }
            }

            // Ensure `.lake/config` is copied cleanly if still symlinked.
            let need_copy_config =
                trie.is_beneath_symlink(".lake/config") && proj_path.join(".lake/config").exists();
            if need_copy_config {
                writable_build_paths.insert(".lake/config".to_owned());
            }

            // Snapshot any existing base-layer files to copy (preserving mtime) for unmodified
            // forward deps / libraries so splitting breaks symlinks without creating `.olean` holes.
            // IMPORTANT: Check `trie.is_beneath_symlink(rel)` as well as leaf `is_symlink()` because
            // `lstat` on a file beneath a symlinked ancestor directory returns `is_file() == true,
            // is_symlink() == false`!
            let mut copies_to_restore: Vec<(String, PathBuf)> = Vec::new();
            for rel in &preserve_base_copy_paths {
                let ws_cand = ws_path.join(rel);
                let is_linked = trie.is_beneath_symlink(rel)
                    || ws_cand
                        .symlink_metadata()
                        .is_ok_and(|md| md.file_type().is_symlink());
                if is_linked
                    && let Ok(canon) = fs::canonicalize(&ws_cand)
                    && canon.is_file()
                {
                    copies_to_restore.push((rel.clone(), canon));
                }
            }

            if !writable_build_paths.is_empty() {
                let split_ops = trie.split_for_writable_paths(&writable_build_paths, |lid, dir| {
                    list_layer_dir_from_map(&layer_paths, lid, dir)
                });
                apply_fs_ops(&ws_path, &split_ops, &layer_paths).map_err(|e| {
                    ApiError::server_error(
                        500,
                        "build_split_failed",
                        false,
                        format!("failed splitting OverlayTrie for build: {e}"),
                    )
                })?;
                for (rel, src_canon) in copies_to_restore {
                    let dst = ws_path.join(&rel);
                    if let Some(parent) = dst.parent() {
                        let _ = fs::create_dir_all(parent);
                    }
                    if let Ok(bytes) = fs::read(&src_canon) {
                        let mtime = fs::metadata(&src_canon).and_then(|m| m.modified()).ok();
                        if write_file_atomic(&dst, &bytes).is_ok()
                            && let Some(mt) = mtime
                            && let Ok(f) = OpenOptions::new().write(true).open(&dst)
                        {
                            let _ = f.set_modified(mt);
                        }
                    }
                }
                if need_copy_config {
                    let src_cfg = proj_path.join(".lake/config");
                    let dst_cfg = ws_path.join(".lake/config");
                    let copy_res = if src_cfg.is_dir() {
                        copy_dir_cow(&src_cfg, &dst_cfg)
                    } else {
                        fs::read(&src_cfg).and_then(|b| write_file_atomic(&dst_cfg, &b))
                    };
                    copy_res.map_err(|e| {
                        ApiError::server_error(
                            500,
                            "build_split_failed",
                            false,
                            format!("failed copying .lake/config for build: {e}"),
                        )
                    })?;
                }
            }

            if let Some(ref c) = closure {
                for m in &c.affected_modules {
                    purge_module_artifacts(&ws_path, m, &src_dirs);
                }
            }

            Ok((trie, closure, newly_built_or_targeted_mods))
        })
        .await;

        let built_candidate_modules = match split_res {
            Ok(Ok((updated_trie, closure_opt, built_mods))) => {
                {
                    let mut meta = ws_rec.inner.lock().unwrap_or_else(|e| e.into_inner());
                    meta.trie = updated_trie;
                }
                if let Some(closure) = closure_opt {
                    for m in &closure.affected_modules {
                        if !target_list.contains(m) {
                            target_list.push(m.clone());
                        }
                    }
                    if let Ok(mut st) = job.inner.lock() {
                        st.invalidated = Some(json!(closure));
                    }
                }
                built_mods
            }
            Ok(Err(e)) => {
                self.append_log(
                    &job.log_path,
                    format!("build split error: {e}\n").as_bytes(),
                );
                self.finish_job(
                    &job,
                    BuildState::Failed,
                    Some(-1),
                    Some("build_split_failed".to_owned()),
                    t0.elapsed().as_secs_f64(),
                );
                return;
            }
            Err(e) => {
                self.append_log(
                    &job.log_path,
                    format!("invalidation/split scan failed: {e}\n").as_bytes(),
                );
                self.finish_job(
                    &job,
                    BuildState::Failed,
                    Some(-1),
                    Some("invalidation_failed".to_owned()),
                    t0.elapsed().as_secs_f64(),
                );
                return;
            }
        };

        let mut build_ro_binds = self.sandbox.extra_ro_binds().to_vec();
        for base_root in self.project_manager.base_project_roots() {
            if !build_ro_binds.contains(&base_root) {
                build_ro_binds.push(base_root);
            }
        }
        let plan = match build_mount_plan_with_promoted_root(
            &project,
            &ws_rec.path,
            DirRole::WritableWorkspace,
            None,
            &build_ro_binds,
            Some(self.project_manager.promoted_root()),
        ) {
            Ok(p) => p,
            Err(e) => {
                self.append_log(&job.log_path, format!("mount plan error: {e}\n").as_bytes());
                self.finish_job(
                    &job,
                    BuildState::Failed,
                    Some(-1),
                    Some("mount_plan_error".to_owned()),
                    t0.elapsed().as_secs_f64(),
                );
                return;
            }
        };

        let lake_cand = project.toolchain_dir.join("bin/lake");
        let lake_bin = if lake_cand.is_file() {
            lake_cand.to_string_lossy().into_owned()
        } else {
            "lake".to_owned()
        };
        let mut argv = vec![lake_bin];
        if req.old {
            argv.push("--old".to_owned());
        }
        argv.push("build".to_owned());
        argv.push("--no-ansi".to_owned());
        argv.extend(target_list.iter().cloned());

        let mut env = BTreeMap::new();
        env.insert(
            "LEAN_NUM_THREADS".to_owned(),
            eff_lean_threads.max(1).to_string(),
        );

        let mut child = match self
            .sandbox
            .spawn(&plan, &project.toolchain_dir, &argv, &env, false)
        {
            Ok(c) => c,
            Err(e) => {
                self.append_log(&job.log_path, format!("spawn failed: {e}\n").as_bytes());
                self.finish_job(
                    &job,
                    BuildState::Failed,
                    Some(-1),
                    Some("spawn_failed".to_owned()),
                    t0.elapsed().as_secs_f64(),
                );
                return;
            }
        };

        let child_pid = child.id();
        let mut pg_guard = ProcessGroupGuard::new(child_pid);
        let cancelled_before_start = {
            let mut st = job.inner.lock().unwrap_or_else(|e| e.into_inner());
            st.child_pid = child_pid;
            st.cancel_requested
        };
        if cancelled_before_start {
            terminate_tokio_child(&mut child, Duration::ZERO).await;
            pg_guard.disarm();
            self.finish_job(
                &job,
                BuildState::Cancelled,
                None,
                Some("cancelled".to_owned()),
                t0.elapsed().as_secs_f64(),
            );
            return;
        }

        let mut stdout = child.stdout.take();
        let mut stderr = child.stderr.take();
        let log_path = job.log_path.clone();

        let rem = deadline
            .checked_duration_since(Instant::now())
            .unwrap_or(Duration::from_millis(1));
        let run_fut = async {
            let mut out_buf = Vec::new();
            let mut err_buf = Vec::new();
            let read_out = async {
                if let Some(mut r) = stdout.take() {
                    let _ = r.read_to_end(&mut out_buf).await;
                }
            };
            let read_err = async {
                if let Some(mut r) = stderr.take() {
                    let _ = r.read_to_end(&mut err_buf).await;
                }
            };
            tokio::join!(read_out, read_err);
            let status = child.wait().await;
            (status, out_buf, err_buf)
        };

        let (final_state, exit_code, reason) = match tokio::time::timeout(rem, run_fut).await {
            Ok((status_res, out_buf, err_buf)) => {
                pg_guard.disarm();
                let mut combined = out_buf;
                if !err_buf.is_empty() {
                    if !combined.is_empty() && !combined.ends_with(b"\n") {
                        combined.push(b'\n');
                    }
                    combined.extend_from_slice(&err_buf);
                }
                if combined.len() > MAX_BUILD_LOG_BYTES {
                    combined.truncate(MAX_BUILD_LOG_BYTES);
                }
                self.append_log(&log_path, &combined);

                let cancelled = job
                    .inner
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .cancel_requested;
                if cancelled {
                    (BuildState::Cancelled, None, Some("cancelled".to_owned()))
                } else {
                    let code = status_res.ok().and_then(|s| s.code()).unwrap_or(-1);
                    if code == 0 {
                        (BuildState::Succeeded, Some(0), None)
                    } else {
                        (
                            BuildState::Failed,
                            Some(code),
                            Some("nonzero_exit".to_owned()),
                        )
                    }
                }
            }
            Err(_) => {
                terminate_tokio_child(&mut child, Duration::from_millis(500)).await;
                pg_guard.disarm();
                self.append_log(&log_path, b"\n[build timed out]\n");
                (BuildState::Failed, None, Some("timeout".to_owned()))
            }
        };

        // P1-2: Clear child_pid immediately after wait/termination before awaiting notify_if_warm!
        {
            let mut st = job.inner.lock().unwrap_or_else(|e| e.into_inner());
            st.child_pid = None;
        }

        ws_rec.touch();

        // Record locally built modules so `SharedHeaderSlot` routing routes any file
        // importing them to `WorkspaceDedicated` until rebased/promoted!
        if final_state == BuildState::Succeeded {
            {
                let mut meta = ws_rec.inner.lock().unwrap_or_else(|e| e.into_inner());
                meta.built_local_modules.extend(built_candidate_modules);
            }
            let mut watched = Vec::new();
            if let Ok(rel) = RelPath::parse("lakefile.toml") {
                watched.push((rel, WATCHED_FILE_CHANGED));
            }
            self.lsp_pool
                .notify_if_warm(ws_rec.workspace_id.as_str(), &watched, true)
                .await;
        }

        self.finish_job(
            &job,
            final_state,
            exit_code,
            reason,
            t0.elapsed().as_secs_f64(),
        );
    }

    fn finish_job(
        &self,
        job: &BuildJob,
        state: BuildState,
        exit_code: Option<i32>,
        reason: Option<String>,
        elapsed_s: f64,
    ) {
        {
            let mut st = job.inner.lock().unwrap_or_else(|e| e.into_inner());
            st.child_pid = None;
            if !st.state.is_terminal() {
                st.state = state;
                st.exit_code = exit_code;
                if st.reason.is_none() {
                    st.reason = reason;
                }
                st.finished_at = Some(utc_now_iso8601());
                st.elapsed_s = Some((elapsed_s * 10_000.0).round() / 10_000.0);
            }
        }
        job.done.notify_waiters();
    }

    fn append_log(&self, path: &Path, data: &[u8]) {
        if let Ok(mut f) = OpenOptions::new().create(true).append(true).open(path) {
            let _ = f.write_all(data);
        }
    }

    pub fn get_build_json(
        &self,
        build_id: &str,
        log_offset: u64,
        max_log_bytes: usize,
    ) -> Result<Value, ApiError> {
        let job = {
            let jobs = self.jobs.lock().unwrap_or_else(|e| e.into_inner());
            jobs.get(build_id).cloned().ok_or_else(|| {
                ApiError::not_found("build_not_found", format!("unknown build_id {build_id:?}"))
            })?
        };
        let mut info = job.snapshot_json();
        let (log_chunk, next_offset) = read_log_slice(&job.log_path, log_offset, max_log_bytes);
        if let Some(map) = info.as_object_mut() {
            map.insert("log".to_owned(), json!(log_chunk));
            map.insert("log_offset".to_owned(), json!(next_offset));
        }
        Ok(info)
    }

    /// Idempotent cancellation: queued jobs immediately transition to `cancelled`, running jobs
    /// have their entire process group killed via `SIGKILL`, terminal jobs return their current state.
    pub fn cancel(&self, build_id: &str, reason: &str) -> Result<Value, ApiError> {
        let job = {
            let jobs = self.jobs.lock().unwrap_or_else(|e| e.into_inner());
            jobs.get(build_id).cloned().ok_or_else(|| {
                ApiError::not_found("build_not_found", format!("unknown build_id {build_id:?}"))
            })?
        };
        let pid_to_kill = {
            let mut st = job.inner.lock().unwrap_or_else(|e| e.into_inner());
            if st.state.is_terminal() {
                None
            } else {
                st.cancel_requested = true;
                st.reason = Some(reason.to_owned());
                if st.state == BuildState::Queued {
                    st.state = BuildState::Cancelled;
                    st.finished_at = Some(utc_now_iso8601());
                    None
                } else {
                    st.child_pid
                }
            }
        };
        if let Some(pid) = pid_to_kill {
            kill_process_group(pid, Duration::ZERO);
        }
        if job.is_terminal() {
            job.done.notify_waiters();
            self.admit_notify.notify_waiters();
        }
        Ok(job.snapshot_json())
    }

    fn cancel_matching<F>(&self, pred: F, reason: &str)
    where
        F: Fn(&BuildJob) -> bool,
    {
        let ids: Vec<String> = {
            let jobs = self.jobs.lock().unwrap_or_else(|e| e.into_inner());
            jobs.iter()
                .filter(|(_, j)| !j.is_terminal() && pred(j))
                .map(|(k, _)| k.clone())
                .collect()
        };
        for id in ids {
            let _ = self.cancel(&id, reason);
        }
    }

    pub fn cancel_for_workspace(&self, ws_id: &str, reason: &str) {
        self.cancel_matching(|j| j.workspace_id == ws_id, reason);
    }

    pub fn has_active_for_workspace(&self, ws_id: &str) -> bool {
        let jobs = self.jobs.lock().unwrap_or_else(|e| e.into_inner());
        jobs.values()
            .any(|j| j.workspace_id == ws_id && !j.is_terminal())
    }

    /// Return `(active_builds, queued_builds)` counts (`Running` vs `Queued`).
    pub fn stats(&self) -> (usize, usize) {
        let jobs = self.jobs.lock().unwrap_or_else(|e| e.into_inner());
        let (mut active, mut queued) = (0usize, 0usize);
        for job in jobs.values() {
            match job.inner.lock().unwrap_or_else(|e| e.into_inner()).state {
                BuildState::Running => active += 1,
                BuildState::Queued => queued += 1,
                BuildState::Succeeded | BuildState::Failed | BuildState::Cancelled => {}
            }
        }
        (active, queued)
    }

    pub fn cancel_all_active(&self) {
        self.cancel_matching(|_| true, "shutdown");
    }
}

fn read_log_slice(path: &Path, offset: u64, max_bytes: usize) -> (String, u64) {
    if max_bytes == 0 {
        return (String::new(), offset);
    }
    let Ok(mut f) = File::open(path) else {
        return (String::new(), offset);
    };
    if f.seek(SeekFrom::Start(offset)).is_err() {
        return (String::new(), offset);
    }
    let mut buf = vec![0u8; max_bytes.min(MAX_BUILD_LOG_BYTES)];
    match f.read(&mut buf) {
        Ok(n) => {
            buf.truncate(n);
            (
                String::from_utf8_lossy(&buf).into_owned(),
                offset.saturating_add(n as u64),
            )
        }
        Err(_) => (String::new(), offset),
    }
}
