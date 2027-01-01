//! Synchronous bounded FIFO `BuildManager`: dynamic RAM-gated `lake build` admission,
//! pre-build idle worker shedding, `.lake/build` `OverlayTrie` spine-splitting, and RAII cleanup.

use crate::imports::{
    artifact_relpaths_for_module, compute_reverse_import_closure, module_to_rel_stem,
    relpath_to_module,
};
use crate::lean::{ApiError, LeanModuleName, RelPath};
use crate::lsp::WATCHED_FILE_CHANGED;
use crate::overlay::{apply_fs_ops, copy_dir_cow, list_layer_dir_from_map, write_file_atomic};
use crate::pool::{
    BuildAdmission, HostMemSnapshot, LspPool, ResourceScheduler, plan_build_threads,
};
use crate::projects::{ProjectManager, build_mount_plan_with_promoted_root, overlay_import_graph};
use crate::sandbox::{
    DirRole, MemoryReader, ProcessGroupGuard, Sandbox, monotonic_ms, terminate_tokio_child,
};
use crate::workspace::{WorkspaceRecord, purge_module_artifacts, scan_workspace_import_graph};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::fs::{self, OpenOptions};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex as StdMutex};
use std::time::{Duration, Instant};
use tokio::io::AsyncReadExt;
use tokio::sync::{Mutex as TokioMutex, Notify, Semaphore};

const MAX_BUILD_LOG_BYTES: usize = 2 * 1024 * 1024;

#[derive(Debug, Clone)]
pub struct BuildRequest {
    pub targets: Vec<String>,
    pub old: bool,
    pub timeout_s: f64,
    pub invalidate_dependents_of: Option<Vec<String>>,
    pub lean_threads: Option<usize>,
}

struct QueuedBuild {
    ticket: u64,
    ws_id: String,
}

// Note [FIFO build admission & per-workspace serialization]
//
// Concurrent `lake build` processes in the same workspace corrupt `.lake/build`
// traces/locks, while unbounded builds across workspaces OOM the host. `QueueState`
// gives each build request a monotonic FIFO ticket, admits at most one running build
// per workspace (`running_ws`), and lets only the earliest eligible waiter consult
// `ResourceScheduler::plan_build_admission` under `admit_lock`.
//
// `TicketGuard` removes the ticket (and decrements `active_builds` if promoted) on
// Drop, so client disconnects and timeouts can never wedge the FIFO queue.
struct QueueState {
    next_ticket: u64,
    running_ws: HashSet<String>,
    queued: VecDeque<QueuedBuild>,
}

struct TicketGuard {
    state: Arc<StdMutex<QueueState>>,
    notify: Arc<Notify>,
    ticket: u64,
    ws_id: String,
    promoted_to_running: bool,
    active_counter: Arc<AtomicUsize>,
}

impl Drop for TicketGuard {
    fn drop(&mut self) {
        {
            let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
            state.queued.retain(|entry| entry.ticket != self.ticket);
            if self.promoted_to_running {
                state.running_ws.remove(&self.ws_id);
                self.active_counter.fetch_sub(1, Ordering::AcqRel);
            }
        }
        self.notify.notify_waiters();
    }
}

pub struct BuildManager {
    gate: Arc<Semaphore>,
    explicit_build_slots: Option<usize>,
    effective_cpus: usize,
    headroom_mb: u64,
    admit_lock: TokioMutex<()>,
    admit_notify: Arc<Notify>,
    active_builds: Arc<AtomicUsize>,
    queue: Arc<StdMutex<QueueState>>,
    sandbox: Sandbox,
    lsp_pool: Arc<LspPool>,
    project_manager: Arc<ProjectManager>,
    scheduler: Arc<StdMutex<ResourceScheduler>>,
    memory_reader: MemoryReader,
}

impl BuildManager {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        build_slots: usize,
        explicit_build_slots: Option<usize>,
        effective_cpus: usize,
        headroom_mb: u64,
        sandbox: Sandbox,
        lsp_pool: Arc<LspPool>,
        project_manager: Arc<ProjectManager>,
        scheduler: Arc<StdMutex<ResourceScheduler>>,
        memory_reader: MemoryReader,
    ) -> Self {
        Self {
            gate: Arc::new(Semaphore::new(build_slots.max(1))),
            explicit_build_slots,
            effective_cpus: effective_cpus.max(1),
            headroom_mb,
            admit_lock: TokioMutex::new(()),
            admit_notify: Arc::new(Notify::new()),
            active_builds: Arc::new(AtomicUsize::new(0)),
            queue: Arc::new(StdMutex::new(QueueState {
                next_ticket: 1,
                running_ws: HashSet::new(),
                queued: VecDeque::new(),
            })),
            sandbox,
            lsp_pool,
            project_manager,
            scheduler,
            memory_reader,
        }
    }

    pub fn active_builds_handle(&self) -> (Arc<AtomicUsize>, Arc<Notify>) {
        (
            Arc::clone(&self.active_builds),
            Arc::clone(&self.admit_notify),
        )
    }

    pub fn has_active_for_workspace(&self, ws_id: &str) -> bool {
        let state = self.queue.lock().unwrap_or_else(|e| e.into_inner());
        state.running_ws.contains(ws_id) || state.queued.iter().any(|entry| entry.ws_id == ws_id)
    }

    pub fn stats(&self) -> (usize, usize) {
        let state = self.queue.lock().unwrap_or_else(|e| e.into_inner());
        (
            self.active_builds.load(Ordering::Acquire),
            state.queued.len(),
        )
    }

    fn validate_target(raw: &str) -> Result<String, ApiError> {
        if raw.is_empty() || raw.starts_with('-') {
            return Err(ApiError::bad_request(
                "invalid_build_target",
                format!("invalid build target: {raw:?}"),
            ));
        }
        if let Some((m, facet)) = raw.split_once(':') {
            LeanModuleName::parse(m)?;
            if facet.is_empty()
                || !facet
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-'))
            {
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

    async fn shed_to_headroom(
        &self,
        initial_closed: usize,
        initial_evicted: usize,
    ) -> (usize, usize) {
        let (mut closed, mut evicted) = (initial_closed, initial_evicted);
        if self.headroom_mb == 0 {
            return (closed, evicted);
        }
        let headroom_bytes = self.headroom_mb.saturating_mul(1024 * 1024);
        if (self.memory_reader)().1 >= headroom_bytes {
            return (closed, evicted);
        }
        closed += self.lsp_pool.close_all_idle_files().await;
        while (self.memory_reader)().1 < headroom_bytes {
            let _ = self.lsp_pool.refresh_and_read_pss_map().await;
            if self.lsp_pool.evict_largest_idle().await.is_some() {
                evicted += 1;
            } else {
                break;
            }
        }
        (closed, evicted)
    }

    /// Run a blocking `lake build` with bounded FIFO queue, RAM-gated admission, pre-build
    /// worker shedding, `.lake/build` CoW spine-splitting, and RAII kill on timeout/disconnect.
    pub async fn run_blocking(
        &self,
        ws_rec: Arc<WorkspaceRecord>,
        req: BuildRequest,
    ) -> Result<Value, ApiError> {
        if req.timeout_s <= 0.0 || !req.timeout_s.is_finite() {
            return Err(ApiError::bad_request(
                "invalid_request",
                "timeout_s must be positive",
            ));
        }
        let mut target_list = Vec::with_capacity(req.targets.len());
        for t in &req.targets {
            target_list.push(Self::validate_target(t)?);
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

        let t0 = Instant::now();
        let total_timeout = Duration::from_secs_f64(req.timeout_s.max(0.05));
        let deadline = t0 + total_timeout;
        let ws_id = ws_rec.workspace_id.as_str().to_owned();
        let project = ws_rec.project();

        let ticket = {
            let mut state = self.queue.lock().unwrap_or_else(|e| e.into_inner());
            let ticket = state.next_ticket;
            state.next_ticket += 1;
            state.queued.push_back(QueuedBuild {
                ticket,
                ws_id: ws_id.clone(),
            });
            ticket
        };
        let mut ticket_guard = TicketGuard {
            state: Arc::clone(&self.queue),
            notify: Arc::clone(&self.admit_notify),
            ticket,
            ws_id: ws_id.clone(),
            promoted_to_running: false,
            active_counter: Arc::clone(&self.active_builds),
        };

        let (_static_permit, eff_threads, pre_shed) = if self.explicit_build_slots.is_some() {
            let remaining = deadline
                .checked_duration_since(Instant::now())
                .ok_or_else(|| {
                    ApiError::timeout(
                        "build_timeout",
                        format!("build timed out after {:.1}s", total_timeout.as_secs_f64()),
                    )
                })?;
            let permit = tokio::time::timeout(remaining, Arc::clone(&self.gate).acquire_owned())
                .await
                .map_err(|_| {
                    ApiError::timeout(
                        "build_timeout",
                        format!("build timed out after {:.1}s", total_timeout.as_secs_f64()),
                    )
                })?
                .map_err(|_| {
                    ApiError::server_error(503, "gate_closed", true, "build gate closed")
                })?;
            {
                let mut state = self.queue.lock().unwrap_or_else(|e| e.into_inner());
                state.queued.retain(|entry| entry.ticket != ticket);
                state.running_ws.insert(ws_id.clone());
            }
            let active_before = self.active_builds.fetch_add(1, Ordering::AcqRel);
            ticket_guard.promoted_to_running = true;
            let (_, busy_lsp, _, _) = self.lsp_pool.session_breakdown().await;
            let threads = req.lean_threads.unwrap_or_else(|| {
                plan_build_threads(self.effective_cpus, active_before, busy_lsp)
            });
            let shed = self.shed_to_headroom(0, 0).await;
            (Some(permit), threads, shed)
        } else {
            loop {
                // Invariant: register both wakeups before checking FIFO admission so a
                // build finish or LSP worker release cannot be missed before awaiting.
                let admit_notified = self.admit_notify.notified();
                tokio::pin!(admit_notified);
                admit_notified.as_mut().enable();
                let pool_notified = self.lsp_pool.notified();
                tokio::pin!(pool_notified);
                pool_notified.as_mut().enable();

                let admitted = {
                    let _admit_guard = self.admit_lock.lock().await;
                    let is_first_eligible = {
                        let state = self.queue.lock().unwrap_or_else(|e| e.into_inner());
                        !state.running_ws.contains(&ws_id)
                            && state
                                .queued
                                .iter()
                                .find(|entry| !state.running_ws.contains(&entry.ws_id))
                                .is_some_and(|entry| entry.ticket == ticket)
                    };
                    if !is_first_eligible {
                        None
                    } else {
                        let (workers, watchdogs) = self.lsp_pool.collect_scheduler_metrics().await;
                        let (total_bytes, avail_bytes) = (self.memory_reader)();
                        let active = self.active_builds.load(Ordering::Acquire);
                        let est_pss = self
                            .scheduler
                            .lock()
                            .unwrap_or_else(|e| e.into_inner())
                            .est_build_pss_for_project(project.name.as_str());
                        let admission = self
                            .scheduler
                            .lock()
                            .unwrap_or_else(|e| e.into_inner())
                            .plan_build_admission(
                                HostMemSnapshot {
                                    total_bytes,
                                    avail_bytes,
                                    now_ms: monotonic_ms(),
                                },
                                self.effective_cpus,
                                active,
                                None,
                                est_pss,
                                &workers,
                                &watchdogs,
                            );
                        match admission {
                            BuildAdmission::Admit {
                                lean_threads,
                                close_docs,
                                evict_watchdogs,
                            } => {
                                {
                                    let mut state =
                                        self.queue.lock().unwrap_or_else(|e| e.into_inner());
                                    state.queued.retain(|entry| entry.ticket != ticket);
                                    state.running_ws.insert(ws_id.clone());
                                }
                                self.active_builds.fetch_add(1, Ordering::AcqRel);
                                ticket_guard.promoted_to_running = true;
                                self.admit_notify.notify_waiters();
                                let (closed, evicted) = self
                                    .lsp_pool
                                    .apply_scheduler_evictions(&close_docs, &evict_watchdogs)
                                    .await;
                                let shed = self.shed_to_headroom(closed, evicted).await;
                                Some((req.lean_threads.unwrap_or(lean_threads), shed))
                            }
                            BuildAdmission::Wait => None,
                        }
                    }
                };
                if let Some((threads, shed)) = admitted {
                    break (None, threads, shed);
                }
                let remaining =
                    deadline
                        .checked_duration_since(Instant::now())
                        .ok_or_else(|| {
                            ApiError::timeout(
                                "build_timeout",
                                format!(
                                    "build timed out after {:.1}s",
                                    total_timeout.as_secs_f64()
                                ),
                            )
                        })?;
                // Why: cap each sleep at 1s so host `MemAvailable` recovery from external
                // processes or kernel reclaim is re-polled even without an internal notify.
                let _ = tokio::time::timeout(remaining.min(Duration::from_secs(1)), async {
                    tokio::select! {
                        _ = &mut admit_notified => {},
                        _ = &mut pool_notified => {},
                    }
                })
                .await;
                if Instant::now() >= deadline {
                    return Err(ApiError::timeout(
                        "build_timeout",
                        format!("build timed out after {:.1}s", total_timeout.as_secs_f64()),
                    ));
                }
            }
        };

        let _fs = ws_rec.fs_lock.lock().await;
        if ws_rec.reclaimed.load(Ordering::Acquire) {
            return Err(ApiError::conflict(
                "workspace_reclaimed",
                format!("workspace was reclaimed: {ws_id}"),
            ));
        }

        // Note [Pre-build CoW spine splitting]
        //
        // In a fresh CoW workspace, `.lake/build` is a read-only symlink into the base
        // layer (see Note [Sparse CoW overlay]). Before spawning `lake build`, we find
        // every local module that `lake` may write artifacts for (targets, transitive
        // local imports, modified overlays, and invalidated dependents), split only
        // those `.lake/build` ancestor paths into real directories, and purge stale
        // `.olean`/`.trace` files for modified modules so Lake rebuilds them cleanly
        // without touching any untouched sibling `.olean` symlinks.
        let project = ws_rec.project();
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
        let (ws_path, proj_path) = (ws_rec.path.clone(), project.path.clone());
        let inv_owned = req.invalidate_dependents_of.clone().unwrap_or_default();
        let targets_split = target_list.clone();

        let (updated_trie, closure_opt, built_mods) = tokio::task::spawn_blocking(move || {
            let (mod_imports, mod_to_file, src_dirs) = match base_manifest {
                Some(ref manifest) => overlay_import_graph(manifest, &ws_path, &overlay_keys),
                None => scan_workspace_import_graph(&ws_path),
            };
            let mut seed_mods = BTreeSet::new();
            let mut broad_target = targets_split.is_empty();
            if targets_split.is_empty() {
                seed_mods.extend(mod_to_file.keys().cloned());
            } else {
                for target in &targets_split {
                    let module = target.split_once(':').map_or(target.as_str(), |(m, _)| m);
                    seed_mods.insert(module.to_owned());
                    if !mod_to_file.contains_key(module) {
                        broad_target = true;
                        let prefix = format!("{module}.");
                        let matched: Vec<String> = mod_to_file
                            .keys()
                            .filter(|local_mod| {
                                *local_mod == module || local_mod.starts_with(&prefix)
                            })
                            .cloned()
                            .collect();
                        if matched.is_empty() {
                            seed_mods.extend(mod_to_file.keys().cloned());
                        } else {
                            seed_mods.extend(matched);
                        }
                    }
                }
            }
            let mut overlay_mods = BTreeSet::new();
            for overlay_rel in &overlay_keys {
                if overlay_rel.ends_with(".lean")
                    && overlay_rel != "lakefile.lean"
                    && let Some(module) = relpath_to_module(overlay_rel, &src_dirs)
                {
                    overlay_mods.insert(module.clone());
                    if targets_split.is_empty() {
                        seed_mods.insert(module);
                    }
                }
            }
            for item in &inv_owned {
                if item.ends_with(".lean") {
                    if let Some(module) = relpath_to_module(item, &src_dirs) {
                        seed_mods.insert(module);
                    }
                } else {
                    seed_mods.insert(item.clone());
                }
            }
            let closure = (!inv_owned.is_empty()).then(|| {
                compute_reverse_import_closure(&mod_imports, &mod_to_file, &inv_owned, &src_dirs)
            });
            if let Some(ref rev_closure) = closure {
                seed_mods.extend(rev_closure.affected_modules.iter().cloned());
            }

            let mut all_split = seed_mods.clone();
            let mut import_queue: VecDeque<String> = seed_mods.iter().cloned().collect();
            while let Some(cur_mod) = import_queue.pop_front() {
                if let Some(imports) = mod_imports.get(&cur_mod) {
                    for imported in imports {
                        if mod_to_file.contains_key(imported) && all_split.insert(imported.clone())
                        {
                            import_queue.push_back(imported.clone());
                        }
                    }
                }
            }
            let mut purge_mods = overlay_mods.clone();
            if !overlay_mods.is_empty() {
                let overlay_vec: Vec<String> = overlay_mods.iter().cloned().collect();
                purge_mods.extend(
                    compute_reverse_import_closure(
                        &mod_imports,
                        &mod_to_file,
                        &overlay_vec,
                        &src_dirs,
                    )
                    .affected_modules,
                );
            }
            if let Some(ref rev_closure) = closure {
                purge_mods.extend(rev_closure.affected_modules.iter().cloned());
            }
            let base_has_olean = |module: &str| {
                let stem = module_to_rel_stem(module);
                proj_path
                    .join(format!(".lake/build/lib/lean/{stem}.olean"))
                    .is_file()
                    || proj_path
                        .join(format!(".lake/build/lib/{stem}.olean"))
                        .is_file()
            };
            let built_mods: BTreeSet<String> = all_split
                .iter()
                .filter(|m| seed_mods.contains(*m) || purge_mods.contains(*m) || !base_has_olean(m))
                .cloned()
                .collect();

            let mut trie = cur_trie;
            let mut dir_ops = Vec::new();
            for d in [
                ".lake",
                ".lake/build",
                ".lake/build/lib",
                ".lake/build/lib/lean",
                ".lake/build/ir",
                ".lake/build/bin",
            ] {
                dir_ops.extend(trie.split_dir(d, |lid, dir| {
                    list_layer_dir_from_map(&layer_paths, lid, dir)
                }));
            }
            if !dir_ops.is_empty() {
                apply_fs_ops(&ws_path, &dir_ops, &layer_paths).map_err(|e| {
                    ApiError::server_error(500, "build_split_failed", false, format!("{e}"))
                })?;
            }

            let base_id = trie.base_layer_id().to_owned();
            let (mut writable, mut preserve) = (BTreeSet::new(), BTreeSet::new());
            for m in &all_split {
                let keep = !purge_mods.contains(m);
                for art in artifact_relpaths_for_module(m) {
                    if keep {
                        preserve.insert(art.clone());
                    }
                    writable.insert(art);
                }
                let stem = module_to_rel_stem(m);
                let (psub, leaf) = stem
                    .rsplit_once('/')
                    .map_or((None, stem.as_str()), |(p, l)| (Some(p), l));
                let ldot = format!("{leaf}.");
                for rsub in [".lake/build/lib/lean", ".lake/build/lib", ".lake/build/ir"] {
                    let drel = psub.map_or_else(|| rsub.to_owned(), |p| format!("{rsub}/{p}"));
                    for entry in list_layer_dir_from_map(&layer_paths, &base_id, &drel) {
                        if entry == leaf || entry.starts_with(&ldot) {
                            let full = format!("{drel}/{entry}");
                            if keep {
                                preserve.insert(full.clone());
                            }
                            writable.insert(full);
                        }
                    }
                }
            }
            if broad_target {
                for rsub in [".lake/build/lib", ".lake/build/bin"] {
                    for entry in list_layer_dir_from_map(&layer_paths, &base_id, rsub) {
                        if rsub == ".lake/build/lib" && entry == "lean" {
                            continue;
                        }
                        let full = format!("{rsub}/{entry}");
                        if proj_path.join(&full).is_file() {
                            preserve.insert(full.clone());
                            writable.insert(full);
                        }
                    }
                }
            }
            let need_cfg =
                trie.is_beneath_symlink(".lake/config") && proj_path.join(".lake/config").exists();
            if need_cfg {
                writable.insert(".lake/config".to_owned());
            }

            let mut copies: Vec<(String, PathBuf)> = Vec::new();
            for rel in &preserve {
                let cand = ws_path.join(rel);
                if (trie.is_beneath_symlink(rel)
                    || cand
                        .symlink_metadata()
                        .is_ok_and(|m| m.file_type().is_symlink()))
                    && let Ok(canon) = fs::canonicalize(&cand)
                    && canon.is_file()
                {
                    copies.push((rel.clone(), canon));
                }
            }

            if !writable.is_empty() {
                let ops = trie.split_for_writable_paths(&writable, |lid, d| {
                    list_layer_dir_from_map(&layer_paths, lid, d)
                });
                apply_fs_ops(&ws_path, &ops, &layer_paths).map_err(|e| {
                    ApiError::server_error(500, "build_split_failed", false, format!("{e}"))
                })?;
                for (rel, src_c) in copies {
                    let dst = ws_path.join(&rel);
                    if let Ok(bytes) = fs::read(&src_c) {
                        let mt = fs::metadata(&src_c).and_then(|m| m.modified()).ok();
                        if write_file_atomic(&dst, &bytes).is_ok()
                            && let Some(t) = mt
                            && let Ok(f) = OpenOptions::new().write(true).open(&dst)
                        {
                            let _ = f.set_modified(t);
                        }
                    }
                }
                if need_cfg {
                    let (src_c, dst_c) =
                        (proj_path.join(".lake/config"), ws_path.join(".lake/config"));
                    let r = if src_c.is_dir() {
                        copy_dir_cow(&src_c, &dst_c)
                    } else {
                        fs::read(&src_c).and_then(|b| write_file_atomic(&dst_c, &b))
                    };
                    r.map_err(|e| {
                        ApiError::server_error(500, "build_split_failed", false, format!("{e}"))
                    })?;
                }
            }
            if let Some(ref c) = closure {
                for m in &c.affected_modules {
                    purge_module_artifacts(&ws_path, m, &src_dirs);
                }
            }
            Ok::<_, ApiError>((trie, closure, built_mods))
        })
        .await
        .map_err(|e| ApiError::server_error(500, "build_split_failed", false, format!("{e}")))??;

        ws_rec.inner.lock().unwrap_or_else(|e| e.into_inner()).trie = updated_trie;
        if let Some(ref c) = closure_opt {
            for m in &c.affected_modules {
                if !target_list.contains(m) {
                    target_list.push(m.clone());
                }
            }
        }

        let plan = build_mount_plan_with_promoted_root(
            &project,
            &ws_rec.path,
            DirRole::WritableWorkspace,
            &self.project_manager.base_project_roots(),
            Some(self.project_manager.promoted_root()),
        )?;
        let lake_cand = project.toolchain_dir.join("bin/lake");
        let lake_bin = if lake_cand.is_file() {
            lake_cand.to_string_lossy().into_owned()
        } else {
            "lake".to_owned()
        };
        let mut argv = vec![lake_bin];
        if req.old {
            argv.push("--old".into());
        }
        argv.extend(["build".into(), "--no-ansi".into()]);
        argv.extend(target_list.iter().cloned());
        let env = BTreeMap::from([(
            "LEAN_NUM_THREADS".to_owned(),
            eff_threads.max(1).to_string(),
        )]);

        let mut child = self
            .sandbox
            .spawn(&plan, &project.toolchain_dir, &argv, &env, false)
            .map_err(|e| ApiError::server_error(500, "spawn_failed", false, format!("{e}")))?;
        let mut pg_guard = ProcessGroupGuard::new(child.id());
        let (mut stdout, mut stderr) = (child.stdout.take(), child.stderr.take());

        let rem = deadline
            .checked_duration_since(Instant::now())
            .unwrap_or(Duration::from_millis(1));
        let run_fut = async {
            let (mut out_b, mut err_b) = (Vec::new(), Vec::new());
            let ((), ()) = tokio::join!(
                async {
                    if let Some(mut r) = stdout.take() {
                        let _ = r.read_to_end(&mut out_b).await;
                    }
                },
                async {
                    if let Some(mut r) = stderr.take() {
                        let _ = r.read_to_end(&mut err_b).await;
                    }
                },
            );
            (child.wait().await, out_b, err_b)
        };

        let (exit_code, log_text) = match tokio::time::timeout(rem, run_fut).await {
            Ok((status, mut out_b, err_b)) => {
                pg_guard.disarm();
                if !err_b.is_empty() {
                    if !out_b.is_empty() && !out_b.ends_with(b"\n") {
                        out_b.push(b'\n');
                    }
                    out_b.extend_from_slice(&err_b);
                }
                if out_b.len() > MAX_BUILD_LOG_BYTES {
                    out_b.truncate(MAX_BUILD_LOG_BYTES);
                }
                let code = status.ok().and_then(|s| s.code()).unwrap_or(-1);
                (code, String::from_utf8_lossy(&out_b).into_owned())
            }
            Err(_) => {
                terminate_tokio_child(&mut child, Duration::from_millis(500)).await;
                pg_guard.disarm();
                return Err(ApiError::timeout(
                    "build_timeout",
                    format!("build timed out after {:.1}s", total_timeout.as_secs_f64()),
                ));
            }
        };

        ws_rec.touch();
        let ok = exit_code == 0;
        if ok {
            ws_rec
                .inner
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .built_local_modules
                .extend(built_mods);
            let watched: Vec<_> = RelPath::parse("lakefile.toml")
                .map(|r| vec![(r, WATCHED_FILE_CHANGED)])
                .unwrap_or_default();
            self.lsp_pool.notify_if_warm(&ws_id, &watched, true).await;
        }

        let elapsed_s = t0.elapsed().as_secs_f64();
        let mut resp = json!({
            "ok": ok,
            "workspace_id": ws_id,
            "project": project.name.as_str(),
            "state": if ok { "succeeded" } else { "failed" },
            "status": if ok { "succeeded" } else { "failed" },
            "targets": target_list,
            "exit_code": exit_code,
            "elapsed_s": (elapsed_s * 10_000.0).round() / 10_000.0,
            "elapsed_ms": (elapsed_s * 1000.0 * 100.0).round() / 100.0,
            "lean_threads": eff_threads,
            "pre_build_shed": { "closed_files": pre_shed.0, "evicted_sessions": pre_shed.1 },
            "log": log_text,
        });
        if let Some(c) = closure_opt
            && let Some(m) = resp.as_object_mut()
        {
            m.insert("invalidated".into(), json!(c));
        }
        Ok(resp)
    }
}
