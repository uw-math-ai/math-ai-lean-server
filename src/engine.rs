//! Core `LeanEngine` orchestrating projects, workspaces, shared slots, LSP pool,
//! build manager, watchdog, `/v1/health`, and graceful shutdown.

use crate::builds::{BuildManager, BuildRequest};
use crate::imports::{
    WorkerRoute, extract_lean_imports, find_shared_slot_lib_root, is_lakefile_or_toolchain_path,
    module_to_rel_stem, parse_lean_header, relpath_to_module, route_check_guarded,
    shared_slot_relpath,
};
use crate::lean::{
    ApiError, OneBasedCol, OneBasedLine, RelPath, SessionGen, Sha256Hex, WorkspaceId, sha256_hex,
};
use crate::lsp::{LeanLspSession, LspCheckResult, LspSessionConfig, summarize_check_results};
use crate::overlay::resolve_readable_within_roots;
use crate::pool::{
    CheckGate, LspPool, ResourceScheduler, SessionSpawner, WorkspaceMailbox, auto_size_concurrency,
    check_queue_budget, plan_build_threads,
};
use crate::projects::{
    LayerManifest, LayerPin, ProjectManager, build_mount_plan_with_promoted_root,
};
use crate::sandbox::{
    DirRole, MemoryReader, ProcTreeSnapshot, Sandbox, ServerLock, read_effective_cpu_count,
    read_effective_memory_bytes, read_hostname, read_open_fd_count, read_vm_max_map_count,
    sweep_stale_staging_dirs,
};
use crate::slots::{HEAVY_BODY_PREFIX_MIN_LINES, SharedSlotPool};
use crate::workspace::{LAKE_CONFIG_FILES, WorkspaceManager, WorkspaceRecord};
use crate::{ProjectSpec, ServerConfig};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::fs;
use std::os::unix::fs::MetadataExt;
use std::path::Path;
use std::sync::atomic::{AtomicU8, AtomicU64, Ordering};
use std::sync::{Arc, Mutex as StdMutex};
use std::time::{Duration, Instant};
use tokio::sync::watch;

const STATE_READY: u8 = 0;
const STATE_DRAINING: u8 = 1;
const STATE_STOPPED: u8 = 2;

pub struct LeanEngine {
    pub config: ServerConfig,
    pub sandbox: Sandbox,
    pub project_manager: Arc<ProjectManager>,
    pub workspace_manager: Arc<WorkspaceManager>,
    pub slots: Arc<SharedSlotPool>,
    pub check_gate: Arc<CheckGate>,
    pub mailbox: Arc<WorkspaceMailbox>,
    pub lsp_pool: Arc<LspPool>,
    pub build_manager: Arc<BuildManager>,
    pub scheduler: Arc<StdMutex<ResourceScheduler>>,
    pub max_lsp_sessions: usize,
    pub lsp_threads_per_session: usize,
    pub max_concurrent_checks: usize,
    pub ephemeral_slots_per_layer: usize,
    pub max_session_mem_mb: u64,
    pub build_slots: usize,
    cpu_count: usize,
    ws_dependency_build_mode: String,
    started_at: Instant,
    state: AtomicU8,
    memory_reader: MemoryReader,
    _server_lock: ServerLock,
    watchdog_stop: watch::Sender<bool>,
    watchdog_handle: StdMutex<Option<tokio::task::JoinHandle<()>>>,
    shared_header_slot_checks: AtomicU64,
    workspace_dedicated_checks: AtomicU64,
}

// Why: key heavy workspace files (`>= 250` lines) by `(ws_id, rel_path)` rather than
// raw body prefix so a workspace's own long module stays pinned to its warm slot even
// when an agent edits lines near the top of that file.
fn heavy_workspace_file_affinity(ws_id: &str, rel: &RelPath, content: &str) -> Option<Sha256Hex> {
    (content.lines().count() >= HEAVY_BODY_PREFIX_MIN_LINES)
        .then(|| sha256_hex(format!("ws:{ws_id}:{}", rel.as_str()).as_bytes()))
}

fn resolve_module_olean(layer_root: &Path, module: &str) -> Option<std::path::PathBuf> {
    let stem = module_to_rel_stem(module);
    let lean_layout = layer_root.join(format!(".lake/build/lib/lean/{stem}.olean"));
    if lean_layout.is_file() {
        return Some(lean_layout);
    }
    let legacy_layout = layer_root.join(format!(".lake/build/lib/{stem}.olean"));
    legacy_layout.is_file().then_some(legacy_layout)
}

fn oleans_identical(path_a: &Path, path_b: &Path) -> bool {
    let (Ok(meta_a), Ok(meta_b)) = (fs::metadata(path_a), fs::metadata(path_b)) else {
        return false;
    };
    // Fast path: symlinked CoW layers share the exact same underlying inode.
    if meta_a.dev() == meta_b.dev() && meta_a.ino() == meta_b.ino() {
        return true;
    }
    meta_a.len() == meta_b.len() && fs::read(path_a).ok() == fs::read(path_b).ok()
}

// Note [Sticky warm layers across rebases]
//
// In a 16-agent swarm, Agent A frequently compiles and promotes a new layer containing
// `ModuleA.olean`. Agents B..P working on unrelated modules rebase onto the new layer;
// if every rebase forced them onto fresh slots for the new layer, every agent would
// pay a 15-60s cold Mathlib re-import even though none of their own imports changed.
//
// `layers_have_identical_import_env` checks whether `layer_a` and `layer_b` expose a
// bit-for-bit identical toolchain, Lake config, and transitive `.olean` set for the
// file being checked. When true, the agent can keep using its already-warm slot on
// the older layer safely with zero cold restart.
fn layers_have_identical_import_env(
    layer_a: &ProjectSpec,
    manifest_a: &LayerManifest,
    layer_b: &ProjectSpec,
    manifest_b: &LayerManifest,
    transitive_imports: &BTreeSet<String>,
) -> bool {
    if layer_a.toolchain != layer_b.toolchain {
        return false;
    }
    for config_file in LAKE_CONFIG_FILES {
        if manifest_a.files.get(*config_file) != manifest_b.files.get(*config_file) {
            return false;
        }
    }
    for module in transitive_imports {
        match (
            manifest_a.mod_to_file.get(module),
            manifest_b.mod_to_file.get(module),
        ) {
            (None, None) => {}
            (Some(rel_a), Some(rel_b)) if rel_a == rel_b => {
                if manifest_a.files.get(rel_a) != manifest_b.files.get(rel_b) {
                    return false;
                }
                match (
                    resolve_module_olean(&layer_a.path, module),
                    resolve_module_olean(&layer_b.path, module),
                ) {
                    (Some(olean_a), Some(olean_b)) if oleans_identical(&olean_a, &olean_b) => {}
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    true
}

impl LeanEngine {
    pub fn new(config: ServerConfig) -> Result<Arc<Self>, ApiError> {
        config.validate()?;
        let server_lock = ServerLock::acquire(&config.work_root)?;
        let _ = sweep_stale_staging_dirs(&config.work_root);
        let sandbox = Sandbox::detect(config.sandbox_mode)?;

        let cgroup_root = config.cgroup_root.clone();
        let memory_reader: MemoryReader =
            Arc::new(move || read_effective_memory_bytes(cgroup_root.as_deref()));

        let (total_ram, avail_ram) = memory_reader();
        let boot_ram = if avail_ram > 0 {
            avail_ram.min(total_ram)
        } else {
            total_ram
        };
        let cpu_count = config
            .effective_cpus_override
            .unwrap_or_else(read_effective_cpu_count)
            .max(1);
        let budgets =
            auto_size_concurrency(if boot_ram > 0 { boot_ram } else { total_ram }, cpu_count);
        let scheduler = Arc::new(StdMutex::new(
            ResourceScheduler::new(boot_ram)
                .with_watchdog_idle_ttl_ms((config.lsp_idle_ttl_s.max(1.0) * 1000.0) as u64),
        ));
        let dynamic_mode = config.max_lsp_sessions.is_none();

        let max_lsp_sessions = config.max_lsp_sessions.unwrap_or(budgets.max_lsp_sessions);
        let lsp_threads = config
            .lsp_threads_per_session
            .unwrap_or(budgets.lsp_threads_per_session);
        let max_concurrent_checks = config.max_concurrent_checks.unwrap_or_else(|| {
            if dynamic_mode {
                (cpu_count / lsp_threads.max(1)).clamp(2, 24)
            } else {
                budgets.max_concurrent_checks
            }
        });
        let ephemeral_slots = config.ephemeral_slots_per_layer.unwrap_or_else(|| {
            if dynamic_mode {
                // Why: size the virtual slot pool at ~1 slot per 2.25 GiB after reserving
                // 3.5 GiB for the OS/daemon, floored by `max_concurrent_checks`, so dynamic
                // hosts keep enough distinct warm slots for heavy files without over-spawning.
                let ram_gb = (if boot_ram > 0 { boot_ram } else { total_ram }) as f64
                    / (1024.0 * 1024.0 * 1024.0);
                let ram_slots = if ram_gb < 10.0 {
                    1
                } else {
                    (((ram_gb - 3.5).max(1.0) / 2.25).floor() as usize).clamp(1, 24)
                };
                ram_slots.max(max_concurrent_checks).min(24)
            } else {
                budgets.ephemeral_slots_per_layer
            }
        });
        let max_session_mem_mb = config
            .max_session_mem_mb
            .unwrap_or(budgets.max_session_mem_mb);
        let build_slots = config.build_slots.unwrap_or(budgets.build_slots);
        let headroom_mb = config
            .build_memory_headroom_mb
            .unwrap_or(budgets.build_memory_headroom_mb);

        let project_manager = Arc::new(ProjectManager::new(
            config.projects.clone(),
            &config.work_root,
            config.max_promoted_layers,
        )?);
        let workspace_manager = Arc::new(WorkspaceManager::new(&config.work_root)?);
        let slots = Arc::new(SharedSlotPool::new(
            &config.work_root,
            ephemeral_slots,
            config.ephemeral_cache_size,
        )?);
        slots.set_extra_ro_roots(project_manager.allowed_ro_roots());
        let mailbox = Arc::new(WorkspaceMailbox::new());

        let shims_dir = config.work_root.join("shims");
        fs::create_dir_all(&shims_dir)
            .map_err(|e| ApiError::server_error(500, "shims_init_failed", false, format!("{e}")))?;
        let shims_dir = fs::canonicalize(&shims_dir).unwrap_or(shims_dir);

        // Why: under an isolated sandbox (`bwrap`), base layers are mounted read-only,
        // so `lake serve` must never attempt implicit dependency builds (`"never"`).
        let ws_dep_mode = config.lsp_dependency_build_mode.clone().unwrap_or_else(|| {
            if sandbox.is_isolated() {
                "never".to_owned()
            } else {
                "once".to_owned()
            }
        });

        let spawner: SessionSpawner = {
            let slots_c = Arc::clone(&slots);
            let ws_c = Arc::clone(&workspace_manager);
            let promoted_root = project_manager.promoted_root().to_path_buf();
            let base_roots = project_manager.base_project_roots();
            let sb = sandbox.clone();
            let (max_open, init_to, max_mem, max_hb, dep_mode, shims, argv) = (
                config.max_open_files,
                Duration::from_secs_f64(config.lsp_init_timeout_s.max(1.0)),
                config.lsp_max_memory_mb,
                config.lsp_max_heartbeats,
                ws_dep_mode.clone(),
                shims_dir,
                config.lsp_server_argv.clone(),
            );
            Arc::new(move |key: &str, session_gen: SessionGen| {
                let mut ro_binds = vec![shims.clone()];
                for r in &base_roots {
                    if !ro_binds.contains(r) {
                        ro_binds.push(r.clone());
                    }
                }
                if let Some(info) = slots_c.lookup_slot(key) {
                    let plan = build_mount_plan_with_promoted_root(
                        &info.project,
                        &info.path,
                        DirRole::ReadOnlyEphemeralSlot,
                        &ro_binds,
                        Some(&promoted_root),
                    )?;
                    let on_close = slots_c.register_lsp_generation(key, session_gen);
                    Ok(Arc::new(LeanLspSession::new(LspSessionConfig {
                        session_gen,
                        project_name: info.project.name.as_str().to_owned(),
                        workspace_dir: info.path,
                        toolchain_dir: info.project.toolchain_dir,
                        mount_plan: plan,
                        sandbox: sb.clone(),
                        lean_threads: lsp_threads,
                        max_open_files: max_open,
                        init_timeout: init_to,
                        max_memory_mb: max_mem,
                        max_heartbeats: max_hb,
                        dependency_build_mode: "never".to_owned(),
                        shims_dir: Some(shims.clone()),
                        server_argv: argv.clone(),
                        on_close,
                    })))
                } else {
                    let rec = ws_c.get(key)?;
                    let project = rec.project();
                    let plan = build_mount_plan_with_promoted_root(
                        &project,
                        &rec.path,
                        DirRole::WritableWorkspace,
                        &ro_binds,
                        Some(&promoted_root),
                    )?;
                    Ok(Arc::new(LeanLspSession::new(LspSessionConfig {
                        session_gen,
                        project_name: project.name.as_str().to_owned(),
                        workspace_dir: rec.path.clone(),
                        toolchain_dir: project.toolchain_dir,
                        mount_plan: plan,
                        sandbox: sb.clone(),
                        lean_threads: lsp_threads,
                        max_open_files: max_open,
                        init_timeout: init_to,
                        max_memory_mb: max_mem,
                        max_heartbeats: max_hb,
                        dependency_build_mode: dep_mode.clone(),
                        shims_dir: Some(shims.clone()),
                        server_argv: argv.clone(),
                        on_close: None,
                    })))
                }
            })
        };

        let lsp_pool = Arc::new(LspPool::new(
            max_lsp_sessions,
            spawner,
            Arc::clone(&memory_reader),
            Arc::clone(&scheduler),
            dynamic_mode,
        ));
        let build_manager = Arc::new(BuildManager::new(
            build_slots,
            config.build_slots,
            cpu_count,
            headroom_mb,
            sandbox.clone(),
            Arc::clone(&lsp_pool),
            Arc::clone(&project_manager),
            Arc::clone(&scheduler),
            Arc::clone(&memory_reader),
        ));
        let (active_builds_ctr, build_notify) = build_manager.active_builds_handle();
        let check_gate = Arc::new(CheckGate::with_build_load(
            max_concurrent_checks,
            active_builds_ctr,
            build_notify,
        ));

        let (watchdog_stop, mut watchdog_rx) = watch::channel(false);
        let engine = Arc::new(Self {
            config: config.clone(),
            sandbox,
            project_manager,
            workspace_manager,
            slots,
            check_gate,
            mailbox,
            lsp_pool,
            build_manager,
            scheduler,
            max_lsp_sessions,
            lsp_threads_per_session: lsp_threads,
            max_concurrent_checks,
            ephemeral_slots_per_layer: ephemeral_slots,
            max_session_mem_mb,
            build_slots,
            cpu_count,
            ws_dependency_build_mode: ws_dep_mode,
            started_at: Instant::now(),
            state: AtomicU8::new(STATE_READY),
            memory_reader,
            _server_lock: server_lock,
            watchdog_stop,
            watchdog_handle: StdMutex::new(None),
            shared_header_slot_checks: AtomicU64::new(0),
            workspace_dedicated_checks: AtomicU64::new(0),
        });

        if config.watchdog_interval_s > 0.0 && tokio::runtime::Handle::try_current().is_ok() {
            let weak = Arc::downgrade(&engine);
            let interval = Duration::from_secs_f64(config.watchdog_interval_s.max(0.05));
            let handle = tokio::spawn(async move {
                let mut ticker = tokio::time::interval(interval);
                ticker.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Skip);
                ticker.tick().await;
                loop {
                    tokio::select! {
                        _ = ticker.tick() => {
                            let Some(eng) = weak.upgrade() else { break };
                            eng.run_watchdog_tick().await;
                        }
                        _ = watchdog_rx.changed() => {
                            if *watchdog_rx.borrow() { break; }
                        }
                    }
                }
            });
            *engine
                .watchdog_handle
                .lock()
                .unwrap_or_else(|e| e.into_inner()) = Some(handle);
        }
        Ok(engine)
    }

    pub fn state_str(&self) -> &'static str {
        match self.state.load(Ordering::Acquire) {
            STATE_READY => "ready",
            STATE_DRAINING => "draining",
            _ => "stopped",
        }
    }

    fn ensure_ready(&self) -> Result<(), ApiError> {
        if self.state.load(Ordering::Acquire) != STATE_READY {
            return Err(ApiError::server_error(
                503,
                "server_shutting_down",
                true,
                "server is shutting down",
            ));
        }
        Ok(())
    }

    pub fn begin_drain(&self) {
        let _ = self.state.compare_exchange(
            STATE_READY,
            STATE_DRAINING,
            Ordering::AcqRel,
            Ordering::Acquire,
        );
    }

    pub fn list_projects(&self) -> Value {
        let items = self.project_manager.list_projects();
        json!({ "ok": true, "layers": items, "projects": items })
    }

    pub fn list_workspaces(&self) -> Value {
        let items: Vec<Value> = self
            .workspace_manager
            .list_active()
            .into_iter()
            .map(|r| {
                let m = r.inner.lock().unwrap_or_else(|e| e.into_inner());
                json!({
                    "workspace_id": r.workspace_id.as_str(),
                    "project": m.project.name.as_str(),
                    "base_layer": m.project.name.as_str(),
                    "toolchain": m.project.toolchain,
                    "overlay_file_count": m.overlay_files.len(),
                    "file_count": m.manifest.len(),
                })
            })
            .collect();
        json!({ "ok": true, "workspaces": items })
    }

    // ── Ephemeral check & goal ──────────────────────────────────────────────

    pub async fn check_ephemeral(
        &self,
        project_name: &str,
        content: &str,
        file_name: &str,
        timeout_s: f64,
        include_error_goals: bool,
        max_error_goals: usize,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let (project, _pin) = self.project_manager.get_project_pinned(project_name)?;
        self.slots
            .check(
                &project,
                content,
                file_name,
                Duration::from_secs_f64(timeout_s.max(0.1)),
                include_error_goals,
                max_error_goals,
                &self.check_gate,
                &self.lsp_pool,
            )
            .await
    }

    pub async fn goal_ephemeral(
        &self,
        project_name: &str,
        content: &str,
        file_name: &str,
        line: OneBasedLine,
        col: Option<OneBasedCol>,
        timeout_s: f64,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let (project, _pin) = self.project_manager.get_project_pinned(project_name)?;
        self.slots
            .goal(
                &project,
                content,
                file_name,
                line,
                col,
                Duration::from_secs_f64(timeout_s.max(0.1)),
                &self.check_gate,
                &self.lsp_pool,
            )
            .await
    }

    // ── Workspace operations ────────────────────────────────────────────────

    pub async fn sync_workspace_inline(
        &self,
        ws_id: &WorkspaceId,
        project_name: Option<&str>,
        files: &BTreeMap<String, String>,
        deleted_files: &[String],
        restore_to_base: &[String],
        full: bool,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let (project, _pin) = match project_name {
            Some(name) => {
                let (p, pin) = self.project_manager.get_project_pinned(name)?;
                (p, Some(pin))
            }
            None => (self.workspace_manager.get(ws_id.as_str())?.project(), None),
        };
        self.workspace_manager
            .sync_inline(
                ws_id,
                &project,
                files,
                deleted_files,
                restore_to_base,
                full,
                &self.project_manager,
                &self.lsp_pool,
            )
            .await
    }

    pub async fn rebase_workspace(
        &self,
        ws_id: &str,
        target_layer: &str,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let _mb = self
            .mailbox
            .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
        let (target, target_pin) = self.project_manager.get_project_pinned(target_layer)?;
        let mut res = self
            .workspace_manager
            .rebase(
                ws_id,
                &target,
                Some(target_pin),
                &self.project_manager,
                &self.sandbox,
                &self.lsp_pool,
            )
            .await?;

        let prev_layer = res
            .get("previous_layer")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_owned();
        let mut evicted_slots = 0usize;

        if !prev_layer.is_empty() && prev_layer != target.name.as_str() {
            let mut candidate_orphans = BTreeSet::from([prev_layer]);
            let stickies = self.slots.ws_sticky_entries(ws_id);
            if !stickies.is_empty()
                && let Ok(rec) = self.workspace_manager.get(ws_id)
                && let Ok(t_manifest) = self.project_manager.get_or_scan_manifest(&target).await
            {
                let allowed_ro = self.project_manager.allowed_ro_roots();
                for (rel_str, warm_layer, sticky) in stickies {
                    if warm_layer == target.name.as_str() {
                        continue;
                    }
                    let mut still_valid = false;
                    if let Ok(rel) = RelPath::parse_writable(&rel_str)
                        && let Ok((w_proj, _wpin)) =
                            self.project_manager.get_project_pinned(&warm_layer)
                        && let Ok(w_manifest) =
                            self.project_manager.get_or_scan_manifest(&w_proj).await
                        && let Ok(resolved) =
                            resolve_readable_within_roots(&rec.path, &rel, &allowed_ro)
                        && let Ok(content) = fs::read_to_string(&resolved)
                    {
                        let own = relpath_to_module(rel.as_str(), &t_manifest.src_dirs);
                        let (mut trans, mut q) = (BTreeSet::new(), VecDeque::new());
                        for imp in extract_lean_imports(&content) {
                            if own.as_deref() != Some(imp.as_str()) && trans.insert(imp.clone()) {
                                q.push_back(imp);
                            }
                        }
                        while let Some(cur) = q.pop_front() {
                            if let Some(deps) = t_manifest.mod_imports.get(&cur) {
                                for d in deps {
                                    if own.as_deref() != Some(d.as_str()) && trans.insert(d.clone())
                                    {
                                        q.push_back(d.clone());
                                    }
                                }
                            }
                        }
                        still_valid = layers_have_identical_import_env(
                            &w_proj,
                            &w_manifest,
                            &target,
                            &t_manifest,
                            &trans,
                        );
                    }
                    if !still_valid {
                        evicted_slots += self
                            .slots
                            .evict_stale_layer_slots(
                                &warm_layer,
                                std::slice::from_ref(&sticky),
                                false,
                                &self.lsp_pool,
                            )
                            .await;
                        self.slots.remove_ws_sticky_rel(ws_id, &rel_str);
                        candidate_orphans.insert(warm_layer);
                    }
                }
            }
            let active_ws: BTreeSet<String> = self
                .workspace_manager
                .list_active()
                .iter()
                .map(|r| r.project().name.as_str().to_owned())
                .collect();
            let active_stickies: BTreeSet<String> =
                self.slots.active_warm_layer_names().into_iter().collect();
            for stale in candidate_orphans {
                if !active_ws.contains(&stale) && !active_stickies.contains(&stale) {
                    evicted_slots += self
                        .slots
                        .evict_stale_layer_slots(&stale, &[], true, &self.lsp_pool)
                        .await;
                }
            }
        }
        if let Some(m) = res.as_object_mut() {
            m.insert("evicted_ephemeral_slots".into(), json!(evicted_slots));
        }
        Ok(res)
    }

    async fn decide_single_file_route(
        &self,
        rec: &Arc<WorkspaceRecord>,
        rel: &RelPath,
    ) -> Result<
        (
            ProjectSpec,
            ProjectSpec,
            Option<LayerPin>,
            String,
            WorkerRoute,
        ),
        ApiError,
    > {
        let allowed_ro = self.project_manager.allowed_ro_roots();
        let (project, content, overlay_keys, built_local, deleted_local) = {
            let _fs = rec.fs_lock.lock().await;
            if rec.reclaimed.load(Ordering::Acquire) {
                return Err(ApiError::conflict(
                    "workspace_reclaimed",
                    format!("workspace was reclaimed: {}", rec.workspace_id.as_str()),
                ));
            }
            let resolved = resolve_readable_within_roots(&rec.path, rel, &allowed_ro)?;
            if !resolved.is_file() {
                return Err(ApiError::not_found(
                    "file_not_found",
                    format!("file not found in workspace: {}", rel.as_str()),
                ));
            }
            let bytes = fs::read(&resolved).map_err(|e| {
                ApiError::not_found(
                    "file_not_found",
                    format!("cannot read {}: {e}", rel.as_str()),
                )
            })?;
            let meta = rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            (
                meta.project.clone(),
                String::from_utf8_lossy(&bytes).into_owned(),
                meta.overlay_files.keys().cloned().collect::<Vec<_>>(),
                meta.built_local_modules.clone(),
                meta.deleted_local_modules.clone(),
            )
        };

        let layer_pin = self
            .project_manager
            .get_project_pinned(project.name.as_str())
            .ok()
            .map(|(_, pin)| pin);
        let base_manifest = self.project_manager.get_or_scan_manifest(&project).await?;
        let src_dirs = &base_manifest.src_dirs;
        let has_lakefile_ov = overlay_keys
            .iter()
            .any(|k| is_lakefile_or_toolchain_path(k));
        let parsed = parse_lean_header(&content);
        let header_sha = sha256_hex(parsed.normalized_lines.join("\n").as_bytes());
        let own_mod = relpath_to_module(rel.as_str(), src_dirs);

        let (mut ov_imports, mut ws_local_mods) = (BTreeMap::new(), BTreeSet::new());
        for ov_rel in &overlay_keys {
            if ov_rel == rel.as_str() || !ov_rel.ends_with(".lean") || ov_rel == "lakefile.lean" {
                continue;
            }
            if let Some(m) = relpath_to_module(ov_rel, src_dirs) {
                ws_local_mods.insert(m.clone());
                let p = rec.path.join(ov_rel);
                if p.symlink_metadata()
                    .is_ok_and(|md| md.file_type().is_file())
                    && let Ok(text) = fs::read_to_string(&p)
                {
                    ov_imports.insert(m, extract_lean_imports(&text));
                }
            }
        }
        for m in built_local.iter().chain(deleted_local.iter()) {
            if own_mod.as_deref() != Some(m.as_str()) {
                ws_local_mods.insert(m.clone());
            }
        }

        let (mut trans, mut q) = (BTreeSet::new(), VecDeque::new());
        for imp in parsed.imports {
            if own_mod.as_deref() != Some(imp.as_str()) && trans.insert(imp.clone()) {
                q.push_back(imp);
            }
        }
        while let Some(cur) = q.pop_front() {
            if let Some(deps) = ov_imports
                .get(&cur)
                .or_else(|| base_manifest.mod_imports.get(&cur))
            {
                for dep in deps {
                    if own_mod.as_deref() != Some(dep.as_str()) && trans.insert(dep.clone()) {
                        q.push_back(dep.clone());
                    }
                }
            }
        }

        let lib_root = find_shared_slot_lib_root(rel.as_str(), &base_manifest.libs)
            .filter(|pfx| shared_slot_relpath(pfx, 0).is_ok());
        let all_oleans = trans.iter().all(|m| {
            !base_manifest.mod_to_file.contains_key(m)
                || resolve_module_olean(&project.path, m).is_some()
        });

        let route = route_check_guarded(
            rec.workspace_id.as_str(),
            project.name.as_str(),
            lib_root.as_deref(),
            header_sha,
            &trans,
            &ws_local_mods,
            has_lakefile_ov,
            &self.ws_dependency_build_mode,
            parsed.has_malformed_import,
            all_oleans,
        );

        let (mut slot_proj, mut slot_pin) = (project.clone(), layer_pin);
        if matches!(route, WorkerRoute::SharedHeaderSlot { .. })
            && let Some(sticky) =
                heavy_workspace_file_affinity(rec.workspace_id.as_str(), rel, &content)
        {
            if let Some((warm_layer, warm_key)) = self.slots.find_warm_layer_for_sticky(&sticky)
                && warm_layer != project.name.as_str()
            {
                let mut reused = false;
                if self.lsp_pool.has_session(&warm_key).await
                    && let Ok((wp, wpin)) = self.project_manager.get_project_pinned(&warm_layer)
                    && let Ok(wm) = self.project_manager.get_or_scan_manifest(&wp).await
                    && layers_have_identical_import_env(&wp, &wm, &project, &base_manifest, &trans)
                {
                    slot_proj = wp;
                    slot_pin = Some(wpin);
                    reused = true;
                }
                if !reused {
                    self.slots
                        .evict_stale_layer_slots(
                            &warm_layer,
                            std::slice::from_ref(&sticky),
                            false,
                            &self.lsp_pool,
                        )
                        .await;
                }
            }
            self.slots.record_ws_sticky(
                rec.workspace_id.as_str(),
                rel.as_str(),
                slot_proj.name.as_str(),
                &sticky,
            );
        }
        Ok((project, slot_proj, slot_pin, content, route))
    }

    async fn run_in_workspace<T, F, Fut>(
        &self,
        ws_id: &str,
        rel_files: &[RelPath],
        exec_timeout: Duration,
        use_check_gate: bool,
        op: F,
    ) -> Result<(Arc<WorkspaceRecord>, T), ApiError>
    where
        F: FnOnce(Arc<WorkspaceRecord>, Arc<LeanLspSession>, Instant) -> Fut,
        Fut: std::future::Future<Output = Result<T, ApiError>>,
    {
        self.ensure_ready()?;
        let rec = self.workspace_manager.get(ws_id)?;
        let _mb = self
            .mailbox
            .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
        let _permit = if use_check_gate {
            Some(
                self.check_gate
                    .acquire(Instant::now() + check_queue_budget(exec_timeout))
                    .await?,
            )
        } else {
            None
        };
        let exec_dl = Instant::now() + exec_timeout;
        let allowed_ro = self.project_manager.allowed_ro_roots();
        {
            let _fs = rec.fs_lock.lock().await;
            if rec.reclaimed.load(Ordering::Acquire) {
                return Err(ApiError::conflict(
                    "workspace_reclaimed",
                    format!("workspace was reclaimed: {ws_id}"),
                ));
            }
            for rel in rel_files {
                let resolved = resolve_readable_within_roots(&rec.path, rel, &allowed_ro)?;
                if !resolved.is_file() {
                    return Err(ApiError::not_found(
                        "file_not_found",
                        format!("file not found in workspace: {}", rel.as_str()),
                    ));
                }
            }
        }
        let rem = exec_dl
            .checked_duration_since(Instant::now())
            .unwrap_or(Duration::from_millis(50));
        let proj_name = rec.project().name.as_str().to_owned();
        let open_docs = self.lsp_pool.open_doc_relpaths(ws_id).await;
        let target_rel = rel_files
            .iter()
            .map(RelPath::as_str)
            .find(|r| !open_docs.iter().any(|o| o == r))
            .or_else(|| rel_files.first().map(RelPath::as_str));
        let lease = self
            .lsp_pool
            .acquire_for_target(ws_id, Some(&proj_name), target_rel, rem)
            .await?;
        let sess = Arc::clone(lease.session());
        let out = op(Arc::clone(&rec), sess, exec_dl).await;
        lease.release().await;
        rec.touch();
        Ok((rec, out?))
    }

    pub async fn check_workspace(
        &self,
        ws_id: &str,
        files: &[String],
        timeout_s: f64,
        include_error_goals: bool,
        max_error_goals: usize,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        if files.is_empty() {
            return Err(ApiError::bad_request(
                "invalid_request",
                "files must be non-empty",
            ));
        }
        let rel_files: Vec<RelPath> = files
            .iter()
            .map(|f| RelPath::parse_writable(f))
            .collect::<Result<_, _>>()?;
        let t0 = Instant::now();
        let exec_timeout = Duration::from_secs_f64(timeout_s.max(0.1));

        if rel_files.len() == 1 {
            let rel = &rel_files[0];
            let rec = self.workspace_manager.get(ws_id)?;
            let _mb = self
                .mailbox
                .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
            let (project, slot_proj, _pin, content, route) =
                self.decide_single_file_route(&rec, rel).await?;
            if let WorkerRoute::SharedHeaderSlot { lib_root, .. } = route {
                self.shared_header_slot_checks
                    .fetch_add(1, Ordering::Relaxed);
                let sticky = heavy_workspace_file_affinity(ws_id, rel, &content);
                let res = self
                    .slots
                    .check_shared_slot(
                        &slot_proj,
                        &lib_root,
                        rel,
                        &content,
                        sticky,
                        exec_timeout,
                        include_error_goals,
                        max_error_goals,
                        &self.check_gate,
                        &self.lsp_pool,
                    )
                    .await?;
                rec.touch();
                let mut summary = summarize_check_results(&[res], t0.elapsed().as_secs_f64());
                if let Some(m) = summary.as_object_mut() {
                    m.insert("workspace_id".into(), json!(ws_id));
                    m.insert("project".into(), json!(project.name.as_str()));
                    m.insert("base_layer".into(), json!(project.name.as_str()));
                    m.insert("toolchain".into(), json!(project.toolchain));
                    m.insert("route".into(), json!("shared_header_slot"));
                }
                return Ok(summary);
            }
        }

        self.workspace_dedicated_checks
            .fetch_add(1, Ordering::Relaxed);
        let rel_clone = rel_files.clone();
        let (rec, results): (Arc<WorkspaceRecord>, Vec<LspCheckResult>) = self
            .run_in_workspace(
                ws_id,
                &rel_files,
                exec_timeout,
                true,
                move |_, sess, dl| async move {
                    let mut out = Vec::with_capacity(rel_clone.len());
                    for rel in &rel_clone {
                        let rem = dl
                            .checked_duration_since(Instant::now())
                            .unwrap_or(Duration::from_millis(50));
                        out.push(
                            sess.check(rel, rem, include_error_goals, max_error_goals)
                                .await?,
                        );
                    }
                    Ok(out)
                },
            )
            .await?;
        let project = rec.project();
        let mut summary = summarize_check_results(&results, t0.elapsed().as_secs_f64());
        if let Some(m) = summary.as_object_mut() {
            m.insert("workspace_id".into(), json!(ws_id));
            m.insert("project".into(), json!(project.name.as_str()));
            m.insert("base_layer".into(), json!(project.name.as_str()));
            m.insert("toolchain".into(), json!(project.toolchain));
            m.insert("route".into(), json!("workspace_dedicated"));
        }
        Ok(summary)
    }

    pub async fn goal_workspace(
        &self,
        ws_id: &str,
        file_path: &str,
        line: OneBasedLine,
        col: Option<OneBasedCol>,
        timeout_s: f64,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let rel = RelPath::parse_writable(file_path)?;
        let t0 = Instant::now();
        let deadline = t0 + Duration::from_secs_f64(timeout_s.max(0.1));

        {
            let rec = self.workspace_manager.get(ws_id)?;
            let _mb = self
                .mailbox
                .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
            let (project, slot_proj, _pin, content, route) =
                self.decide_single_file_route(&rec, &rel).await?;
            if let WorkerRoute::SharedHeaderSlot { lib_root, .. } = route {
                self.shared_header_slot_checks
                    .fetch_add(1, Ordering::Relaxed);
                let sticky = heavy_workspace_file_affinity(ws_id, &rel, &content);
                let fields = self
                    .slots
                    .goal_shared_slot(
                        &slot_proj,
                        &lib_root,
                        &content,
                        sticky,
                        line,
                        col,
                        deadline,
                        &self.lsp_pool,
                    )
                    .await?;
                rec.touch();
                let mut resp = json!({
                    "ok": true,
                    "workspace_id": ws_id,
                    "project": project.name.as_str(),
                    "base_layer": project.name.as_str(),
                    "toolchain": project.toolchain,
                    "file": rel.as_str(),
                    "line": line.get(),
                    "route": "shared_header_slot",
                    "elapsed_ms": (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0,
                });
                if let (Some(dst), Some(src)) = (resp.as_object_mut(), fields.as_object()) {
                    for (k, v) in src {
                        dst.insert(k.clone(), v.clone());
                    }
                }
                return Ok(resp);
            }
        }

        self.workspace_dedicated_checks
            .fetch_add(1, Ordering::Relaxed);
        let rel_c = rel.clone();
        let (rec, fields) = self
            .run_in_workspace(
                ws_id,
                std::slice::from_ref(&rel),
                deadline
                    .checked_duration_since(Instant::now())
                    .unwrap_or(Duration::from_millis(50)),
                false,
                move |_, sess, dl| async move {
                    let rem = dl
                        .checked_duration_since(Instant::now())
                        .unwrap_or(Duration::from_millis(50));
                    if let Some(c) = col {
                        let goals = sess.goal(&rel_c, line, c, rem).await?;
                        Ok(json!({ "col": c.get(), "goals": goals, "goal_count": goals.len() }))
                    } else {
                        let (before, after) = sess.goal_for_line(&rel_c, line, rem).await?;
                        Ok(json!({ "goals_before": before, "goals_after": after }))
                    }
                },
            )
            .await?;
        let project = rec.project();
        let mut resp = json!({
            "ok": true,
            "workspace_id": ws_id,
            "project": project.name.as_str(),
            "base_layer": project.name.as_str(),
            "toolchain": project.toolchain,
            "file": rel.as_str(),
            "line": line.get(),
            "route": "workspace_dedicated",
            "elapsed_ms": (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0,
        });
        if let (Some(dst), Some(src)) = (resp.as_object_mut(), fields.as_object()) {
            for (k, v) in src {
                dst.insert(k.clone(), v.clone());
            }
        }
        Ok(resp)
    }

    pub async fn build_workspace(
        &self,
        ws_id: &str,
        targets: Vec<String>,
        old: bool,
        timeout_s: Option<f64>,
        invalidate_dependents_of: Option<Vec<String>>,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let rec = self.workspace_manager.get(ws_id)?;
        let _mb = self
            .mailbox
            .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
        self.build_manager
            .run_blocking(
                rec,
                BuildRequest {
                    targets,
                    old,
                    timeout_s: timeout_s.unwrap_or(self.config.default_build_timeout_s),
                    invalidate_dependents_of,
                    lean_threads: None,
                },
            )
            .await
    }

    pub async fn axioms_workspace(
        &self,
        ws_id: &str,
        module: &str,
        declarations: &[String],
        timeout_s: f64,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let _mb = self
            .mailbox
            .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
        self.workspace_manager
            .inspect_axioms(
                ws_id,
                module,
                declarations,
                Duration::from_secs_f64(timeout_s.max(0.1)),
                &self.sandbox,
                &self.project_manager,
            )
            .await
    }

    pub async fn promote_workspace(
        &self,
        ws_id: &str,
        name: Option<&str>,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let rec = self.workspace_manager.get(ws_id)?;
        let _mb = self
            .mailbox
            .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
        rec.touch();
        let _fs = rec.fs_lock.lock().await;
        if rec.reclaimed.load(Ordering::Acquire) {
            return Err(ApiError::conflict(
                "workspace_reclaimed",
                format!("workspace was reclaimed: {ws_id}"),
            ));
        }
        let mut active: HashSet<String> = self
            .workspace_manager
            .list_active()
            .into_iter()
            .map(|r| r.project().name.as_str().to_owned())
            .collect();
        active.extend(self.slots.active_warm_layer_names());
        let (parent, ws_manifest) = {
            let m = rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            (m.project.clone(), m.manifest.clone())
        };
        let (pm, ws_owned, ws_path, name_owned) = (
            Arc::clone(&self.project_manager),
            ws_id.to_owned(),
            rec.path.clone(),
            name.map(ToOwned::to_owned),
        );
        let (spec, evicted) = tokio::task::spawn_blocking(move || {
            pm.promote_workspace_dir(
                &ws_owned,
                &ws_path,
                &parent,
                name_owned.as_deref(),
                &active,
                Some(&ws_manifest),
            )
        })
        .await
        .map_err(|e| ApiError::server_error(500, "promote_failed", false, format!("{e}")))??;
        rec.touch();
        drop(_fs);

        for old in evicted {
            self.slots
                .on_layer_removed(old.name.as_str(), &self.lsp_pool)
                .await;
            let p = old.path;
            let _ = tokio::task::spawn_blocking(move || fs::remove_dir_all(&p)).await;
        }
        Ok(json!({ "ok": true, "layer": spec.to_wire_json() }))
    }

    pub async fn delete_workspace(&self, ws_id: &str) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let _ = self.workspace_manager.get(ws_id)?;
        self.lsp_pool.evict(ws_id, false, true).await;
        self.slots
            .evict_workspace_sticky_slots(ws_id, &self.lsp_pool)
            .await;
        self.workspace_manager.delete(ws_id).await?;
        Ok(json!({ "ok": true, "deleted": ws_id }))
    }

    pub async fn delete_layer(&self, name: &str) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let mut refs: Vec<String> = self
            .workspace_manager
            .list_active()
            .into_iter()
            .filter(|r| r.project().name.as_str() == name)
            .map(|r| r.workspace_id.as_str().to_owned())
            .collect();
        refs.sort();
        let removed = self.project_manager.delete_layer(name, &refs)?;
        self.slots.on_layer_removed(name, &self.lsp_pool).await;
        let p = removed.path;
        let _ = tokio::task::spawn_blocking(move || fs::remove_dir_all(&p)).await;
        Ok(json!({ "ok": true, "deleted": name }))
    }

    // ── Health, watchdog, shutdown ──────────────────────────────────────────

    pub async fn health(&self) -> Value {
        let (total_bytes, avail_bytes) = (self.memory_reader)();
        let (pss_bytes, peak_vmas, open_fds, vm_max_map) = tokio::task::spawn_blocking(|| {
            let pid = std::process::id();
            let tree = ProcTreeSnapshot::capture();
            (
                tree.process_tree_pss_bytes(pid),
                tree.process_tree_max_vmas(pid),
                read_open_fd_count(),
                read_vm_max_map_count(),
            )
        })
        .await
        .unwrap_or((0, 0, 0, None));
        let (warm, busy, loaded_workers, idle_watchdogs) = self.lsp_pool.session_breakdown().await;
        let (in_flight, queued) = self.check_gate.stats();
        let (active_builds, queued_builds) = self.build_manager.stats();
        let (cache_entries, cache_hits, cache_misses) = self.slots.cache_stats();
        let ws_count = self.workspace_manager.count();
        let gib = 1024.0 * 1024.0 * 1024.0;
        let r3 = |b: u64| ((b as f64 / gib) * 1000.0).round() / 1000.0;
        let layers = self.project_manager.list_projects();
        let st = self.state_str();
        let dyn_mode = self.lsp_pool.is_dynamic_mode();
        let reported_max = if dyn_mode {
            Value::Null
        } else {
            json!(self.max_lsp_sessions)
        };
        let safety_floor = self
            .scheduler
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .safety_floor_bytes();
        let mut warnings = Vec::new();
        if let Some(lim) = vm_max_map
            && lim < 262_144
        {
            warnings.push(format!(
                "vm.max_map_count is {lim} (< 262144); raise via: sudo sysctl -w vm.max_map_count=262144"
            ));
        }

        json!({
            "ok": st == "ready",
            "state": st,
            "host": read_hostname(),
            "cpus": self.cpu_count,
            "uptime_s": (self.started_at.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
            "projects": layers,
            "layers": layers,
            "workspaces": ws_count,
            "warm_lsp_sessions": warm,
            "busy_lsp_sessions": busy,
            "loaded_file_workers": loaded_workers,
            "idle_watchdogs": idle_watchdogs,
            "max_lsp_sessions": reported_max,
            "max_concurrent_checks": self.max_concurrent_checks,
            "ephemeral_slots_per_layer": self.ephemeral_slots_per_layer,
            "in_flight_checks": in_flight,
            "checks_queued": queued,
            "active_builds": active_builds,
            "queued_builds": queued_builds,
            "ephemeral_cache_entries": cache_entries,
            "ephemeral_cache_hits": cache_hits,
            "ephemeral_cache_misses": cache_misses,
            "host_ram_total_gb": r3(total_bytes),
            "host_ram_available_gb": r3(avail_bytes),
            "process_pss_gb": r3(pss_bytes),
            "pss_gb": r3(pss_bytes),
            "peak_child_vmas": peak_vmas,
            "open_fds": open_fds,
            "sandbox_mode": self.sandbox.mode_str(),
            "lsp_threads_per_session": self.lsp_threads_per_session,
            "build_slots": self.build_slots,
            "pool_sizing_mode": if dyn_mode { "dynamic" } else { "fixed" },
            "build_lean_threads": plan_build_threads(self.cpu_count, active_builds, busy),
            "safety_floor_gb": r3(safety_floor),
            "shared_header_slot_checks": self.shared_header_slot_checks.load(Ordering::Relaxed),
            "workspace_dedicated_checks": self.workspace_dedicated_checks.load(Ordering::Relaxed),
            "vm_max_map_count": vm_max_map,
            "warnings": warnings,
        })
    }

    fn memory_used_pct(&self) -> f64 {
        let (total, avail) = (self.memory_reader)();
        if total == 0 {
            0.0
        } else {
            (((total.saturating_sub(avail)) as f64 / total as f64) * 100.0).clamp(0.0, 100.0)
        }
    }

    pub async fn run_watchdog_tick(&self) {
        let pss_map = self.lsp_pool.refresh_and_read_pss_map().await;
        if self.max_session_mem_mb > 0 {
            let cap = self.max_session_mem_mb.saturating_mul(1024 * 1024);
            for (key, pss) in &pss_map {
                if *pss > cap && !self.lsp_pool.evict(key, true, false).await {
                    self.lsp_pool.evict(key, false, true).await;
                }
            }
        }
        let used = self.memory_used_pct();
        if used >= self.config.memory_critical_limit_pct as f64 {
            let mut ranked: Vec<(String, u64)> = pss_map.into_iter().collect();
            ranked.sort_by_key(|a| std::cmp::Reverse(a.1));
            for (key, _) in ranked {
                self.lsp_pool.evict(&key, false, true).await;
                if self.memory_used_pct() < self.config.memory_critical_limit_pct as f64 {
                    break;
                }
            }
        } else if used >= self.config.memory_soft_limit_pct as f64 {
            while self.lsp_pool.evict_largest_idle().await.is_some() {
                if self.memory_used_pct() < self.config.memory_soft_limit_pct as f64 {
                    break;
                }
            }
        }
        if self.config.file_idle_ttl_s > 0.0 {
            self.lsp_pool
                .close_idle_files_older_than((self.config.file_idle_ttl_s * 1000.0) as u64)
                .await;
        }
        if self.config.lsp_idle_ttl_s > 0.0 {
            self.lsp_pool
                .evict_idle_older_than((self.config.lsp_idle_ttl_s * 1000.0) as u64)
                .await;
        }
        if self.config.workspace_ttl_s > 0.0 {
            let ttl_ms = (self.config.workspace_ttl_s * 1000.0) as u64;
            for ws_id in self.workspace_manager.collect_expired(ttl_ms) {
                if self.mailbox.pending(&ws_id) == 0
                    && !self.build_manager.has_active_for_workspace(&ws_id)
                {
                    self.lsp_pool.evict(&ws_id, true, false).await;
                    if !self.lsp_pool.has_session(&ws_id).await {
                        self.workspace_manager
                            .reap_if_expired(&ws_id, ttl_ms, || {
                                self.mailbox.pending(&ws_id) == 0
                                    && !self.build_manager.has_active_for_workspace(&ws_id)
                            })
                            .await;
                    }
                }
            }
        }
    }

    pub async fn shutdown(&self) {
        if self.state.swap(STATE_STOPPED, Ordering::AcqRel) == STATE_STOPPED {
            return;
        }
        let _ = self.watchdog_stop.send(true);
        let wd = self
            .watchdog_handle
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take();
        if let Some(h) = wd {
            let _ = tokio::time::timeout(Duration::from_secs(3), h).await;
        }
        self.lsp_pool.evict_all().await;
    }
}
