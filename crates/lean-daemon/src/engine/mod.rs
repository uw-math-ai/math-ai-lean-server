//! Core `LeanEngine` orchestrating projects, workspaces, ephemeral slots, LSP pool,
//! build manager, blob store, host lock, watchdog, metrics heartbeat, and graceful shutdown.

mod ephemeral_ops;
mod maintenance;
mod workspace_ops;

use crate::blobs::BlobStore;
use crate::builds::{BuildManager, MemoryReader};
use crate::config::ServerConfig;
use crate::ephemeral::EphemeralManager;
use crate::host::{
    MetricsHeartbeatWriter, ServerLock, read_effective_cpu_count, read_effective_memory_bytes,
    read_process_tree_pss_bytes, sweep_stale_staging_dirs, utc_now_iso8601,
};
use crate::lsp_proc::{LeanLspSession, LspSessionConfig};
use crate::pool::{CheckGate, LspPool, PssReader, SessionSpawner, WorkspaceMailbox};
use crate::projects::{ProjectManager, build_mount_plan_with_promoted_root};
use crate::sandbox::Sandbox;
use crate::workspaces::{AxiomsRunnerOverride, WorkspaceManager};
use lean_kernel::mount::DirRole;
use lean_kernel::scheduler::ResourceScheduler;
use lean_kernel::sizing::{HostResources, auto_size_concurrency};
use lean_kernel::types::{ApiError, SessionGen};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fs;
use std::sync::atomic::{AtomicU8, AtomicU64, Ordering};
use std::sync::{Arc, Mutex as StdMutex};
use std::time::{Duration, Instant};
use tokio::sync::watch;

pub(super) const STATE_READY: u8 = 0;
pub(super) const STATE_DRAINING: u8 = 1;
pub(super) const STATE_STOPPED: u8 = 2;

/// Optional deterministic overrides for unit and integration testing.
#[derive(Default)]
pub struct EngineHooks {
    pub memory_reader: Option<MemoryReader>,
    pub pss_reader: Option<PssReader>,
    pub axioms_runner: Option<AxiomsRunnerOverride>,
}

/// Top-level Lean 4 multi-agent compilation and incremental LSP engine.
pub struct LeanEngine {
    pub config: ServerConfig,
    pub sandbox: Sandbox,
    pub blob_store: BlobStore,
    pub project_manager: Arc<ProjectManager>,
    pub workspace_manager: Arc<WorkspaceManager>,
    pub ephemeral_manager: Arc<EphemeralManager>,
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
    pub build_memory_headroom_mb: u64,
    pub(super) cpu_count: usize,
    pub(super) ws_dependency_build_mode: String,
    pub(super) started_at: Instant,
    pub(super) state: AtomicU8,
    pub(super) memory_reader: MemoryReader,
    pub(super) pss_reader: PssReader,
    pub(super) custom_pss_reader: Option<PssReader>,
    pub(super) axioms_runner: Option<AxiomsRunnerOverride>,
    _server_lock: ServerLock,
    pub(super) watchdog_stop: watch::Sender<bool>,
    pub(super) watchdog_handle: StdMutex<Option<tokio::task::JoinHandle<()>>>,
    pub(super) metrics_writer: StdMutex<Option<MetricsHeartbeatWriter>>,
    pub(super) last_blob_prune_ms: AtomicU64,
    pub(super) shared_header_slot_checks: AtomicU64,
    pub(super) workspace_dedicated_checks: AtomicU64,
}

impl LeanEngine {
    pub fn new(config: ServerConfig, hooks: EngineHooks) -> Result<Arc<Self>, ApiError> {
        config.validate()?;

        // P0-4: Acquire flock lock FIRST before sweeping stale staging dirs or mutating work_root!
        let server_lock = ServerLock::acquire(&config.work_root)?;
        let _swept = sweep_stale_staging_dirs(&config.work_root);

        let sandbox = Sandbox::detect(
            config.sandbox_mode,
            config.inbox_bin.as_deref(),
            config.extra_ro_binds.clone(),
        )?;

        let cgroup_root = config.cgroup_root.clone();
        let memory_reader: MemoryReader = hooks.memory_reader.unwrap_or_else(|| {
            Arc::new(move || read_effective_memory_bytes(cgroup_root.as_deref()))
        });
        let custom_pss_reader = hooks.pss_reader.clone();
        let pss_reader: PssReader = hooks
            .pss_reader
            .unwrap_or_else(|| Arc::new(read_process_tree_pss_bytes));

        let (total_ram, avail_ram) = memory_reader();
        let effective_boot_ram = if avail_ram > 0 {
            avail_ram.min(total_ram)
        } else {
            total_ram
        };
        let cpu_count = config
            .effective_cpus_override
            .unwrap_or_else(read_effective_cpu_count)
            .max(1);
        let budgets = auto_size_concurrency(HostResources {
            effective_ram_bytes: if effective_boot_ram > 0 {
                effective_boot_ram
            } else {
                total_ram
            },
            effective_cpus: cpu_count,
        });
        let scheduler = Arc::new(StdMutex::new(
            ResourceScheduler::new(effective_boot_ram)
                .with_watchdog_idle_ttl_ms((config.lsp_idle_ttl_s.max(1.0) * 1000.0) as u64),
        ));
        let dynamic_pool_mode = config.max_lsp_sessions.is_none();

        let max_lsp_sessions = config.max_lsp_sessions.unwrap_or(budgets.max_lsp_sessions);
        let lsp_threads_per_session = config
            .lsp_threads_per_session
            .unwrap_or(budgets.lsp_threads_per_session);
        let max_concurrent_checks = config.max_concurrent_checks.unwrap_or_else(|| {
            if dynamic_pool_mode {
                (cpu_count / lsp_threads_per_session.max(1)).clamp(2, 24)
            } else {
                budgets.max_concurrent_checks
            }
        });
        let ephemeral_slots_per_layer = config.ephemeral_slots_per_layer.unwrap_or_else(|| {
            if dynamic_pool_mode {
                // Decouple RAM-bounded warm snapshot residency from CPU-bounded `CheckGate`
                // concurrency (`max_concurrent_checks`). Idle slots consume 0% CPU while keeping
                // heavy files' incremental elaboration prefixes warm; `ResourceScheduler` enforces
                // live `MemAvailable` + GDSF eviction above `safety_floor_bytes` to prevent OOM.
                let boot_ram_bytes = if effective_boot_ram > 0 {
                    effective_boot_ram
                } else {
                    total_ram
                };
                let ram_gb = (boot_ram_bytes as f64) / (1024.0 * 1024.0 * 1024.0);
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
        let build_memory_headroom_mb = config
            .build_memory_headroom_mb
            .unwrap_or(budgets.build_memory_headroom_mb);

        let blob_store = BlobStore::new(&config.work_root)?;
        let project_manager = Arc::new(ProjectManager::new(
            config.projects.clone(),
            &config.work_root,
            config.max_promoted_layers,
        )?);
        let workspace_manager = Arc::new(WorkspaceManager::new(&config.work_root)?);
        let ephemeral_manager = Arc::new(EphemeralManager::new(
            &config.work_root,
            ephemeral_slots_per_layer,
            config.ephemeral_cache_size,
        )?);
        ephemeral_manager.set_extra_ro_roots(project_manager.allowed_ro_roots());
        let mailbox = Arc::new(WorkspaceMailbox::new());

        let shims_dir = config.work_root.join("shims");
        fs::create_dir_all(&shims_dir).map_err(|e| {
            ApiError::server_error(
                500,
                "shims_init_failed",
                false,
                format!("failed creating {}: {e}", shims_dir.display()),
            )
        })?;
        let shims_dir = fs::canonicalize(&shims_dir).unwrap_or(shims_dir);

        let ws_dependency_build_mode =
            config.lsp_dependency_build_mode.clone().unwrap_or_else(|| {
                if sandbox.is_isolated() {
                    "never".to_owned()
                } else {
                    "once".to_owned()
                }
            });

        let spawner: SessionSpawner = {
            let eph = Arc::clone(&ephemeral_manager);
            let ws_mgr = Arc::clone(&workspace_manager);
            let promoted_root = project_manager.promoted_root().to_path_buf();
            let base_project_roots = project_manager.base_project_roots();
            let sb = sandbox.clone();
            let cfg_max_open = config.max_open_files;
            let cfg_init_to = Duration::from_secs_f64(config.lsp_init_timeout_s.max(1.0));
            let cfg_max_mem = config.lsp_max_memory_mb;
            let cfg_max_hb = config.lsp_max_heartbeats;
            let cfg_ws_dep_mode = ws_dependency_build_mode.clone();
            let cfg_shims_dir = shims_dir.clone();
            let cfg_argv = config.lsp_server_argv.clone();
            Arc::new(move |key: &str, session_gen: SessionGen| {
                let mut lsp_ro_binds = sb.extra_ro_binds().to_vec();
                if !lsp_ro_binds.contains(&cfg_shims_dir) {
                    lsp_ro_binds.push(cfg_shims_dir.clone());
                }
                for base_root in &base_project_roots {
                    if !lsp_ro_binds.contains(base_root) {
                        lsp_ro_binds.push(base_root.clone());
                    }
                }
                if let Some(slot_info) = eph.lookup_slot(key) {
                    let plan = build_mount_plan_with_promoted_root(
                        &slot_info.project,
                        &slot_info.path,
                        DirRole::ReadOnlyEphemeralSlot,
                        None,
                        &lsp_ro_binds,
                        Some(&promoted_root),
                    )?;
                    let on_close = eph.register_lsp_generation(key, session_gen);
                    Ok(Arc::new(LeanLspSession::new(LspSessionConfig {
                        session_gen,
                        project_name: slot_info.project.name.as_str().to_owned(),
                        workspace_dir: slot_info.path,
                        toolchain_dir: slot_info.project.toolchain_dir,
                        mount_plan: plan,
                        sandbox: sb.clone(),
                        lean_threads: lsp_threads_per_session,
                        max_open_files: cfg_max_open,
                        init_timeout: cfg_init_to,
                        max_memory_mb: cfg_max_mem,
                        max_heartbeats: cfg_max_hb,
                        dependency_build_mode: "never".to_owned(),
                        shims_dir: Some(cfg_shims_dir.clone()),
                        server_argv: cfg_argv.clone(),
                        on_close,
                    })))
                } else {
                    let rec = ws_mgr.get(key)?;
                    let project = rec.project();
                    let plan = build_mount_plan_with_promoted_root(
                        &project,
                        &rec.path,
                        DirRole::WritableWorkspace,
                        None,
                        &lsp_ro_binds,
                        Some(&promoted_root),
                    )?;
                    Ok(Arc::new(LeanLspSession::new(LspSessionConfig {
                        session_gen,
                        project_name: project.name.as_str().to_owned(),
                        workspace_dir: rec.path.clone(),
                        toolchain_dir: project.toolchain_dir,
                        mount_plan: plan,
                        sandbox: sb.clone(),
                        lean_threads: lsp_threads_per_session,
                        max_open_files: cfg_max_open,
                        init_timeout: cfg_init_to,
                        max_memory_mb: cfg_max_mem,
                        max_heartbeats: cfg_max_hb,
                        dependency_build_mode: cfg_ws_dep_mode.clone(),
                        shims_dir: Some(cfg_shims_dir.clone()),
                        server_argv: cfg_argv.clone(),
                        on_close: None,
                    })))
                }
            })
        };

        let lsp_pool = Arc::new(LspPool::new_with_scheduler(
            max_lsp_sessions,
            spawner,
            custom_pss_reader.clone(),
            Arc::clone(&memory_reader),
            Arc::clone(&scheduler),
            dynamic_pool_mode,
        ));

        let build_manager = Arc::new(BuildManager::new(
            &config.work_root,
            build_slots,
            config.build_slots,
            cpu_count,
            config.max_retained_builds,
            build_memory_headroom_mb,
            sandbox.clone(),
            Arc::clone(&lsp_pool),
            Arc::clone(&project_manager),
            Arc::clone(&scheduler),
            Arc::clone(&memory_reader),
        )?);
        let (active_builds_counter, build_notify) = build_manager.active_builds_handle();
        let check_gate = Arc::new(CheckGate::with_build_load(
            max_concurrent_checks,
            active_builds_counter,
            build_notify,
        ));

        let (watchdog_stop, mut watchdog_rx) = watch::channel(false);

        let engine = Arc::new(Self {
            config: config.clone(),
            sandbox,
            blob_store,
            project_manager,
            workspace_manager,
            ephemeral_manager,
            check_gate,
            mailbox,
            lsp_pool,
            build_manager,
            scheduler,
            max_lsp_sessions,
            lsp_threads_per_session,
            max_concurrent_checks,
            ephemeral_slots_per_layer,
            max_session_mem_mb,
            build_slots,
            build_memory_headroom_mb,
            cpu_count,
            ws_dependency_build_mode,
            started_at: Instant::now(),
            state: AtomicU8::new(STATE_READY),
            memory_reader,
            pss_reader,
            custom_pss_reader,
            axioms_runner: hooks.axioms_runner,
            _server_lock: server_lock,
            watchdog_stop,
            watchdog_handle: StdMutex::new(None),
            metrics_writer: StdMutex::new(None),
            last_blob_prune_ms: AtomicU64::new(0),
            shared_header_slot_checks: AtomicU64::new(0),
            workspace_dedicated_checks: AtomicU64::new(0),
        });

        // Start background watchdog if configured and running inside a Tokio runtime.
        if config.watchdog_interval_s > 0.0 && tokio::runtime::Handle::try_current().is_ok() {
            let eng_weak = Arc::downgrade(&engine);
            let interval = Duration::from_secs_f64(config.watchdog_interval_s.max(0.05));
            let handle = tokio::spawn(async move {
                let mut ticker = tokio::time::interval(interval);
                ticker.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Skip);
                ticker.tick().await;
                loop {
                    tokio::select! {
                        _ = ticker.tick() => {
                            let Some(eng) = eng_weak.upgrade() else { break };
                            eng.run_watchdog_tick().await;
                        }
                        _ = watchdog_rx.changed() => {
                            if *watchdog_rx.borrow() {
                                break;
                            }
                        }
                    }
                }
            });
            *engine
                .watchdog_handle
                .lock()
                .unwrap_or_else(|e| e.into_inner()) = Some(handle);
        }

        // Start optional rotating JSONL metrics heartbeat writer.
        if let Some(ref metrics_path) = config.metrics_jsonl
            && tokio::runtime::Handle::try_current().is_ok()
        {
            let eng_weak = Arc::downgrade(&engine);
            let writer = MetricsHeartbeatWriter::start(
                metrics_path.clone(),
                Duration::from_secs(10),
                16 * 1024 * 1024,
                Arc::new(move || {
                    let Some(eng) = eng_weak.upgrade() else {
                        return json!({ "ts": utc_now_iso8601(), "state": "stopped" });
                    };
                    let (total, avail) = (eng.memory_reader)();
                    let pss = (eng.pss_reader)(std::process::id());
                    let (in_flight, queued) = eng.check_gate.stats();
                    json!({
                        "ts": utc_now_iso8601(),
                        "state": eng.state_str(),
                        "workspaces": eng.workspace_manager.count(),
                        "in_flight_checks": in_flight,
                        "queued_checks": queued,
                        "ram_total_bytes": total,
                        "ram_available_bytes": avail,
                        "pss_bytes": pss,
                    })
                }),
            );
            *engine
                .metrics_writer
                .lock()
                .unwrap_or_else(|e| e.into_inner()) = Some(writer);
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

    pub(super) fn ensure_ready(&self) -> Result<(), ApiError> {
        if self.state.load(Ordering::Acquire) != STATE_READY {
            return Err(ApiError::server_error(
                503,
                "server_shutting_down",
                true,
                "server is draining or shutting down",
            ));
        }
        Ok(())
    }

    pub fn list_projects(&self) -> Value {
        let items = self.project_manager.list_projects();
        json!({
            "ok": true,
            "layers": items,
            "projects": items,
        })
    }

    pub fn list_workspaces(&self) -> Value {
        let items: Vec<Value> = self
            .workspace_manager
            .list_active()
            .into_iter()
            .map(|r| r.to_wire_json())
            .collect();
        json!({
            "ok": true,
            "workspaces": items,
        })
    }

    pub fn store_blobs(&self, blobs: &BTreeMap<String, String>) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let (stored, bytes) = self.blob_store.store_base64_blobs(blobs)?;
        Ok(json!({ "ok": true, "stored": stored, "bytes": bytes }))
    }
}
