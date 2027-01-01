//! Dynamic RAM-bounded `ResourceScheduler`, concurrency auto-sizing, `CheckGate`,
//! `WorkspaceMailbox`, and warm `LspPool`.

use crate::lean::{ApiError, RelPath, SessionGen};
use crate::lsp::LeanLspSession;
use crate::sandbox::{MemoryReader, ProcTreeSnapshot, monotonic_ms};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex as StdMutex};
use std::time::{Duration, Instant};
use tokio::sync::{Mutex, Notify};

pub const MIB: u64 = 1024 * 1024;
pub const GIB: u64 = 1024 * 1024 * 1024;
// Why: conservative initial PSS prior for a Mathlib-importing Lean FileWorker before
// we have real `/proc` PSS samples for a `(project, lib_root)` pair.
pub const DEFAULT_WORKER_PSS_PRIOR_BYTES: u64 = 2 * GIB;
pub const MIN_WORKER_PSS_BYTES: u64 = 256 * MIB;
pub const MAX_WORKER_PSS_BYTES: u64 = 8 * GIB;
// Why: ignore tiny PSS readings from workers that haven't imported anything yet so
// cold startup samples don't drag the EWMA estimate down and cause over-admission.
pub const MIN_OBSERVED_PSS_BYTES: u64 = 64 * MIB;
// Why: keep at least 1.25 GiB (or 8% of boot-usable RAM) free as OS/page-cache
// headroom so transient Lean allocation spikes don't trip the Linux OOM killer.
pub const BASE_SAFETY_FLOOR_BYTES: u64 = 1280 * MIB;
// Why: once a Watchdog has zero open FileWorkers, keep the lightweight process warm
// for 3 minutes before killing it so brief gaps between checks avoid Watchdog startup.
pub const DEFAULT_WATCHDOG_IDLE_TTL_MS: u64 = 180_000;

pub type SessionSpawner =
    Arc<dyn Fn(&str, SessionGen) -> Result<Arc<LeanLspSession>, ApiError> + Send + Sync>;

// ── Auto-sizing & ResourceScheduler ─────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConcurrencyBudgets {
    pub max_lsp_sessions: usize,
    pub lsp_threads_per_session: usize,
    pub max_concurrent_checks: usize,
    pub ephemeral_slots_per_layer: usize,
    pub max_session_mem_mb: u64,
    pub build_slots: usize,
    pub build_memory_headroom_mb: u64,
}

pub fn auto_size_concurrency(
    effective_ram_bytes: u64,
    effective_cpus: usize,
) -> ConcurrencyBudgets {
    let ram_gb = (effective_ram_bytes as f64) / (GIB as f64);
    let cpus = effective_cpus.max(1);
    let lsp_threads_per_session = (cpus / 4).clamp(2, 8).min(cpus);
    let max_lsp_sessions = if ram_gb < 10.0 {
        1
    } else {
        (((ram_gb - 3.5).max(1.0) / 3.0).floor() as usize).clamp(1, 24)
    };
    let max_concurrent_checks = (cpus / lsp_threads_per_session)
        .max(1)
        .min(max_lsp_sessions);
    ConcurrencyBudgets {
        max_lsp_sessions,
        lsp_threads_per_session,
        max_concurrent_checks,
        ephemeral_slots_per_layer: max_lsp_sessions,
        max_session_mem_mb: ((ram_gb * 1024.0 * 0.45) as u64).clamp(3072, 12288),
        build_slots: (cpus / 4).clamp(1, 2),
        build_memory_headroom_mb: 3584,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HostMemSnapshot {
    pub total_bytes: u64,
    pub avail_bytes: u64,
    pub now_ms: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkerMetrics {
    pub session_key: String,
    pub session_gen: SessionGen,
    pub doc_uri: String,
    pub project: String,
    pub lib_root: String,
    pub pss_bytes: u64,
    pub cold_import_ms: u64,
    pub hit_count: u64,
    pub last_used_ms: u64,
    pub busy: bool,
    pub is_primary_file: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WatchdogMetrics {
    pub session_key: String,
    pub session_gen: SessionGen,
    pub last_used_ms: u64,
    pub open_doc_count: usize,
    pub busy: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DocVictim {
    pub session_key: String,
    pub session_gen: SessionGen,
    pub doc_uri: String,
    pub estimated_reclaim_bytes: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScheduleDecision {
    AdmitWarm,
    AdmitSpawn {
        close_docs: Vec<DocVictim>,
        evict_watchdogs: Vec<(String, SessionGen)>,
    },
    WaitForRelease,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BuildAdmission {
    Admit {
        lean_threads: usize,
        close_docs: Vec<DocVictim>,
        evict_watchdogs: Vec<(String, SessionGen)>,
    },
    Wait,
}

pub fn safety_floor_bytes(boot_usable_bytes: u64) -> u64 {
    let eight_percent = ((boot_usable_bytes as u128).saturating_mul(8) / 100) as u64;
    let floor = BASE_SAFETY_FLOOR_BYTES.max(eight_percent);
    if boot_usable_bytes < 2 * BASE_SAFETY_FLOOR_BYTES {
        floor.min(boot_usable_bytes / 2)
    } else {
        floor
    }
}

// Note [GDSF document eviction]
//
// `lake serve` runs one lightweight Watchdog plus one heavyweight FileWorker OS
// process per open URI (`didOpen` spawns it; `didClose` kills it). A Mathlib worker
// consumes ~1.5-3 GiB PSS and 15-60s to cold-import, while a small file takes far
// less. Plain LRU evicts a 45s Mathlib worker right after a burst of trivial helper
// checks; killing the entire `lake serve` process discards all warm Watchdog state.
//
// When RAM is tight, `ResourceScheduler` closes idle documents via `didClose` (leaving
// the cheap Watchdog alive until `watchdog_idle_ttl_ms`) in ascending order of a
// Greedy-Dual-Size-Frequency score:
//
//   score ~ (cold_import_ms * (1 + log2(hits))) / (pss_mb * (1 + idle_seconds))
//
// Primary edited files are always ranked after ephemeral scratch files, so active
// agent files stay resident while cheap-to-reload, RAM-heavy, stale docs go first.
pub fn gdsf_score_scaled(worker: &WorkerMetrics, now_ms: u64) -> u128 {
    let cold_ms = worker.cold_import_ms.max(100) as u128;
    let frequency = 100u128 + 100u128 * (worker.hit_count.max(1).ilog2() as u128);
    let pss_mb = (worker.pss_bytes / MIB).max(64) as u128;
    let idle = 100u128 + (now_ms.saturating_sub(worker.last_used_ms) / 1000) as u128;
    cold_ms.saturating_mul(frequency).saturating_mul(1_000_000) / pss_mb.saturating_mul(idle).max(1)
}

pub fn plan_build_threads(effective_cpus: usize, active_builds: usize, busy_lsp: usize) -> usize {
    let cpus = effective_cpus.max(1);
    if cpus == 1 {
        return 1;
    }
    let avail_cpus = cpus.saturating_sub(busy_lsp).clamp(2, cpus);
    (avail_cpus / active_builds.saturating_add(1))
        .max(2)
        .min(cpus)
}

#[derive(Debug, Clone)]
pub struct ResourceScheduler {
    boot_usable_bytes: u64,
    watchdog_idle_ttl_ms: u64,
    est_worker_pss: BTreeMap<String, BTreeMap<String, u64>>,
}

impl ResourceScheduler {
    pub fn new(boot_usable_bytes: u64) -> Self {
        Self {
            boot_usable_bytes,
            watchdog_idle_ttl_ms: DEFAULT_WATCHDOG_IDLE_TTL_MS,
            est_worker_pss: BTreeMap::new(),
        }
    }

    pub fn with_watchdog_idle_ttl_ms(mut self, ttl_ms: u64) -> Self {
        self.watchdog_idle_ttl_ms = ttl_ms;
        self
    }

    pub fn safety_floor_bytes(&self) -> u64 {
        safety_floor_bytes(self.boot_usable_bytes)
    }

    pub fn est_worker_pss(&self, project: &str, lib_root: &str) -> u64 {
        self.est_worker_pss
            .get(project)
            .and_then(|libs| libs.get(lib_root))
            .copied()
            .unwrap_or(DEFAULT_WORKER_PSS_PRIOR_BYTES)
    }

    pub fn est_build_pss_for_project(&self, project: &str) -> u64 {
        self.est_worker_pss
            .get(project)
            .and_then(|libs| libs.values().copied().max())
            .or_else(|| {
                self.est_worker_pss
                    .values()
                    .flat_map(|libs| libs.values().copied())
                    .max()
            })
            .unwrap_or(DEFAULT_WORKER_PSS_PRIOR_BYTES)
    }

    pub fn observe_worker_pss(&mut self, project: &str, lib_root: &str, pss_bytes: u64) {
        if pss_bytes < MIN_OBSERVED_PSS_BYTES {
            return;
        }
        // Why: 75/25 EWMA smooths single-check allocation spikes while adapting to
        // a project's real Mathlib/library footprint within a few checks.
        let current = self.est_worker_pss(project, lib_root);
        let updated = (((current as u128) * 3 + (pss_bytes as u128)) / 4) as u64;
        self.est_worker_pss
            .entry(project.to_owned())
            .or_default()
            .insert(
                lib_root.to_owned(),
                updated.clamp(MIN_WORKER_PSS_BYTES, MAX_WORKER_PSS_BYTES),
            );
    }

    fn worker_reclaim_bytes(&self, worker: &WorkerMetrics) -> u64 {
        if worker.pss_bytes > 0 {
            worker.pss_bytes
        } else {
            self.est_worker_pss(&worker.project, &worker.lib_root)
        }
    }

    /// Rank idle documents from lowest to highest retention value.
    /// See Note [GDSF document eviction].
    fn rank_idle_workers<'a>(
        &self,
        workers: &'a [WorkerMetrics],
        now_ms: u64,
    ) -> Vec<&'a WorkerMetrics> {
        let mut idle: Vec<&WorkerMetrics> = workers.iter().filter(|worker| !worker.busy).collect();
        idle.sort_by(|a, b| {
            u8::from(a.is_primary_file)
                .cmp(&u8::from(b.is_primary_file))
                .then_with(|| gdsf_score_scaled(a, now_ms).cmp(&gdsf_score_scaled(b, now_ms)))
                .then_with(|| a.last_used_ms.cmp(&b.last_used_ms))
                .then_with(|| a.session_key.cmp(&b.session_key))
                .then_with(|| a.doc_uri.cmp(&b.doc_uri))
        });
        idle
    }

    /// Pick idle documents to `didClose` until `base_avail_bytes + reclaimed >= target_bytes`.
    fn select_doc_victims(
        &self,
        workers: &[WorkerMetrics],
        now_ms: u64,
        base_avail_bytes: u64,
        target_bytes: u64,
    ) -> (Vec<DocVictim>, u64) {
        let mut close_docs = Vec::new();
        let mut reclaimed_bytes = 0u64;
        if base_avail_bytes >= target_bytes {
            return (close_docs, reclaimed_bytes);
        }
        for worker in self.rank_idle_workers(workers, now_ms) {
            if base_avail_bytes.saturating_add(reclaimed_bytes) >= target_bytes {
                break;
            }
            let reclaim_bytes = self.worker_reclaim_bytes(worker);
            reclaimed_bytes = reclaimed_bytes.saturating_add(reclaim_bytes);
            close_docs.push(DocVictim {
                session_key: worker.session_key.clone(),
                session_gen: worker.session_gen,
                doc_uri: worker.doc_uri.clone(),
                estimated_reclaim_bytes: reclaim_bytes,
            });
        }
        (close_docs, reclaimed_bytes)
    }

    fn collect_stale_watchdogs(
        &self,
        watchdogs: &[WatchdogMetrics],
        close_docs: &[DocVictim],
        now_ms: u64,
    ) -> Vec<(String, SessionGen)> {
        let mut closed_per_session: BTreeMap<(&str, SessionGen), usize> = BTreeMap::new();
        for victim in close_docs {
            *closed_per_session
                .entry((victim.session_key.as_str(), victim.session_gen))
                .or_insert(0) += 1;
        }
        let mut stale: Vec<&WatchdogMetrics> = watchdogs
            .iter()
            .filter(|watchdog| {
                let closing_count = closed_per_session
                    .get(&(watchdog.session_key.as_str(), watchdog.session_gen))
                    .copied()
                    .unwrap_or(0);
                let remaining_docs = watchdog.open_doc_count.saturating_sub(closing_count);
                let idle_ms = now_ms.saturating_sub(watchdog.last_used_ms);
                !watchdog.busy && remaining_docs == 0 && idle_ms >= self.watchdog_idle_ttl_ms
            })
            .collect();
        stale.sort_by(|a, b| {
            a.last_used_ms
                .cmp(&b.last_used_ms)
                .then_with(|| a.session_key.cmp(&b.session_key))
        });
        stale
            .into_iter()
            .map(|watchdog| (watchdog.session_key.clone(), watchdog.session_gen))
            .collect()
    }

    #[allow(clippy::too_many_arguments)]
    pub fn plan_acquire(
        &self,
        mem: HostMemSnapshot,
        target_project: &str,
        target_lib_root: &str,
        target_already_open_idle: bool,
        workers: &[WorkerMetrics],
        watchdogs: &[WatchdogMetrics],
        spawning_count: usize,
    ) -> ScheduleDecision {
        if target_already_open_idle {
            return ScheduleDecision::AdmitWarm;
        }
        // Always admit the very first worker on an empty pool so the server can
        // make forward progress even on tight-RAM hosts.
        if workers.is_empty() && spawning_count == 0 {
            return ScheduleDecision::AdmitSpawn {
                close_docs: Vec::new(),
                evict_watchdogs: Vec::new(),
            };
        }

        let required_pss = self.est_worker_pss(target_project, target_lib_root);

        // Why: a newly opened FileWorker (`cold_import_ms == 0`) is still loading
        // Mathlib `.olean`s, so its current `/proc` PSS understates its eventual
        // peak. Reserve the remaining expected growth (`est_pss - current_pss`)
        // plus any untracked spawns so concurrent cold admissions don't OOM mid-import.
        let cold_busy_count = workers
            .iter()
            .filter(|worker| worker.busy && worker.cold_import_ms == 0)
            .count();
        let cold_growth_reserve: u64 = workers
            .iter()
            .filter(|worker| worker.busy && worker.cold_import_ms == 0)
            .map(|worker| {
                self.est_worker_pss(&worker.project, &worker.lib_root)
                    .saturating_sub(worker.pss_bytes)
            })
            .fold(0u64, u64::saturating_add);
        let untracked_spawns = spawning_count.saturating_sub(cold_busy_count) as u64;
        let inflight_reserve = untracked_spawns
            .saturating_mul(required_pss)
            .saturating_add(cold_growth_reserve);

        let effective_avail = mem.avail_bytes.saturating_sub(inflight_reserve);
        let mem_target = required_pss.saturating_add(self.safety_floor_bytes());

        let (close_docs, reclaimed_bytes) =
            self.select_doc_victims(workers, mem.now_ms, effective_avail, mem_target);
        if effective_avail.saturating_add(reclaimed_bytes) >= mem_target {
            let evict_watchdogs = self.collect_stale_watchdogs(watchdogs, &close_docs, mem.now_ms);
            ScheduleDecision::AdmitSpawn {
                close_docs,
                evict_watchdogs,
            }
        } else {
            ScheduleDecision::WaitForRelease
        }
    }

    // Note [Build admission progress]
    //
    // `lake build` needs both CPU cores and RAM headroom alongside live LSP workers.
    // We still evict idle FileWorkers first via GDSF whenever `avail < mem_target`,
    // but when `active_builds == 0` we always admit the first build even if busy LSP
    // workers temporarily hold available RAM below `mem_target`. Refusing the first
    // build outright would deadlock multi-agent swarms waiting on a shared layer build.
    #[allow(clippy::too_many_arguments)]
    pub fn plan_build_admission(
        &self,
        mem: HostMemSnapshot,
        effective_cpus: usize,
        active_builds: usize,
        explicit_build_slots: Option<usize>,
        est_build_pss: u64,
        workers: &[WorkerMetrics],
        watchdogs: &[WatchdogMetrics],
    ) -> BuildAdmission {
        let max_slots = explicit_build_slots.unwrap_or_else(|| (effective_cpus / 4).clamp(1, 4));
        if active_builds >= max_slots {
            return BuildAdmission::Wait;
        }
        let mem_target = est_build_pss.saturating_add(self.safety_floor_bytes());
        let busy_lsp = workers.iter().filter(|worker| worker.busy).count();
        let lean_threads = plan_build_threads(effective_cpus, active_builds, busy_lsp);
        let (close_docs, reclaimed_bytes) =
            self.select_doc_victims(workers, mem.now_ms, mem.avail_bytes, mem_target);

        if active_builds == 0 || mem.avail_bytes.saturating_add(reclaimed_bytes) >= mem_target {
            let evict_watchdogs = self.collect_stale_watchdogs(watchdogs, &close_docs, mem.now_ms);
            BuildAdmission::Admit {
                lean_threads,
                close_docs,
                evict_watchdogs,
            }
        } else {
            BuildAdmission::Wait
        }
    }
}

// ── CheckGate & WorkspaceMailbox ────────────────────────────────────────────

pub struct CheckGate {
    max_concurrent: usize,
    gate_lock: Arc<StdMutex<usize>>,
    check_notify: Arc<Notify>,
    in_flight: Arc<AtomicUsize>,
    queued: Arc<AtomicUsize>,
    build_load: Option<(Arc<AtomicUsize>, Arc<Notify>)>,
}

pub struct CheckPermit {
    gate_lock: Arc<StdMutex<usize>>,
    in_flight: Arc<AtomicUsize>,
    check_notify: Arc<Notify>,
}

impl Drop for CheckPermit {
    fn drop(&mut self) {
        {
            let mut active = self.gate_lock.lock().unwrap_or_else(|e| e.into_inner());
            *active = active.saturating_sub(1);
            self.in_flight.store(*active, Ordering::Release);
        }
        self.check_notify.notify_waiters();
    }
}

struct QueueDec(Arc<AtomicUsize>);
impl Drop for QueueDec {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::AcqRel);
    }
}

impl CheckGate {
    pub fn with_build_load(
        max_concurrent: usize,
        active_builds: Arc<AtomicUsize>,
        build_notify: Arc<Notify>,
    ) -> Self {
        Self {
            max_concurrent: max_concurrent.max(1),
            gate_lock: Arc::new(StdMutex::new(0)),
            check_notify: Arc::new(Notify::new()),
            in_flight: Arc::new(AtomicUsize::new(0)),
            queued: Arc::new(AtomicUsize::new(0)),
            build_load: Some((active_builds, build_notify)),
        }
    }

    pub fn effective_limit(&self) -> usize {
        let active_builds = self
            .build_load
            .as_ref()
            .map_or(0, |(count, _)| count.load(Ordering::Acquire));
        if active_builds == 0 {
            self.max_concurrent
        } else {
            // Why: trim concurrent LSP checks to 75% while `lake build` is running
            // so builds get CPU headroom without stalling interactive agent loops.
            (self.max_concurrent * 3 / 4).max(1)
        }
    }

    fn try_claim(&self) -> Option<CheckPermit> {
        let mut active = self.gate_lock.lock().unwrap_or_else(|e| e.into_inner());
        if *active < self.effective_limit() {
            *active += 1;
            self.in_flight.store(*active, Ordering::Release);
            Some(CheckPermit {
                gate_lock: Arc::clone(&self.gate_lock),
                in_flight: Arc::clone(&self.in_flight),
                check_notify: Arc::clone(&self.check_notify),
            })
        } else {
            None
        }
    }

    pub async fn acquire(&self, deadline: Instant) -> Result<CheckPermit, ApiError> {
        if let Some(permit) = self.try_claim() {
            return Ok(permit);
        }
        self.queued.fetch_add(1, Ordering::AcqRel);
        let _queue_guard = QueueDec(Arc::clone(&self.queued));
        loop {
            // Invariant: register notifications before calling `try_claim` so a permit
            // release or build completion between check and await cannot be missed.
            let check_notified = self.check_notify.notified();
            tokio::pin!(check_notified);
            check_notified.as_mut().enable();
            let build_notify = self
                .build_load
                .as_ref()
                .map(|(_, notify)| Arc::clone(notify));
            let build_notified = build_notify.as_ref().map(|notify| notify.notified());
            tokio::pin!(build_notified);
            if let Some(notified) = build_notified.as_mut().as_pin_mut() {
                notified.enable();
            }
            if let Some(permit) = self.try_claim() {
                return Ok(permit);
            }
            let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
                return Err(ApiError::server_error(
                    503,
                    "server_overloaded",
                    true,
                    "server check concurrency limit reached",
                ));
            };
            let wait = tokio::time::timeout(remaining, async {
                if let Some(notified) = build_notified.as_pin_mut() {
                    tokio::select! { _ = &mut check_notified => {}, _ = notified => {} }
                } else {
                    check_notified.await;
                }
            })
            .await;
            if wait.is_err() {
                return Err(ApiError::server_error(
                    503,
                    "server_overloaded",
                    true,
                    "server check concurrency limit reached",
                ));
            }
        }
    }

    pub fn stats(&self) -> (usize, usize) {
        (
            self.in_flight.load(Ordering::Acquire),
            self.queued.load(Ordering::Acquire),
        )
    }
}

pub fn check_queue_budget(exec_timeout: Duration) -> Duration {
    if exec_timeout >= Duration::from_secs(30) {
        exec_timeout.saturating_mul(2).min(Duration::from_secs(300))
    } else {
        exec_timeout
    }
}

#[derive(Default)]
pub struct WorkspaceMailbox {
    pending: Arc<StdMutex<HashMap<String, usize>>>,
}

pub struct MailboxGuard {
    pending: Arc<StdMutex<HashMap<String, usize>>>,
    ws_id: String,
}

impl Drop for MailboxGuard {
    fn drop(&mut self) {
        if let Ok(mut map) = self.pending.lock()
            && let Some(v) = map.get_mut(&self.ws_id)
        {
            if *v <= 1 {
                map.remove(&self.ws_id);
            } else {
                *v -= 1;
            }
        }
    }
}

impl WorkspaceMailbox {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn acquire(&self, ws_id: &str, limit: usize) -> Result<MailboxGuard, ApiError> {
        let mut map = self.pending.lock().unwrap_or_else(|e| e.into_inner());
        let cur = map.get(ws_id).copied().unwrap_or(0);
        if limit == 0 || cur >= limit {
            return Err(ApiError::server_error(
                503,
                "workspace_overloaded",
                true,
                format!("workspace {ws_id:?} exceeded pending check limit ({limit})"),
            ));
        }
        map.insert(ws_id.to_owned(), cur + 1);
        Ok(MailboxGuard {
            pending: Arc::clone(&self.pending),
            ws_id: ws_id.to_owned(),
        })
    }

    pub fn pending(&self, ws_id: &str) -> usize {
        self.pending
            .lock()
            .ok()
            .and_then(|m| m.get(ws_id).copied())
            .unwrap_or(0)
    }
}

// ── LspPool ─────────────────────────────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EvictOutcome {
    EvictedIdle,
    MarkedBusy,
    Absent,
}

struct PoolSlot {
    busy: bool,
    session_gen: SessionGen,
    last_used_ms: u64,
    lru_seq: u64,
    pss_bytes: u64,
    session: Option<Arc<LeanLspSession>>,
}

struct PoolInner {
    max_sessions: usize,
    next_gen: SessionGen,
    next_seq: u64,
    entries: BTreeMap<String, PoolSlot>,
    pending_recycle: HashSet<(String, SessionGen)>,
}

impl PoolInner {
    fn new(max_sessions: usize) -> Self {
        Self {
            max_sessions: max_sessions.max(1),
            next_gen: SessionGen::new(1),
            next_seq: 1,
            entries: BTreeMap::new(),
            pending_recycle: HashSet::new(),
        }
    }

    fn alloc_gen(&mut self) -> SessionGen {
        let g = self.next_gen;
        self.next_gen = g.next();
        g
    }

    fn alloc_seq(&mut self) -> u64 {
        let s = self.next_seq;
        self.next_seq = self.next_seq.saturating_add(1);
        s
    }

    fn is_current(&self, key: &str, g: SessionGen) -> bool {
        self.entries.get(key).is_some_and(|e| e.session_gen == g)
    }

    #[allow(clippy::type_complexity)]
    fn acquire_slot(
        &mut self,
        key: &str,
        now_ms: u64,
    ) -> Option<(
        SessionGen,
        Option<Arc<LeanLspSession>>,
        Option<Arc<LeanLspSession>>,
    )> {
        if let Some(e) = self.entries.get(key) {
            if e.busy {
                return None;
            }
            let seq = self.alloc_seq();
            let entry = self.entries.get_mut(key).expect("present");
            entry.busy = true;
            entry.last_used_ms = now_ms;
            entry.lru_seq = seq;
            let gen_tok = entry.session_gen;
            if let Some(s) = entry.session.clone()
                && s.is_alive()
                && !s.needs_recycle()
            {
                return Some((gen_tok, Some(s), None));
            }
            let stale = entry.session.take();
            return Some((gen_tok, None, stale));
        }

        let evicted = if self.entries.len() >= self.max_sessions {
            let vkey = self
                .entries
                .iter()
                .filter(|(_, e)| !e.busy)
                .min_by(|(ka, ea), (kb, eb)| ea.lru_seq.cmp(&eb.lru_seq).then_with(|| ka.cmp(kb)))
                .map(|(k, _)| k.clone())?;
            self.entries.remove(&vkey).and_then(|e| e.session)
        } else {
            None
        };
        let gen_tok = self.alloc_gen();
        let seq = self.alloc_seq();
        self.entries.insert(
            key.to_owned(),
            PoolSlot {
                busy: true,
                session_gen: gen_tok,
                last_used_ms: now_ms,
                lru_seq: seq,
                pss_bytes: 0,
                session: None,
            },
        );
        Some((gen_tok, None, evicted))
    }

    fn release_entry(
        &mut self,
        key: &str,
        g: SessionGen,
        sess: Arc<LeanLspSession>,
        touch_lru: bool,
    ) -> Option<Arc<LeanLspSession>> {
        let deferred = self.pending_recycle.remove(&(key.to_owned(), g));
        let recycle = deferred || sess.needs_recycle() || !sess.is_alive();
        if !self.is_current(key, g) {
            return Some(sess);
        }
        if recycle {
            self.entries.remove(key);
            return Some(sess);
        }
        let seq = touch_lru.then(|| self.alloc_seq());
        if let Some(e) = self.entries.get_mut(key) {
            e.busy = false;
            if let Some(s) = seq {
                e.last_used_ms = monotonic_ms();
                e.lru_seq = s;
            }
        }
        None
    }
}

struct SpawningGuard {
    count: Arc<AtomicUsize>,
    notify: Arc<Notify>,
}

impl Drop for SpawningGuard {
    fn drop(&mut self) {
        self.count.fetch_sub(1, Ordering::AcqRel);
        self.notify.notify_waiters();
    }
}

fn lib_root_from_relpath(rel: &str) -> String {
    match rel.trim_start_matches("./").split_once('/') {
        Some((first, _)) if !first.is_empty() => first.to_owned(),
        _ => ".".to_owned(),
    }
}

pub struct LspLease {
    pool_inner: Arc<Mutex<PoolInner>>,
    notify: Arc<Notify>,
    key: String,
    session_gen: SessionGen,
    session: Option<Arc<LeanLspSession>>,
    attached: Vec<Box<dyn std::any::Any + Send>>,
}

impl LspLease {
    pub fn session(&self) -> &Arc<LeanLspSession> {
        self.session.as_ref().expect("lease session present")
    }

    pub const fn session_gen(&self) -> SessionGen {
        self.session_gen
    }

    pub fn attach_guard<T: Send + 'static>(&mut self, guard: T) {
        self.attached.push(Box::new(guard));
    }

    pub async fn release(mut self) {
        let attached = std::mem::take(&mut self.attached);
        if let Some(sess) = self.session.take() {
            release_session_async(
                &self.pool_inner,
                &self.notify,
                &self.key,
                self.session_gen,
                sess,
                true,
            )
            .await;
        }
        drop(attached);
    }
}

impl Drop for LspLease {
    fn drop(&mut self) {
        let attached = std::mem::take(&mut self.attached);
        if let Some(sess) = self.session.take() {
            if sess.needs_recycle() {
                sess.force_kill();
            }
            let (inner, notify, key, g) = (
                Arc::clone(&self.pool_inner),
                Arc::clone(&self.notify),
                std::mem::take(&mut self.key),
                self.session_gen,
            );
            if let Ok(h) = tokio::runtime::Handle::try_current() {
                h.spawn(async move {
                    release_session_async(&inner, &notify, &key, g, sess, true).await;
                    drop(attached);
                });
            } else {
                sess.force_kill();
                drop(attached);
            }
        }
    }
}

async fn release_session_async(
    pool_inner: &Arc<Mutex<PoolInner>>,
    notify: &Arc<Notify>,
    key: &str,
    g: SessionGen,
    sess: Arc<LeanLspSession>,
    touch_lru: bool,
) {
    let to_close = pool_inner
        .lock()
        .await
        .release_entry(key, g, sess, touch_lru);
    if let Some(s) = to_close {
        s.close().await;
    }
    notify.notify_waiters();
}

pub struct LspPool {
    inner: Arc<Mutex<PoolInner>>,
    admission_lock: Arc<Mutex<()>>,
    notify: Arc<Notify>,
    spawner: SessionSpawner,
    memory_reader: MemoryReader,
    scheduler: Arc<StdMutex<ResourceScheduler>>,
    dynamic_mode: bool,
    spawning_count: Arc<AtomicUsize>,
}

impl LspPool {
    pub fn new(
        max_sessions: usize,
        spawner: SessionSpawner,
        memory_reader: MemoryReader,
        scheduler: Arc<StdMutex<ResourceScheduler>>,
        dynamic_mode: bool,
    ) -> Self {
        let cap = if dynamic_mode {
            usize::MAX / 2
        } else {
            max_sessions
        };
        Self {
            inner: Arc::new(Mutex::new(PoolInner::new(cap))),
            admission_lock: Arc::new(Mutex::new(())),
            notify: Arc::new(Notify::new()),
            spawner,
            memory_reader,
            scheduler,
            dynamic_mode,
            spawning_count: Arc::new(AtomicUsize::new(0)),
        }
    }

    pub fn notified(&self) -> tokio::sync::futures::Notified<'_> {
        self.notify.notified()
    }

    pub const fn is_dynamic_mode(&self) -> bool {
        self.dynamic_mode
    }

    pub async fn has_session(&self, key: &str) -> bool {
        self.inner.lock().await.entries.contains_key(key)
    }

    pub async fn acquire_for_target(
        &self,
        key: &str,
        target_project: Option<&str>,
        target_rel: Option<&str>,
        timeout: Duration,
    ) -> Result<LspLease, ApiError> {
        let deadline = Instant::now() + timeout;
        let target_lib_root = target_rel
            .map(lib_root_from_relpath)
            .unwrap_or_else(|| ".".to_owned());

        let (session_gen, reuse_sess, spawn_guard) = loop {
            let notified = self.notify.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();

            if !self.dynamic_mode {
                let res = self.inner.lock().await.acquire_slot(key, monotonic_ms());
                if let Some((g, reuse, evicted)) = res {
                    if let Some(v) = evicted {
                        v.close().await;
                    }
                    break (g, reuse, None);
                }
            } else {
                let _admit = self.admission_lock.lock().await;
                let (is_warm_open, busy, stale, sess_proj) = {
                    let mut guard = self.inner.lock().await;
                    match guard.entries.get(key) {
                        Some(e) if e.busy => (false, true, None, None),
                        Some(e) => {
                            if let Some(s) = e.session.clone()
                                && s.is_alive()
                                && !s.needs_recycle()
                            {
                                let open = target_rel.is_none_or(|rel| {
                                    s.cached_open_doc_snapshots()
                                        .iter()
                                        .any(|(_, r, ..)| r == rel)
                                });
                                (open, false, None, Some(s.project_name().to_owned()))
                            } else {
                                let stale = guard.entries.remove(key).and_then(|e| e.session);
                                self.notify.notify_waiters();
                                (false, false, stale, None)
                            }
                        }
                        None => (false, false, None, None),
                    }
                };
                if let Some(s) = stale {
                    s.close().await;
                    continue;
                }
                if is_warm_open {
                    if let Some((g, Some(s), None)) =
                        self.inner.lock().await.acquire_slot(key, monotonic_ms())
                    {
                        break (g, Some(s), None);
                    }
                    continue;
                }
                if !busy {
                    let proj = target_project.or(sess_proj.as_deref()).unwrap_or("");
                    let (workers, watchdogs) = self.collect_scheduler_metrics().await;
                    let (total_bytes, avail_bytes) = (self.memory_reader)();
                    let spawning = self.spawning_count.load(Ordering::Acquire);
                    let decision = self
                        .scheduler
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .plan_acquire(
                            HostMemSnapshot {
                                total_bytes,
                                avail_bytes,
                                now_ms: monotonic_ms(),
                            },
                            proj,
                            &target_lib_root,
                            false,
                            &workers,
                            &watchdogs,
                            spawning,
                        );
                    if let ScheduleDecision::AdmitSpawn {
                        close_docs,
                        evict_watchdogs,
                    } = decision
                    {
                        let filtered: Vec<(String, SessionGen)> = evict_watchdogs
                            .into_iter()
                            .filter(|(k, _)| k != key)
                            .collect();
                        let _ = self.apply_scheduler_evictions(&close_docs, &filtered).await;
                        if let Some((g, reuse, evicted)) =
                            self.inner.lock().await.acquire_slot(key, monotonic_ms())
                        {
                            if let Some(v) = evicted {
                                v.close().await;
                            }
                            self.spawning_count.fetch_add(1, Ordering::AcqRel);
                            let sg = SpawningGuard {
                                count: Arc::clone(&self.spawning_count),
                                notify: Arc::clone(&self.notify),
                            };
                            break (g, reuse, Some(sg));
                        }
                        continue;
                    }
                }
            }

            let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
                return Err(ApiError::server_error(
                    503,
                    "lsp_pool_busy",
                    true,
                    format!("LSP pool busy waiting for {key:?}"),
                ));
            };
            if tokio::time::timeout(rem, &mut notified).await.is_err() {
                return Err(ApiError::server_error(
                    503,
                    "lsp_pool_busy",
                    true,
                    format!("LSP pool busy waiting for {key:?}"),
                ));
            }
        };

        let session = if let Some(warm) = reuse_sess {
            warm
        } else {
            let spawned = match (self.spawner)(key, session_gen) {
                Ok(s) => s,
                Err(e) => {
                    let mut guard = self.inner.lock().await;
                    guard.pending_recycle.remove(&(key.to_owned(), session_gen));
                    if guard.is_current(key, session_gen) {
                        guard.entries.remove(key);
                    }
                    self.notify.notify_waiters();
                    return Err(e);
                }
            };
            {
                let mut guard = self.inner.lock().await;
                if let Some(e) = guard
                    .entries
                    .get_mut(key)
                    .filter(|e| e.session_gen == session_gen)
                {
                    e.session = Some(Arc::clone(&spawned));
                } else {
                    guard.pending_recycle.remove(&(key.to_owned(), session_gen));
                    drop(guard);
                    spawned.close().await;
                    return Err(ApiError::server_error(
                        503,
                        "lsp_evicted_during_spawn",
                        true,
                        "LSP session was evicted during startup",
                    ));
                }
            }
            if let Err(e) = spawned.start().await {
                let mut guard = self.inner.lock().await;
                guard.pending_recycle.remove(&(key.to_owned(), session_gen));
                if guard.is_current(key, session_gen) {
                    guard.entries.remove(key);
                }
                drop(guard);
                spawned.close().await;
                self.notify.notify_waiters();
                return Err(e);
            }
            let mut guard = self.inner.lock().await;
            if guard.is_current(key, session_gen) {
                if guard
                    .pending_recycle
                    .contains(&(key.to_owned(), session_gen))
                {
                    spawned.mark_needs_recycle();
                }
                spawned
            } else {
                guard.pending_recycle.remove(&(key.to_owned(), session_gen));
                drop(guard);
                spawned.close().await;
                return Err(ApiError::server_error(
                    503,
                    "lsp_evicted_during_spawn",
                    true,
                    "LSP session was evicted during startup",
                ));
            }
        };

        let mut lease = LspLease {
            pool_inner: Arc::clone(&self.inner),
            notify: Arc::clone(&self.notify),
            key: key.to_owned(),
            session_gen,
            session: Some(session),
            attached: Vec::new(),
        };
        if let Some(sg) = spawn_guard {
            lease.attach_guard(sg);
        }
        Ok(lease)
    }

    pub async fn collect_scheduler_metrics(&self) -> (Vec<WorkerMetrics>, Vec<WatchdogMetrics>) {
        let snap: Vec<_> = {
            let guard = self.inner.lock().await;
            guard
                .entries
                .iter()
                .filter_map(|(k, e)| {
                    let s = e.session.as_ref()?;
                    Some((
                        k.clone(),
                        e.session_gen,
                        e.busy,
                        e.last_used_ms,
                        s.pid(),
                        s.project_name().to_owned(),
                        s.cached_open_doc_snapshots(),
                    ))
                })
                .collect()
        };
        let pids: Vec<u32> = snap
            .iter()
            .filter(|(_, _, _, _, _, _, docs)| !docs.is_empty())
            .filter_map(|(_, _, _, _, pid, _, _)| *pid)
            .collect();

        let proc_samples = if pids.is_empty() {
            HashMap::new()
        } else {
            tokio::task::spawn_blocking(move || {
                let tree = ProcTreeSnapshot::capture();
                let mut out = HashMap::with_capacity(pids.len());
                for pid in pids {
                    let by_uri = tree.file_worker_pss_by_uri(pid);
                    let kids = if by_uri.is_empty() {
                        tree.lean_worker_children_pss(pid)
                    } else {
                        Vec::new()
                    };
                    let tree_pss = if by_uri.is_empty() && kids.is_empty() {
                        tree.process_tree_pss_bytes(pid)
                    } else {
                        0
                    };
                    out.insert(pid, (by_uri, kids, tree_pss));
                }
                out
            })
            .await
            .unwrap_or_default()
        };

        let (mut workers, mut watchdogs, mut obs) =
            (Vec::new(), Vec::with_capacity(snap.len()), Vec::new());
        for (key, gen_tok, busy, last_used_ms, pid_opt, project, docs) in snap {
            watchdogs.push(WatchdogMetrics {
                session_key: key.clone(),
                session_gen: gen_tok,
                last_used_ms,
                open_doc_count: docs.len(),
                busy,
            });
            if docs.is_empty() {
                continue;
            }
            let (by_uri, fallback_pss) = pid_opt
                .and_then(|p| proc_samples.get(&p))
                .map(|(u, kids, t)| {
                    let fb = if !u.is_empty() {
                        0
                    } else if !kids.is_empty() {
                        kids.iter().copied().fold(0u64, u64::saturating_add)
                            / (kids.len().max(docs.len()) as u64).max(1)
                    } else {
                        *t / (docs.len() as u64).max(1)
                    };
                    (u.clone(), fb)
                })
                .unwrap_or_default();
            let doc_count = docs.len();
            for (uri, rel_path, cold_import_ms, hit_count, doc_last, is_primary) in docs {
                let lib_root = lib_root_from_relpath(&rel_path);
                let direct = by_uri.get(&uri).copied();
                let pss = direct.unwrap_or(fallback_pss);
                if let Some(real) = direct {
                    obs.push((project.clone(), lib_root.clone(), real));
                } else if fallback_pss >= MIN_OBSERVED_PSS_BYTES
                    && (doc_count == 1 || cold_import_ms > 0)
                {
                    obs.push((project.clone(), lib_root.clone(), fallback_pss));
                }
                workers.push(WorkerMetrics {
                    session_key: key.clone(),
                    session_gen: gen_tok,
                    doc_uri: rel_path,
                    project: project.clone(),
                    lib_root,
                    pss_bytes: pss,
                    cold_import_ms,
                    hit_count,
                    last_used_ms: doc_last,
                    busy,
                    is_primary_file: is_primary,
                });
            }
        }
        if !obs.is_empty() {
            let mut sched = self.scheduler.lock().unwrap_or_else(|e| e.into_inner());
            for (p, lr, pss) in obs {
                sched.observe_worker_pss(&p, &lr, pss);
            }
        }
        (workers, watchdogs)
    }

    pub async fn apply_scheduler_evictions(
        &self,
        close_docs: &[DocVictim],
        evict_watchdogs: &[(String, SessionGen)],
    ) -> (usize, usize) {
        let mut by_sess: HashMap<(String, SessionGen), Vec<String>> = HashMap::new();
        for v in close_docs {
            by_sess
                .entry((v.session_key.clone(), v.session_gen))
                .or_default()
                .push(v.doc_uri.clone());
        }
        let reserved: Vec<_> = if by_sess.is_empty() {
            Vec::new()
        } else {
            let mut guard = self.inner.lock().await;
            by_sess
                .into_iter()
                .filter_map(|((k, g), docs)| {
                    let e = guard.entries.get_mut(&k)?;
                    if e.session_gen == g && !e.busy {
                        let s = e.session.clone()?;
                        e.busy = true;
                        Some((k, g, s, docs))
                    } else {
                        None
                    }
                })
                .collect()
        };
        let mut closed = 0;
        for (k, g, sess, docs) in reserved {
            for doc in docs {
                if sess.close_doc(&doc).await {
                    closed += 1;
                }
            }
            release_session_async(&self.inner, &self.notify, &k, g, sess, false).await;
        }
        let wds: Vec<Arc<LeanLspSession>> = if evict_watchdogs.is_empty() {
            Vec::new()
        } else {
            let mut guard = self.inner.lock().await;
            let mut out = Vec::new();
            for (k, g) in evict_watchdogs {
                if guard
                    .entries
                    .get(k)
                    .is_some_and(|e| e.session_gen == *g && !e.busy)
                    && let Some(slot) = guard.entries.remove(k)
                    && let Some(s) = slot.session
                {
                    out.push(s);
                }
            }
            if !out.is_empty() {
                self.notify.notify_waiters();
            }
            out
        };
        let evicted = wds.len();
        for s in wds {
            s.close().await;
        }
        (closed, evicted)
    }

    async fn reserve_idle_for_maintenance(
        &self,
        key: &str,
        wait: Duration,
    ) -> Option<(SessionGen, Arc<LeanLspSession>)> {
        let deadline = Instant::now() + wait;
        loop {
            let notified = self.notify.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();
            {
                let mut guard = self.inner.lock().await;
                let e = guard.entries.get_mut(key)?;
                if !e.busy {
                    let s = e.session.clone()?;
                    e.busy = true;
                    return Some((e.session_gen, s));
                }
            }
            let rem = deadline.checked_duration_since(Instant::now())?;
            if tokio::time::timeout(rem, &mut notified).await.is_err() {
                return None;
            }
        }
    }

    pub async fn open_doc_relpaths(&self, key: &str) -> Vec<String> {
        let sess = self
            .inner
            .lock()
            .await
            .entries
            .get(key)
            .and_then(|e| e.session.clone());
        sess.map(|s| {
            s.cached_open_doc_snapshots()
                .into_iter()
                .map(|(_, rel, ..)| rel)
                .collect()
        })
        .unwrap_or_default()
    }

    pub async fn close_docs_in_session(&self, key: &str, rel_paths: &BTreeSet<String>) -> usize {
        if rel_paths.is_empty() {
            return 0;
        }
        let Some((g, sess)) = self
            .reserve_idle_for_maintenance(key, Duration::from_secs(5))
            .await
        else {
            if let Some(s) = self
                .inner
                .lock()
                .await
                .entries
                .get(key)
                .and_then(|e| e.session.as_ref())
            {
                s.enqueue_close_docs(rel_paths);
            }
            return 0;
        };
        let mut closed = 0;
        if sess.is_alive() {
            for rel in rel_paths {
                if sess.close_doc(rel).await {
                    closed += 1;
                }
            }
        }
        release_session_async(&self.inner, &self.notify, key, g, sess, false).await;
        closed
    }

    pub async fn notify_if_warm(
        &self,
        key: &str,
        changes: &[(RelPath, u32)],
        close_open_files: bool,
    ) -> bool {
        let Some((g, sess)) = self
            .reserve_idle_for_maintenance(key, Duration::from_secs(5))
            .await
        else {
            if let Some(s) = self
                .inner
                .lock()
                .await
                .entries
                .get(key)
                .and_then(|e| e.session.as_ref())
            {
                s.enqueue_watched_files(changes, close_open_files);
                return true;
            }
            return false;
        };
        if sess.is_alive() {
            sess.notify_watched_files(changes, close_open_files).await;
        }
        release_session_async(&self.inner, &self.notify, key, g, sess, false).await;
        true
    }

    pub async fn evict(&self, key: &str, only_if_idle: bool, force_kill: bool) -> bool {
        let removed = {
            let mut guard = self.inner.lock().await;
            let ok = guard
                .entries
                .get(key)
                .is_some_and(|e| !only_if_idle || !e.busy);
            if ok && let Some(slot) = guard.entries.remove(key) {
                guard
                    .pending_recycle
                    .remove(&(key.to_owned(), slot.session_gen));
                self.notify.notify_waiters();
                Some(slot.session)
            } else {
                None
            }
        };
        let Some(opt) = removed else {
            return false;
        };
        if let Some(s) = opt {
            if force_kill {
                s.force_kill();
            } else {
                s.close().await;
            }
        }
        true
    }

    pub async fn evict_or_mark_recycle(&self, key: &str, force_kill: bool) -> EvictOutcome {
        enum Act {
            Evict(Option<Arc<LeanLspSession>>),
            Marked,
            Absent,
        }
        let act = {
            let mut guard = self.inner.lock().await;
            match guard.entries.get(key) {
                Some(e) if !e.busy => {
                    let slot = guard.entries.remove(key).expect("present");
                    guard
                        .pending_recycle
                        .remove(&(key.to_owned(), slot.session_gen));
                    self.notify.notify_waiters();
                    Act::Evict(slot.session)
                }
                Some(e) => {
                    let gen_tok = e.session_gen;
                    if let Some(s) = &e.session {
                        s.mark_needs_recycle();
                    }
                    guard.pending_recycle.insert((key.to_owned(), gen_tok));
                    Act::Marked
                }
                None => Act::Absent,
            }
        };
        match act {
            Act::Evict(opt) => {
                if let Some(s) = opt {
                    if force_kill {
                        s.force_close().await;
                    } else {
                        s.close().await;
                    }
                }
                EvictOutcome::EvictedIdle
            }
            Act::Marked => EvictOutcome::MarkedBusy,
            Act::Absent => EvictOutcome::Absent,
        }
    }

    pub async fn evict_idle_older_than(&self, max_idle_ms: u64) -> usize {
        let now = monotonic_ms();
        let victims: Vec<Arc<LeanLspSession>> = {
            let mut guard = self.inner.lock().await;
            let keys: Vec<String> = guard
                .entries
                .iter()
                .filter(|(_, e)| !e.busy && now.saturating_sub(e.last_used_ms) >= max_idle_ms)
                .map(|(k, _)| k.clone())
                .collect();
            let mut out = Vec::new();
            for k in keys {
                if let Some(slot) = guard.entries.remove(&k) {
                    guard.pending_recycle.remove(&(k, slot.session_gen));
                    if let Some(s) = slot.session {
                        out.push(s);
                    }
                }
            }
            if !out.is_empty() {
                self.notify.notify_waiters();
            }
            out
        };
        let n = victims.len();
        for s in victims {
            s.close().await;
        }
        n
    }

    pub async fn evict_largest_idle(&self) -> Option<(String, u64)> {
        let (k, pss, sess) = {
            let mut guard = self.inner.lock().await;
            let vkey = guard
                .entries
                .iter()
                .filter(|(_, e)| !e.busy)
                .max_by(|(ka, ea), (kb, eb)| {
                    ea.pss_bytes
                        .cmp(&eb.pss_bytes)
                        .then_with(|| eb.lru_seq.cmp(&ea.lru_seq))
                        .then_with(|| kb.cmp(ka))
                })
                .map(|(k, _)| k.clone())?;
            let slot = guard.entries.remove(&vkey)?;
            guard
                .pending_recycle
                .remove(&(vkey.clone(), slot.session_gen));
            self.notify.notify_waiters();
            (vkey, slot.pss_bytes, slot.session)
        };
        if let Some(s) = sess {
            s.close().await;
        }
        Some((k, pss))
    }

    pub async fn close_idle_files_older_than(&self, max_idle_ms: u64) -> usize {
        let now = monotonic_ms();
        let reserved: Vec<_> = {
            let mut guard = self.inner.lock().await;
            let keys: Vec<String> = guard
                .entries
                .iter()
                .filter(|(_, e)| {
                    !e.busy
                        && e.session.as_ref().is_some_and(|s| {
                            s.cached_open_doc_snapshots()
                                .iter()
                                .any(|(_, _, _, _, last, _)| {
                                    now.saturating_sub(*last) >= max_idle_ms
                                })
                        })
                })
                .map(|(k, _)| k.clone())
                .collect();
            keys.into_iter()
                .filter_map(|k| {
                    let e = guard.entries.get_mut(&k)?;
                    let s = e.session.clone()?;
                    e.busy = true;
                    Some((k, e.session_gen, s))
                })
                .collect()
        };
        let mut total = 0;
        for (k, g, sess) in reserved {
            total += sess.close_idle_files(max_idle_ms).await;
            release_session_async(&self.inner, &self.notify, &k, g, sess, false).await;
        }
        total
    }

    pub async fn close_all_idle_files(&self) -> usize {
        let reserved: Vec<_> = {
            let mut guard = self.inner.lock().await;
            let keys: Vec<String> = guard
                .entries
                .iter()
                .filter(|(_, e)| {
                    !e.busy
                        && e.session
                            .as_ref()
                            .is_some_and(|s| !s.cached_open_doc_snapshots().is_empty())
                })
                .map(|(k, _)| k.clone())
                .collect();
            keys.into_iter()
                .filter_map(|k| {
                    let e = guard.entries.get_mut(&k)?;
                    let s = e.session.clone()?;
                    e.busy = true;
                    Some((k, e.session_gen, s))
                })
                .collect()
        };
        let mut total = 0;
        for (k, g, sess) in reserved {
            total += sess.close_all_files().await;
            release_session_async(&self.inner, &self.notify, &k, g, sess, false).await;
        }
        total
    }

    pub async fn evict_all(&self) {
        let items: Vec<(bool, Arc<LeanLspSession>)> = {
            let mut guard = self.inner.lock().await;
            let entries = std::mem::take(&mut guard.entries);
            guard.pending_recycle.clear();
            self.notify.notify_waiters();
            entries
                .into_values()
                .filter_map(|e| e.session.map(|s| (e.busy, s)))
                .collect()
        };
        for (busy, s) in items {
            if busy {
                s.force_kill();
            } else {
                s.close().await;
            }
        }
    }

    pub async fn refresh_and_read_pss_map(&self) -> HashMap<String, u64> {
        let snap: Vec<(String, SessionGen, u32)> = {
            let guard = self.inner.lock().await;
            guard
                .entries
                .iter()
                .filter_map(|(k, e)| {
                    let pid = e.session.as_ref()?.pid()?;
                    Some((k.clone(), e.session_gen, pid))
                })
                .collect()
        };
        if snap.is_empty() {
            return HashMap::new();
        }
        let (out, updates) = tokio::task::spawn_blocking(move || {
            let tree = ProcTreeSnapshot::capture();
            let (mut out, mut upd) = (
                HashMap::with_capacity(snap.len()),
                Vec::with_capacity(snap.len()),
            );
            for (k, g, pid) in snap {
                let pss = tree.process_tree_pss_bytes(pid);
                out.insert(k.clone(), pss);
                upd.push((k, g, pss));
            }
            (out, upd)
        })
        .await
        .unwrap_or_default();
        let mut guard = self.inner.lock().await;
        for (k, g, pss) in updates {
            if let Some(e) = guard.entries.get_mut(&k).filter(|e| e.session_gen == g) {
                e.pss_bytes = pss;
            }
        }
        out
    }

    pub async fn session_breakdown(&self) -> (usize, usize, usize, usize) {
        let guard = self.inner.lock().await;
        let warm = guard.entries.len();
        let busy = guard.entries.values().filter(|e| e.busy).count();
        let (mut loaded, mut idle_wd) = (0, 0);
        for e in guard.entries.values() {
            if e.session
                .as_ref()
                .is_some_and(|s| !s.cached_open_doc_snapshots().is_empty())
            {
                loaded += 1;
            } else if !e.busy {
                idle_wd += 1;
            }
        }
        (warm, busy, loaded, idle_wd)
    }
}
