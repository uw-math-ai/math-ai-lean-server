//! Async `LspPool` backed by `lean_kernel::pool_state::LspPoolState` and
//! `lean_kernel::scheduler::ResourceScheduler`, global `CheckGate`, and per-workspace `WorkspaceMailbox`.

use crate::host::MemoryReader;
use crate::host::{ProcTreeSnapshot, monotonic_ms, read_effective_memory_bytes};
use crate::lsp_proc::LeanLspSession;
use lean_kernel::pool_state::{AcquireAction, LspPoolState};
use lean_kernel::scheduler::{
    DocVictim, GIB, HostMemSnapshot, MIN_OBSERVED_PSS_BYTES, ResourceScheduler, ScheduleDecision,
    WatchdogMetrics, WorkerMetrics,
};
use lean_kernel::types::{ApiError, RelPath, SessionGen};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex as StdMutex};
use std::time::{Duration, Instant};
use tokio::sync::{Mutex, Notify};

/// Spawner factory creating a configured [`LeanLspSession`] for `(key, session_gen)`.
pub type SessionSpawner =
    Arc<dyn Fn(&str, SessionGen) -> Result<Arc<LeanLspSession>, ApiError> + Send + Sync>;

/// Optional override for reading process-tree PSS bytes (for deterministic tests).
pub type PssReader = Arc<dyn Fn(u32) -> u64 + Send + Sync>;

/// Global bounded check concurrency gate with deadline-aware admission control and
/// dynamic CPU throttling while `lake build` jobs are active.
pub struct CheckGate {
    max_concurrent: usize,
    gate_lock: Arc<StdMutex<usize>>,
    check_notify: Arc<Notify>,
    in_flight: Arc<AtomicUsize>,
    queued: Arc<AtomicUsize>,
    build_load: Option<(Arc<AtomicUsize>, Arc<Notify>)>,
}

/// RAII permit decrementing `in_flight` on drop.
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

struct QueueDecrementGuard(Arc<AtomicUsize>);
impl Drop for QueueDecrementGuard {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::AcqRel);
    }
}

impl CheckGate {
    pub fn new(max_concurrent: usize) -> Self {
        Self {
            max_concurrent: max_concurrent.max(1),
            gate_lock: Arc::new(StdMutex::new(0)),
            check_notify: Arc::new(Notify::new()),
            in_flight: Arc::new(AtomicUsize::new(0)),
            queued: Arc::new(AtomicUsize::new(0)),
            build_load: None,
        }
    }

    /// Create a `CheckGate` that dynamically scales check concurrency down while `lake build`
    /// jobs are running (`0` builds -> full, `>= 1` build -> half, min `1`)
    /// so builds finish promptly without oversubscribing host CPUs and checks never starve.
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
            .map_or(0, |(counter, _)| counter.load(Ordering::Acquire));
        if active_builds == 0 {
            self.max_concurrent
        } else {
            (self.max_concurrent / 2).max(1)
        }
    }

    fn try_claim(&self) -> Option<CheckPermit> {
        let mut active = self.gate_lock.lock().unwrap_or_else(|e| e.into_inner());
        let limit = self.effective_limit();
        if *active < limit {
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
        let _qguard = QueueDecrementGuard(Arc::clone(&self.queued));
        loop {
            let check_notified = self.check_notify.notified();
            tokio::pin!(check_notified);
            check_notified.as_mut().enable();

            let build_notify_ref = self.build_load.as_ref().map(|(_, n)| Arc::clone(n));
            let build_notified = build_notify_ref.as_ref().map(|n| n.notified());
            tokio::pin!(build_notified);
            if let Some(bn) = build_notified.as_mut().as_pin_mut() {
                bn.enable();
            }

            if let Some(permit) = self.try_claim() {
                return Ok(permit);
            }

            let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
                return Err(ApiError::server_error(
                    503,
                    "server_overloaded",
                    true,
                    "server check concurrency limit reached",
                ));
            };
            let wait_res = tokio::time::timeout(rem, async {
                match build_notified.as_pin_mut() {
                    Some(bn) => {
                        tokio::select! {
                            _ = &mut check_notified => {}
                            _ = bn => {}
                        }
                    }
                    None => {
                        check_notified.await;
                    }
                }
            })
            .await;
            if wait_res.is_err() {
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

/// Per-workspace bounded pending check mailbox.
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

    pub fn acquire(&self, workspace_id: &str, limit: usize) -> Result<MailboxGuard, ApiError> {
        let mut map = self.pending.lock().unwrap_or_else(|e| e.into_inner());
        let cur = map.get(workspace_id).copied().unwrap_or(0);
        if limit == 0 || cur >= limit {
            return Err(ApiError::server_error(
                503,
                "workspace_overloaded",
                true,
                format!("workspace {workspace_id:?} exceeded pending check limit ({limit})"),
            ));
        }
        map.insert(workspace_id.to_owned(), cur + 1);
        Ok(MailboxGuard {
            pending: Arc::clone(&self.pending),
            ws_id: workspace_id.to_owned(),
        })
    }

    pub fn pending(&self, workspace_id: &str) -> usize {
        self.pending
            .lock()
            .ok()
            .and_then(|m| m.get(workspace_id).copied())
            .unwrap_or(0)
    }
}

/// Outcome of [`LspPool::evict_or_mark_recycle`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EvictOutcome {
    /// Session was idle and has been evicted and closed.
    EvictedIdle,
    /// Session was currently busy and has been marked for immediate recycle on lease release.
    MarkedBusy,
    /// No pooled session existed for this key.
    Absent,
}

struct PoolInner {
    state: LspPoolState,
    sessions: HashMap<String, Arc<LeanLspSession>>,
    /// Busy `(key, session_gen)` pairs marked for immediate eviction upon lease release
    /// (immune to startup races where `ensure_started_locked` clears `needs_recycle`).
    pending_recycle: HashSet<(String, SessionGen)>,
}

/// LRU-bounded or memory-driven (`ResourceScheduler`) async pool of warm [`LeanLspSession`]
/// instances keyed by workspace or ephemeral slot.
pub struct LspPool {
    inner: Arc<Mutex<PoolInner>>,
    /// Serializes `acquire_dynamic` planning, eviction, and `spawning_count` reservation so
    /// concurrent `T = 0` cold requests cannot all observe `spawning_count == 0` simultaneously (`P0-4`).
    admission_lock: Arc<Mutex<()>>,
    notify: Arc<Notify>,
    spawner: SessionSpawner,
    /// Optional custom PSS reader hook for deterministic tests; `None` uses single-sweep
    /// `ProcTreeSnapshot` inside `spawn_blocking` (`P2-1`).
    pss_reader: Option<PssReader>,
    memory_reader: MemoryReader,
    scheduler: Arc<StdMutex<ResourceScheduler>>,
    dynamic_mode: bool,
    spawning_count: Arc<AtomicUsize>,
}

struct SpawningCountGuard {
    count: Arc<AtomicUsize>,
    notify: Arc<Notify>,
}

impl Drop for SpawningCountGuard {
    fn drop(&mut self) {
        self.count.fetch_sub(1, Ordering::AcqRel);
        self.notify.notify_waiters();
    }
}

fn lib_root_from_relpath(rel: &str) -> String {
    let trimmed = rel.trim_start_matches("./");
    match trimmed.split_once('/') {
        Some((first, _)) if !first.is_empty() => first.to_owned(),
        _ => ".".to_owned(),
    }
}

/// Active lease on a pooled [`LeanLspSession`]. Automatically returns or recycles on drop.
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

    /// Attach an RAII guard (such as `SlotLease` or `SpawningCountGuard`) that MUST only be
    /// dropped AFTER this `LspLease` finishes releasing (including on future cancellation/drop).
    pub fn attach_guard<T: Send + 'static>(&mut self, guard: T) {
        self.attached.push(Box::new(guard));
    }

    /// Explicitly release asynchronously (preferred over implicit drop cleanup).
    pub async fn release(mut self) {
        let attached = std::mem::take(&mut self.attached);
        if let Some(sess) = self.session.take() {
            release_session_async(
                &self.pool_inner,
                &self.notify,
                &self.key,
                self.session_gen,
                sess,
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
            // P1-2: Synchronously force-kill a session that needs recycling on drop/cancellation.
            if sess.needs_recycle() {
                sess.force_kill();
            }
            let inner = Arc::clone(&self.pool_inner);
            let notify = Arc::clone(&self.notify);
            let key = std::mem::take(&mut self.key);
            let gen_tok = self.session_gen;
            if let Ok(handle) = tokio::runtime::Handle::try_current() {
                handle.spawn(async move {
                    release_session_async(&inner, &notify, &key, gen_tok, sess).await;
                    drop(attached);
                });
            } else {
                sess.force_kill();
                drop(attached);
            }
        } else {
            drop(attached);
        }
    }
}

async fn release_session_async(
    pool_inner: &Arc<Mutex<PoolInner>>,
    notify: &Arc<Notify>,
    key: &str,
    session_gen: SessionGen,
    sess: Arc<LeanLspSession>,
) {
    let to_close = {
        let mut guard = pool_inner.lock().await;
        let deferred = guard.pending_recycle.remove(&(key.to_owned(), session_gen));
        let recycle = deferred || sess.needs_recycle() || !sess.is_alive();
        let was_current = guard
            .state
            .release(key, session_gen, monotonic_ms(), recycle);
        if !was_current || recycle {
            if was_current {
                guard.sessions.remove(key);
            }
            Some(sess)
        } else {
            None
        }
    };
    // P1-2: Close `to_close` BEFORE waking waiters on this key!
    if let Some(s) = to_close {
        s.close().await;
    }
    notify.notify_waiters();
}

async fn release_session_preserving_lru_async(
    pool_inner: &Arc<Mutex<PoolInner>>,
    notify: &Arc<Notify>,
    key: &str,
    session_gen: SessionGen,
    sess: Arc<LeanLspSession>,
) {
    let to_close = {
        let mut guard = pool_inner.lock().await;
        let deferred = guard.pending_recycle.remove(&(key.to_owned(), session_gen));
        let recycle = deferred || sess.needs_recycle() || !sess.is_alive();
        let was_current = guard
            .state
            .release_preserving_lru(key, session_gen, recycle);
        if !was_current || recycle {
            if was_current {
                guard.sessions.remove(key);
            }
            Some(sess)
        } else {
            None
        }
    };
    if let Some(s) = to_close {
        s.close().await;
    }
    notify.notify_waiters();
}

impl LspPool {
    pub fn new(
        max_sessions: usize,
        spawner: SessionSpawner,
        pss_reader: Option<PssReader>,
    ) -> Self {
        Self::new_with_scheduler(
            max_sessions,
            spawner,
            pss_reader,
            Arc::new(|| read_effective_memory_bytes(None)),
            Arc::new(StdMutex::new(ResourceScheduler::new(16 * GIB))),
            false,
        )
    }

    pub fn new_with_scheduler(
        max_sessions: usize,
        spawner: SessionSpawner,
        pss_reader: Option<PssReader>,
        memory_reader: MemoryReader,
        scheduler: Arc<StdMutex<ResourceScheduler>>,
        dynamic_mode: bool,
    ) -> Self {
        let state_cap = if dynamic_mode {
            usize::MAX / 2
        } else {
            max_sessions
        };
        Self {
            inner: Arc::new(Mutex::new(PoolInner {
                state: LspPoolState::new(state_cap),
                sessions: HashMap::new(),
                pending_recycle: HashSet::new(),
            })),
            admission_lock: Arc::new(Mutex::new(())),
            notify: Arc::new(Notify::new()),
            spawner,
            pss_reader,
            memory_reader,
            scheduler,
            dynamic_mode,
            spawning_count: Arc::new(AtomicUsize::new(0)),
        }
    }

    /// Snapshot current `last_used_ms` and `lru_seq` for `key` (for diagnostics/tests).
    pub async fn entry_lru_snapshot(&self, key: &str) -> Option<(u64, u64)> {
        let guard = self.inner.lock().await;
        guard.state.entry(key).map(|e| (e.last_used_ms, e.lru_seq))
    }

    /// Current in-flight cold spawn/open reservation count (for diagnostics/tests).
    pub fn spawning_count(&self) -> usize {
        self.spawning_count.load(Ordering::Acquire)
    }

    pub const fn is_dynamic_mode(&self) -> bool {
        self.dynamic_mode
    }

    pub fn notified(&self) -> tokio::sync::futures::Notified<'_> {
        self.notify.notified()
    }

    pub async fn acquire(&self, key: &str, timeout: Duration) -> Result<LspLease, ApiError> {
        self.acquire_for_target(key, None, None, timeout).await
    }

    pub async fn acquire_for_target(
        &self,
        key: &str,
        target_project: Option<&str>,
        target_rel: Option<&str>,
        timeout: Duration,
    ) -> Result<LspLease, ApiError> {
        if !self.dynamic_mode {
            return self.acquire_fixed(key, timeout).await;
        }
        self.acquire_dynamic(key, target_project, target_rel, timeout)
            .await
    }

    async fn acquire_fixed(&self, key: &str, timeout: Duration) -> Result<LspLease, ApiError> {
        let deadline = Instant::now() + timeout;
        let (session_gen, reuse_sess, evicted_sess) = loop {
            // P1-1: Pin & enable `notified` BEFORE acquiring `self.inner` to prevent lost wakeups!
            let notified = self.notify.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();

            let decision = {
                let mut guard = self.inner.lock().await;
                let action = guard.state.acquire_decision(key, monotonic_ms());
                match action {
                    AcquireAction::ReuseWarm { session_gen } => {
                        let existing = guard.sessions.get(key).cloned();
                        if let Some(sess) = existing
                            && sess.is_alive()
                            && !sess.needs_recycle()
                        {
                            Ok((session_gen, Some(sess), None))
                        } else {
                            let stale = guard.sessions.remove(key);
                            Ok((session_gen, None, stale))
                        }
                    }
                    AcquireAction::SpawnNew {
                        session_gen,
                        evict_victim,
                    } => {
                        let victim =
                            evict_victim.and_then(|(vkey, _)| guard.sessions.remove(&vkey));
                        Ok((session_gen, None, victim))
                    }
                    AcquireAction::WaitBusy => Err(()),
                }
            };
            match decision {
                Ok(triple) => break triple,
                Err(()) => {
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
                }
            }
        };

        if let Some(victim) = evicted_sess {
            victim.close().await;
        }

        self.finish_acquire(key, session_gen, reuse_sess, None)
            .await
    }

    async fn acquire_dynamic(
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
            // P1-1: Pin & enable `notified` BEFORE acquiring `admission_lock` / `inner`!
            let notified = self.notify.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();

            enum StepOutcome {
                Acquired(
                    SessionGen,
                    Option<Arc<LeanLspSession>>,
                    Option<SpawningCountGuard>,
                ),
                CloseStaleAndRetry(Arc<LeanLspSession>),
                WaitBusy,
                WaitMemory,
                RetryNow,
            }

            // P0-4: Serialize dynamic admission planning + eviction + `spawning_count` increment
            // under `admission_lock` so concurrent `T = 0` cold requests cannot all observe
            // `spawning_count == 0` simultaneously and thundering-herd OOM the host!
            let step = {
                let _admit = self.admission_lock.lock().await;

                enum FastCheck {
                    Wait,
                    Reuse(SessionGen, Arc<LeanLspSession>),
                    NeedPlanForWarmDoc(String),
                    CloseStale(Arc<LeanLspSession>),
                    NeedPlanForSpawn,
                }

                let fast = {
                    let mut guard = self.inner.lock().await;
                    if let Some(entry) = guard.state.entry(key) {
                        if entry.busy {
                            FastCheck::Wait
                        } else if let Some(sess) = guard.sessions.get(key).cloned() {
                            if sess.is_alive() && !sess.needs_recycle() {
                                let doc_already_open = match target_rel {
                                    None => true,
                                    Some(rel) => sess
                                        .cached_open_doc_snapshots()
                                        .iter()
                                        .any(|(_, r, ..)| r == rel),
                                };
                                if doc_already_open {
                                    if let AcquireAction::ReuseWarm { session_gen } =
                                        guard.state.acquire_decision(key, monotonic_ms())
                                    {
                                        FastCheck::Reuse(session_gen, sess)
                                    } else {
                                        FastCheck::Wait
                                    }
                                } else {
                                    FastCheck::NeedPlanForWarmDoc(sess.project_name().to_owned())
                                }
                            } else {
                                guard.state.evict(key, true);
                                guard.sessions.remove(key);
                                self.notify.notify_waiters();
                                FastCheck::CloseStale(sess)
                            }
                        } else {
                            guard.state.evict(key, true);
                            FastCheck::NeedPlanForSpawn
                        }
                    } else {
                        FastCheck::NeedPlanForSpawn
                    }
                };

                match fast {
                    FastCheck::Reuse(session_gen, sess) => {
                        StepOutcome::Acquired(session_gen, Some(sess), None)
                    }
                    FastCheck::CloseStale(stale) => StepOutcome::CloseStaleAndRetry(stale),
                    FastCheck::Wait => StepOutcome::WaitBusy,
                    FastCheck::NeedPlanForWarmDoc(sess_proj) => {
                        let proj = target_project.unwrap_or(sess_proj.as_str());
                        let (workers, watchdogs) = self.collect_scheduler_metrics().await;
                        let (total_bytes, avail_bytes) = (self.memory_reader)();
                        let spawning = self.spawning_count.load(Ordering::Acquire);
                        let decision = {
                            let sched = self.scheduler.lock().unwrap_or_else(|e| e.into_inner());
                            sched.plan_acquire(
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
                                None,
                            )
                        };
                        match decision {
                            ScheduleDecision::WaitForRelease => StepOutcome::WaitMemory,
                            ScheduleDecision::AdmitWarm => {
                                let mut guard = self.inner.lock().await;
                                if let AcquireAction::ReuseWarm { session_gen } =
                                    guard.state.acquire_decision(key, monotonic_ms())
                                    && let Some(sess) = guard.sessions.get(key).cloned()
                                    && sess.is_alive()
                                    && !sess.needs_recycle()
                                {
                                    StepOutcome::Acquired(session_gen, Some(sess), None)
                                } else {
                                    StepOutcome::RetryNow
                                }
                            }
                            ScheduleDecision::AdmitSpawn {
                                close_docs,
                                evict_watchdogs,
                                ..
                            } => {
                                let filtered_watchdogs: Vec<(String, SessionGen)> = evict_watchdogs
                                    .into_iter()
                                    .filter(|(k, _)| k != key)
                                    .collect();
                                let _ = self
                                    .apply_scheduler_evictions(&close_docs, &filtered_watchdogs)
                                    .await;
                                let mut guard = self.inner.lock().await;
                                if let AcquireAction::ReuseWarm { session_gen } =
                                    guard.state.acquire_decision(key, monotonic_ms())
                                    && let Some(sess) = guard.sessions.get(key).cloned()
                                    && sess.is_alive()
                                    && !sess.needs_recycle()
                                {
                                    // P0-4: Keep spawn reservation active across cold `didOpen`!
                                    self.spawning_count.fetch_add(1, Ordering::AcqRel);
                                    let sg = SpawningCountGuard {
                                        count: Arc::clone(&self.spawning_count),
                                        notify: Arc::clone(&self.notify),
                                    };
                                    StepOutcome::Acquired(session_gen, Some(sess), Some(sg))
                                } else {
                                    StepOutcome::RetryNow
                                }
                            }
                        }
                    }
                    FastCheck::NeedPlanForSpawn => {
                        let proj = target_project.unwrap_or("");
                        let (workers, watchdogs) = self.collect_scheduler_metrics().await;
                        let (total_bytes, avail_bytes) = (self.memory_reader)();
                        let spawning = self.spawning_count.load(Ordering::Acquire);
                        let decision = {
                            let sched = self.scheduler.lock().unwrap_or_else(|e| e.into_inner());
                            sched.plan_acquire(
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
                                None,
                            )
                        };
                        match decision {
                            ScheduleDecision::WaitForRelease => StepOutcome::WaitMemory,
                            ScheduleDecision::AdmitWarm => StepOutcome::RetryNow,
                            ScheduleDecision::AdmitSpawn {
                                close_docs,
                                evict_watchdogs,
                                ..
                            } => {
                                let _ = self
                                    .apply_scheduler_evictions(&close_docs, &evict_watchdogs)
                                    .await;
                                let mut guard = self.inner.lock().await;
                                match guard.state.acquire_decision(key, monotonic_ms()) {
                                    AcquireAction::SpawnNew {
                                        session_gen,
                                        evict_victim,
                                    } => {
                                        let victim = evict_victim
                                            .and_then(|(vkey, _)| guard.sessions.remove(&vkey));
                                        drop(guard);
                                        if let Some(v) = victim {
                                            v.close().await;
                                        }
                                        self.spawning_count.fetch_add(1, Ordering::AcqRel);
                                        let sg = SpawningCountGuard {
                                            count: Arc::clone(&self.spawning_count),
                                            notify: Arc::clone(&self.notify),
                                        };
                                        StepOutcome::Acquired(session_gen, None, Some(sg))
                                    }
                                    AcquireAction::ReuseWarm { session_gen } => {
                                        if let Some(sess) = guard.sessions.get(key).cloned()
                                            && sess.is_alive()
                                            && !sess.needs_recycle()
                                        {
                                            StepOutcome::Acquired(session_gen, Some(sess), None)
                                        } else {
                                            let stale = guard.sessions.remove(key);
                                            drop(guard);
                                            if let Some(v) = stale {
                                                v.close().await;
                                            }
                                            self.spawning_count.fetch_add(1, Ordering::AcqRel);
                                            let sg = SpawningCountGuard {
                                                count: Arc::clone(&self.spawning_count),
                                                notify: Arc::clone(&self.notify),
                                            };
                                            StepOutcome::Acquired(session_gen, None, Some(sg))
                                        }
                                    }
                                    AcquireAction::WaitBusy => StepOutcome::RetryNow,
                                }
                            }
                        }
                    }
                }
            };

            match step {
                StepOutcome::Acquired(session_gen, reuse_sess, sg) => {
                    break (session_gen, reuse_sess, sg);
                }
                StepOutcome::CloseStaleAndRetry(stale) => {
                    stale.close().await;
                    continue;
                }
                StepOutcome::RetryNow => continue,
                StepOutcome::WaitBusy => {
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
                }
                StepOutcome::WaitMemory => {
                    let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
                        return Err(ApiError::server_error(
                            503,
                            "lsp_pool_busy",
                            true,
                            format!("LSP pool memory pressure waiting for {key:?}"),
                        ));
                    };
                    if tokio::time::timeout(rem, &mut notified).await.is_err() {
                        return Err(ApiError::server_error(
                            503,
                            "lsp_pool_busy",
                            true,
                            format!("LSP pool memory pressure waiting for {key:?}"),
                        ));
                    }
                }
            }
        };

        self.finish_acquire(key, session_gen, reuse_sess, spawn_guard)
            .await
    }

    async fn finish_acquire(
        &self,
        key: &str,
        session_gen: SessionGen,
        reuse_sess: Option<Arc<LeanLspSession>>,
        spawn_guard: Option<SpawningCountGuard>,
    ) -> Result<LspLease, ApiError> {
        let session = if let Some(warm) = reuse_sess {
            warm
        } else {
            let spawned = match (self.spawner)(key, session_gen) {
                Ok(s) => s,
                Err(e) => {
                    let mut guard = self.inner.lock().await;
                    guard.pending_recycle.remove(&(key.to_owned(), session_gen));
                    guard.state.release(key, session_gen, monotonic_ms(), true);
                    self.notify.notify_waiters();
                    return Err(e);
                }
            };
            // P1-6: Insert `spawned` into `guard.sessions` BEFORE awaiting `spawned.start()`
            // so concurrent `notify_if_warm` and `close_docs_in_session` calls during cold
            // startup are captured in `pending_watched` instead of silently dropped!
            {
                let mut guard = self.inner.lock().await;
                if guard.state.is_current_gen(key, session_gen) {
                    guard.sessions.insert(key.to_owned(), Arc::clone(&spawned));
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
                if guard.state.is_current_gen(key, session_gen) {
                    guard.sessions.remove(key);
                    guard.state.release(key, session_gen, monotonic_ms(), true);
                }
                drop(guard);
                spawned.close().await;
                self.notify.notify_waiters();
                return Err(e);
            }
            let mut guard = self.inner.lock().await;
            if guard.state.is_current_gen(key, session_gen) {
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

    /// Collect live [`WorkerMetrics`] and [`WatchdogMetrics`] across all pooled sessions,
    /// refreshing per-`FileWorker` PSS via a single `spawn_blocking` `/proc` tree snapshot
    /// (`P2-1`) and feeding observed samples (including `lean --worker` children fallback for
    /// standard upstream Lean 4, `P0-4`) into [`ResourceScheduler::observe_worker_pss`].
    pub async fn collect_scheduler_metrics(&self) -> (Vec<WorkerMetrics>, Vec<WatchdogMetrics>) {
        type OpenDocSnap = (String, String, u64, u64, u64, bool);
        type SessionMetricsSnap = (
            String,
            SessionGen,
            bool,
            u64,
            Option<u32>,
            String,
            Vec<OpenDocSnap>,
        );
        type ProcSample = (BTreeMap<String, u64>, Vec<u64>, u64);

        let snap: Vec<SessionMetricsSnap> = {
            let guard = self.inner.lock().await;
            guard
                .sessions
                .iter()
                .filter_map(|(k, s)| {
                    let e = guard.state.entry(k)?;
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

        let pids_needed: Vec<u32> = snap
            .iter()
            .filter(|(_, _, _, _, _, _, docs)| !docs.is_empty())
            .filter_map(|(_, _, _, _, pid, _, _)| *pid)
            .collect();
        let custom_pss = self.pss_reader.clone();

        // P2-1 & P0-4: Build `/proc` `ppid -> children` map ONCE per sweep inside `spawn_blocking`.
        let proc_samples: HashMap<u32, ProcSample> = if pids_needed.is_empty() {
            HashMap::new()
        } else {
            tokio::task::spawn_blocking(move || {
                let tree = ProcTreeSnapshot::capture();
                let mut out = HashMap::with_capacity(pids_needed.len());
                for pid in pids_needed {
                    let by_uri = tree.file_worker_pss_by_uri(pid);
                    let worker_children = if by_uri.is_empty() {
                        tree.lean_worker_children_pss(pid)
                    } else {
                        Vec::new()
                    };
                    let tree_pss = if by_uri.is_empty() && worker_children.is_empty() {
                        match &custom_pss {
                            Some(reader) => reader(pid),
                            None => tree.process_tree_pss_bytes(pid),
                        }
                    } else {
                        0
                    };
                    out.insert(pid, (by_uri, worker_children, tree_pss));
                }
                out
            })
            .await
            .unwrap_or_default()
        };

        let mut workers = Vec::new();
        let mut watchdogs = Vec::with_capacity(snap.len());
        let mut observations: Vec<(String, String, u64)> = Vec::new();

        for (key, session_gen, busy, last_used_ms, pid_opt, project, docs) in snap {
            watchdogs.push(WatchdogMetrics {
                session_key: key.clone(),
                session_gen,
                last_used_ms,
                open_doc_count: docs.len(),
                busy,
            });
            if docs.is_empty() {
                continue;
            }
            let (worker_pss_by_uri, fallback_doc_pss) = if let Some(pid) = pid_opt
                && let Some((by_uri, worker_children, tree_pss)) = proc_samples.get(&pid)
            {
                let fallback = if !by_uri.is_empty() {
                    0
                } else if !worker_children.is_empty() {
                    let total_worker_pss: u64 = worker_children
                        .iter()
                        .copied()
                        .fold(0u64, u64::saturating_add);
                    total_worker_pss / (worker_children.len().max(docs.len()) as u64).max(1)
                } else {
                    *tree_pss / (docs.len() as u64).max(1)
                };
                (by_uri.clone(), fallback)
            } else {
                (BTreeMap::new(), 0)
            };

            let doc_count = docs.len();
            for (uri, rel_path, cold_import_ms, hit_count, doc_last_used_ms, is_primary) in docs {
                let lib_root = lib_root_from_relpath(&rel_path);
                let direct_pss = worker_pss_by_uri.get(&uri).copied();
                let pss_bytes = direct_pss.unwrap_or(fallback_doc_pss);
                if let Some(real_pss) = direct_pss {
                    observations.push((project.clone(), lib_root.clone(), real_pss));
                } else if fallback_doc_pss >= MIN_OBSERVED_PSS_BYTES
                    && (doc_count == 1 || cold_import_ms > 0)
                {
                    // P0-4: Standard upstream Lean 4 passes URI via JSON-RPC stdin (not argv),
                    // so feed `fallback_doc_pss` (from `lean --worker` children or tree PSS)
                    // into the EWMA once warmed (`>= 64 MiB`).
                    observations.push((project.clone(), lib_root.clone(), fallback_doc_pss));
                }
                workers.push(WorkerMetrics {
                    session_key: key.clone(),
                    session_gen,
                    doc_uri: rel_path,
                    project: project.clone(),
                    lib_root,
                    pss_bytes,
                    cold_import_ms,
                    hit_count,
                    last_used_ms: doc_last_used_ms,
                    busy,
                    is_primary_file: is_primary,
                });
            }
        }

        if !observations.is_empty() {
            let mut sched = self.scheduler.lock().unwrap_or_else(|e| e.into_inner());
            for (proj, lib_root, pss) in observations {
                sched.observe_worker_pss(&proj, &lib_root, pss);
            }
        }

        (workers, watchdogs)
    }

    /// Execute scheduler-planned `didClose` doc evictions and stale Watchdog evictions on idle
    /// sessions without holding the pool lock across async I/O.
    /// Returns `(closed_docs_count, evicted_watchdogs_count)`.
    pub async fn apply_scheduler_evictions(
        &self,
        close_docs: &[DocVictim],
        evict_watchdogs: &[(String, SessionGen)],
    ) -> (usize, usize) {
        let mut by_session: HashMap<(String, SessionGen), Vec<String>> = HashMap::new();
        for victim in close_docs {
            by_session
                .entry((victim.session_key.clone(), victim.session_gen))
                .or_default()
                .push(victim.doc_uri.clone());
        }

        let reserved: Vec<(String, SessionGen, Arc<LeanLspSession>, Vec<String>)> =
            if by_session.is_empty() {
                Vec::new()
            } else {
                let mut guard = self.inner.lock().await;
                let mut out = Vec::new();
                for ((key, gen_tok), doc_uris) in by_session {
                    if guard.state.is_current_gen(&key, gen_tok)
                        && let Some(session_gen) = guard.state.acquire_for_maintenance(&key)
                        && let Some(sess) = guard.sessions.get(&key).cloned()
                    {
                        out.push((key, session_gen, sess, doc_uris));
                    }
                }
                out
            };

        let mut closed_count = 0usize;
        for (key, gen_tok, sess, doc_uris) in reserved {
            for doc in doc_uris {
                if sess.close_doc(&doc).await {
                    closed_count += 1;
                }
            }
            release_session_preserving_lru_async(&self.inner, &self.notify, &key, gen_tok, sess)
                .await;
        }

        let watchdogs_to_close: Vec<Arc<LeanLspSession>> = if evict_watchdogs.is_empty() {
            Vec::new()
        } else {
            let mut guard = self.inner.lock().await;
            let mut out = Vec::new();
            for (key, gen_tok) in evict_watchdogs {
                if guard.state.is_current_gen(key, *gen_tok)
                    && guard.state.evict(key, true).is_some()
                    && let Some(sess) = guard.sessions.remove(key)
                {
                    out.push(sess);
                }
            }
            if !out.is_empty() {
                self.notify.notify_waiters();
            }
            out
        };

        let evicted_count = watchdogs_to_close.len();
        for sess in watchdogs_to_close {
            sess.close().await;
        }

        (closed_count, evicted_count)
    }

    /// Return the relative paths of currently open documents in warm session `key` (empty if cold).
    pub async fn open_doc_relpaths(&self, key: &str) -> Vec<String> {
        let sess = {
            let guard = self.inner.lock().await;
            guard.sessions.get(key).cloned()
        };
        match sess {
            Some(s) => s
                .cached_open_doc_snapshots()
                .into_iter()
                .map(|(_, rel, ..)| rel)
                .collect(),
            None => Vec::new(),
        }
    }

    /// Selectively close ONLY `rel_paths` via `textDocument/didClose` in warm session `key`,
    /// leaving unrelated open `FileWorker`s untouched.
    pub async fn close_docs_in_session(&self, key: &str, rel_paths: &BTreeSet<String>) -> usize {
        if rel_paths.is_empty() {
            return 0;
        }
        let deadline = Instant::now() + Duration::from_secs(5);
        let reserved = loop {
            // P1-1: Pin & enable `notified` BEFORE acquiring `self.inner`!
            let notified = self.notify.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();
            let opt = {
                let mut guard = self.inner.lock().await;
                let Some(entry) = guard.state.entry(key) else {
                    return 0;
                };
                if !entry.busy {
                    if let Some(session_gen) = guard.state.acquire_for_maintenance(key) {
                        guard.sessions.get(key).cloned().map(|s| (session_gen, s))
                    } else {
                        return 0;
                    }
                } else {
                    None
                }
            };
            if let Some(pair) = opt {
                break Some(pair);
            }
            let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
                break None;
            };
            if tokio::time::timeout(rem, &mut notified).await.is_err() {
                break None;
            }
        };

        let Some((gen_tok, sess)) = reserved else {
            let guard = self.inner.lock().await;
            if let Some(sess) = guard.sessions.get(key) {
                sess.enqueue_close_docs(rel_paths);
            }
            return 0;
        };

        let mut closed = 0usize;
        if sess.is_alive() {
            for rel in rel_paths {
                if sess.close_doc(rel).await {
                    closed += 1;
                }
            }
        }
        release_session_preserving_lru_async(&self.inner, &self.notify, key, gen_tok, sess).await;
        closed
    }

    pub async fn evict(&self, key: &str, only_if_idle: bool, force_kill: bool) -> bool {
        let removed = {
            let mut guard = self.inner.lock().await;
            if let Some(evicted_gen) = guard.state.evict(key, only_if_idle) {
                guard.pending_recycle.remove(&(key.to_owned(), evicted_gen));
                let sess = guard.sessions.remove(key);
                self.notify.notify_waiters();
                Some(sess)
            } else {
                None
            }
        };
        let Some(opt_sess) = removed else {
            return false;
        };
        if let Some(sess) = opt_sess {
            if force_kill {
                sess.force_kill();
            } else {
                sess.close().await;
            }
        }
        true
    }

    /// Evict `key` immediately if idle; if currently busy, mark its `LeanLspSession` with
    /// `needs_recycle` (and record in `pending_recycle`) so `LspLease` release/drop removes
    /// and closes it immediately instead of returning a stale-layer session to the warm pool.
    pub async fn evict_or_mark_recycle(&self, key: &str, force_kill: bool) -> EvictOutcome {
        enum Action {
            Evict(Option<Arc<LeanLspSession>>),
            MarkedBusy,
            Absent,
        }
        let action = {
            let mut guard = self.inner.lock().await;
            if let Some(evicted_gen) = guard.state.evict(key, true) {
                guard.pending_recycle.remove(&(key.to_owned(), evicted_gen));
                let sess = guard.sessions.remove(key);
                self.notify.notify_waiters();
                Action::Evict(sess)
            } else if let Some(entry_gen) = guard.state.entry(key).map(|e| e.session_gen) {
                guard.pending_recycle.insert((key.to_owned(), entry_gen));
                if let Some(sess) = guard.sessions.get(key) {
                    sess.mark_needs_recycle();
                }
                Action::MarkedBusy
            } else {
                Action::Absent
            }
        };
        match action {
            Action::Evict(opt_sess) => {
                if let Some(sess) = opt_sess {
                    if force_kill {
                        sess.force_close().await;
                    } else {
                        sess.close().await;
                    }
                }
                EvictOutcome::EvictedIdle
            }
            Action::MarkedBusy => EvictOutcome::MarkedBusy,
            Action::Absent => EvictOutcome::Absent,
        }
    }

    pub async fn evict_idle_older_than(&self, max_idle_ms: u64) -> usize {
        let victims = {
            let mut guard = self.inner.lock().await;
            let stale = guard
                .state
                .evict_idle_older_than(monotonic_ms(), max_idle_ms);
            let mut out = Vec::with_capacity(stale.len());
            for (k, gen_tok) in stale {
                guard.pending_recycle.remove(&(k.clone(), gen_tok));
                if let Some(s) = guard.sessions.remove(&k) {
                    out.push(s);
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
        let (key, pss, sess) = {
            let mut guard = self.inner.lock().await;
            let (k, gen_tok, pss) = guard.state.evict_largest_idle()?;
            guard.pending_recycle.remove(&(k.clone(), gen_tok));
            let sess = guard.sessions.remove(&k);
            self.notify.notify_waiters();
            (k, pss, sess)
        };
        if let Some(s) = sess {
            s.close().await;
        }
        Some((key, pss))
    }

    /// P1-3: Inspect `cached_open_doc_snapshots()` first and ONLY reserve idle sessions that
    /// actually have an open document older than `max_idle_ms`, preserving `last_used_ms` and
    /// `lru_seq` on release so idle Watchdogs properly age out at `lsp_idle_ttl_s`.
    pub async fn close_idle_files_older_than(&self, max_idle_ms: u64) -> usize {
        let now = monotonic_ms();
        let reserved: Vec<(String, SessionGen, Arc<LeanLspSession>)> = {
            let mut guard = self.inner.lock().await;
            let candidate_keys: Vec<String> = guard
                .sessions
                .iter()
                .filter(|(k, sess)| {
                    guard.state.entry(k).is_some_and(|e| !e.busy)
                        && sess.cached_open_doc_snapshots().iter().any(
                            |(_, _, _, _, doc_last_ms, _)| {
                                now.saturating_sub(*doc_last_ms) >= max_idle_ms
                            },
                        )
                })
                .map(|(k, _)| k.clone())
                .collect();
            let mut out = Vec::with_capacity(candidate_keys.len());
            for k in candidate_keys {
                if let Some(session_gen) = guard.state.acquire_for_maintenance(&k)
                    && let Some(sess) = guard.sessions.get(&k).cloned()
                {
                    out.push((k, session_gen, sess));
                }
            }
            out
        };
        let mut total = 0;
        for (key, gen_tok, sess) in reserved {
            total += sess.close_idle_files(max_idle_ms).await;
            release_session_preserving_lru_async(&self.inner, &self.notify, &key, gen_tok, sess)
                .await;
        }
        total
    }

    pub async fn close_all_idle_files(&self) -> usize {
        let reserved = self.reserve_all_idle_sessions_for_maintenance().await;
        let mut total = 0;
        for (key, gen_tok, sess) in reserved {
            total += sess.close_all_files().await;
            release_session_preserving_lru_async(&self.inner, &self.notify, &key, gen_tok, sess)
                .await;
        }
        total
    }

    async fn reserve_all_idle_sessions_for_maintenance(
        &self,
    ) -> Vec<(String, SessionGen, Arc<LeanLspSession>)> {
        let mut guard = self.inner.lock().await;
        let idle_keys: Vec<String> = guard
            .sessions
            .iter()
            .filter(|(k, sess)| {
                guard.state.entry(k).is_some_and(|e| !e.busy)
                    && !sess.cached_open_doc_snapshots().is_empty()
            })
            .map(|(k, _)| k.clone())
            .collect();
        let mut out = Vec::new();
        for k in idle_keys {
            if let Some(session_gen) = guard.state.acquire_for_maintenance(&k)
                && let Some(sess) = guard.sessions.get(&k).cloned()
            {
                out.push((k, session_gen, sess));
            }
        }
        out
    }

    /// Notify a warm LSP session about watched-file changes without killing its PID.
    ///
    /// P0-5: If the session is busy and cannot be acquired within the wait window, pending events
    /// are enqueued into the session's `pending_watched` queue (drained at the top of the next
    /// `ensure_open_locked`) so invalidations are NEVER silently dropped!
    pub async fn notify_if_warm(
        &self,
        key: &str,
        changes: &[(RelPath, u32)],
        close_open_files: bool,
    ) -> bool {
        self.notify_if_warm_timeout(key, changes, close_open_files, Duration::from_secs(5))
            .await
    }

    pub async fn notify_if_warm_timeout(
        &self,
        key: &str,
        changes: &[(RelPath, u32)],
        close_open_files: bool,
        wait: Duration,
    ) -> bool {
        let deadline = Instant::now() + wait;
        let reserved = loop {
            // P1-1: Pin & enable `notified` BEFORE acquiring `self.inner`!
            let notified = self.notify.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();
            let opt = {
                let mut guard = self.inner.lock().await;
                let Some(entry) = guard.state.entry(key) else {
                    return false;
                };
                if !entry.busy {
                    if let Some(session_gen) = guard.state.acquire_for_maintenance(key) {
                        guard.sessions.get(key).cloned().map(|s| (session_gen, s))
                    } else {
                        return false;
                    }
                } else {
                    None
                }
            };
            if let Some(pair) = opt {
                break Some(pair);
            }
            let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
                break None;
            };
            if tokio::time::timeout(rem, &mut notified).await.is_err() {
                break None;
            }
        };

        let Some((gen_tok, sess)) = reserved else {
            // Timed out waiting on a busy session: enqueue into pending_watched so invalidations
            // are guaranteed to be applied before the next elaboration!
            let guard = self.inner.lock().await;
            if let Some(sess) = guard.sessions.get(key) {
                sess.enqueue_watched_files(changes, close_open_files);
                return true;
            }
            return false;
        };

        if sess.is_alive() {
            sess.notify_watched_files(changes, close_open_files).await;
        }
        release_session_preserving_lru_async(&self.inner, &self.notify, key, gen_tok, sess).await;
        true
    }

    pub async fn has_session(&self, key: &str) -> bool {
        let guard = self.inner.lock().await;
        guard.sessions.contains_key(key)
    }

    pub async fn evict_all(&self) {
        let items: Vec<(bool, Arc<LeanLspSession>)> = {
            let mut guard = self.inner.lock().await;
            let keys: Vec<String> = guard.sessions.keys().cloned().collect();
            let mut out = Vec::with_capacity(keys.len());
            for k in keys {
                let busy = guard.state.entry(&k).is_some_and(|e| e.busy);
                guard.state.evict(&k, false);
                if let Some(s) = guard.sessions.remove(&k) {
                    out.push((busy, s));
                }
            }
            guard.pending_recycle.clear();
            self.notify.notify_waiters();
            out
        };
        for (was_busy, s) in items {
            if was_busy {
                s.force_kill();
            } else {
                s.close().await;
            }
        }
    }

    /// Refresh PSS measurements into `LspPoolState` and return `(key -> pss_bytes)`.
    /// Offloads `/proc` tree sampling to `spawn_blocking` building `ppid -> children` ONCE (`P2-1`).
    pub async fn refresh_and_read_pss_map(&self) -> HashMap<String, u64> {
        let snap: Vec<(String, SessionGen, u32)> = {
            let guard = self.inner.lock().await;
            guard
                .sessions
                .iter()
                .filter_map(|(k, s)| s.pid().map(|pid| (k.clone(), s.session_gen(), pid)))
                .collect()
        };
        if snap.is_empty() {
            return HashMap::new();
        }
        let custom_pss = self.pss_reader.clone();
        let (out, updates) = tokio::task::spawn_blocking(move || {
            let tree = custom_pss.is_none().then(ProcTreeSnapshot::capture);
            let mut out = HashMap::with_capacity(snap.len());
            let mut updates = Vec::with_capacity(snap.len());
            for (k, gen_tok, pid) in snap {
                let pss = match (&custom_pss, &tree) {
                    (Some(reader), _) => reader(pid),
                    (None, Some(t)) => t.process_tree_pss_bytes(pid),
                    (None, None) => 0,
                };
                out.insert(k.clone(), pss);
                updates.push((k, gen_tok, pss));
            }
            (out, updates)
        })
        .await
        .unwrap_or_default();
        let mut guard = self.inner.lock().await;
        for (k, gen_tok, pss) in updates {
            guard.state.update_pss(&k, gen_tok, pss);
        }
        out
    }

    pub async fn idle_sessions_by_pss_desc(&self) -> Vec<(String, u64)> {
        let _ = self.refresh_and_read_pss_map().await;
        let guard = self.inner.lock().await;
        guard.state.idle_sessions_by_pss_desc()
    }

    pub async fn stats(&self) -> (usize, usize) {
        let guard = self.inner.lock().await;
        guard.state.stats()
    }

    /// Return `(warm_lsp_sessions, busy_lsp_sessions, loaded_file_workers, idle_watchdogs)`
    /// where `loaded_file_workers` counts live sessions holding at least one open Lean
    /// document and `idle_watchdogs` counts idle 0-doc watchdogs awaiting idle TTL reap
    /// (excluding busy cold-initializing sessions).
    pub async fn session_breakdown(&self) -> (usize, usize, usize, usize) {
        let guard = self.inner.lock().await;
        let (warm, busy) = guard.state.stats();
        let mut loaded_file_workers = 0usize;
        let mut idle_watchdogs = 0usize;
        for (k, s) in &guard.sessions {
            if !s.cached_open_doc_snapshots().is_empty() {
                loaded_file_workers += 1;
            } else if guard.state.entry(k).is_some_and(|e| !e.busy) {
                idle_watchdogs += 1;
            }
        }
        (warm, busy, loaded_file_workers, idle_watchdogs)
    }
}

/// Queue wait budget for `CheckGate` acquisition so simultaneous cold-open bursts
/// (e.g. `N = 16` behind `CheckGate(4)`) do not burn their per-check execution timeout
/// while waiting in queue, while short timeouts (`< 30s`) preserve exact fast-fail budgets.
pub fn check_queue_budget(exec_timeout: Duration) -> Duration {
    if exec_timeout >= Duration::from_secs(30) {
        exec_timeout.saturating_mul(2).min(Duration::from_secs(300))
    } else {
        exec_timeout
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn check_gate_throttles_when_builds_active_and_wakes_on_release() {
        let active_builds = Arc::new(AtomicUsize::new(0));
        let build_notify = Arc::new(Notify::new());
        let gate = Arc::new(CheckGate::with_build_load(
            4,
            Arc::clone(&active_builds),
            Arc::clone(&build_notify),
        ));
        assert_eq!(gate.effective_limit(), 4);

        active_builds.store(1, Ordering::Release);
        assert_eq!(gate.effective_limit(), 2);

        active_builds.store(2, Ordering::Release);
        assert_eq!(gate.effective_limit(), 2);

        let p1 = gate
            .acquire(Instant::now() + Duration::from_secs(1))
            .await
            .expect("first permit admitted with 2 active builds");
        let p2 = gate
            .acquire(Instant::now() + Duration::from_secs(1))
            .await
            .expect("second permit admitted with 2 active builds (limit=2)");
        // Third acquire must block while active_builds == 2 (limit == 2).
        let g3 = Arc::clone(&gate);
        let waiter =
            tokio::spawn(async move { g3.acquire(Instant::now() + Duration::from_secs(2)).await });
        tokio::time::sleep(Duration::from_millis(50)).await;
        assert!(!waiter.is_finished(), "third check must wait at limit=2");

        // Dropping active_builds to 0 restores limit to 4 and wakes waiter immediately!
        active_builds.store(0, Ordering::Release);
        build_notify.notify_waiters();
        let p3 = waiter
            .await
            .unwrap()
            .expect("waiter admitted when builds complete");
        assert_eq!(gate.stats().0, 3);
        drop(p1);
        drop(p2);
        drop(p3);
        assert_eq!(gate.stats().0, 0);
    }
}
