//! Pure zero-knob memory-driven `ResourceScheduler` for Lean `FileWorker`s,
//! Watchdogs, and dynamic `lake build` thread/slot admission.

use crate::types::SessionGen;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub const MIB: u64 = 1024 * 1024;
pub const GIB: u64 = 1024 * 1024 * 1024;

/// Initial per-`(project, lib_root)` `FileWorker` PSS estimate before observations.
pub const DEFAULT_WORKER_PSS_PRIOR_BYTES: u64 = 2 * GIB;
/// Minimum clamped learned `FileWorker` PSS estimate.
pub const MIN_WORKER_PSS_BYTES: u64 = 256 * MIB;
/// Maximum clamped learned `FileWorker` PSS estimate.
pub const MAX_WORKER_PSS_BYTES: u64 = 8 * GIB;
/// Ignore transient/unwarmed PSS samples below this threshold.
pub const MIN_OBSERVED_PSS_BYTES: u64 = 64 * MIB;
/// Base safety floor (`1280 MiB = 1.25 GiB`) for hosts with `>= 2560 MiB` usable RAM.
pub const BASE_SAFETY_FLOOR_BYTES: u64 = 1280 * MIB;
/// Default idle TTL before empty Watchdog shells are reaped.
pub const DEFAULT_WATCHDOG_IDLE_TTL_MS: u64 = 180_000;

const GDSF_SCALE: u128 = 1_000_000;

/// Point-in-time host/cgroup memory snapshot passed explicitly into pure scheduler logic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct HostMemSnapshot {
    pub total_bytes: u64,
    pub avail_bytes: u64,
    pub now_ms: u64,
}

/// Metrics for a single open document's `lean --worker` (`FileWorker`) process.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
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

/// Metrics for a `lean --server` Watchdog parent process.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WatchdogMetrics {
    pub session_key: String,
    pub session_gen: SessionGen,
    pub last_used_ms: u64,
    pub open_doc_count: usize,
    pub busy: bool,
}

/// A single idle document chosen for `textDocument/didClose` eviction.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DocVictim {
    pub session_key: String,
    pub session_gen: SessionGen,
    pub doc_uri: String,
    pub estimated_reclaim_bytes: u64,
}

/// Admission and eviction plan produced by [`ResourceScheduler::plan_acquire`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ScheduleDecision {
    AdmitWarm,
    AdmitSpawn {
        close_docs: Vec<DocVictim>,
        evict_watchdogs: Vec<(String, SessionGen)>,
        planned_reclaim_bytes: u64,
    },
    WaitForRelease,
}

/// Build admission and idle worker shedding plan produced by [`ResourceScheduler::plan_build_admission`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum BuildAdmission {
    Admit {
        lean_threads: usize,
        close_docs: Vec<DocVictim>,
        evict_watchdogs: Vec<(String, SessionGen)>,
    },
    Wait,
}

/// Compute the hard memory safety floor for a host with `boot_usable_bytes`.
///
/// Equals `max(1280 MiB, boot_usable_bytes * 8 / 100)`, clamped to
/// `min(floor, boot_usable_bytes / 2)` when `boot_usable_bytes < 2560 MiB`.
pub fn safety_floor_bytes(boot_usable_bytes: u64) -> u64 {
    let pct = ((boot_usable_bytes as u128).saturating_mul(8) / 100) as u64;
    let floor = BASE_SAFETY_FLOOR_BYTES.max(pct);
    if boot_usable_bytes < 2 * BASE_SAFETY_FLOOR_BYTES {
        floor.min(boot_usable_bytes / 2)
    } else {
        floor
    }
}

/// Deterministic integer GDSF (Greedy-Dual-Size-Frequency) utility score.
///
/// Higher score means higher value (keep longer); lower score means evict first.
/// Proportional to:
/// `cold_import_ms.max(100) * (100 + 100 * ilog2(hit_count.max(1))) / (pss_mb.max(64) * (100 + idle_ms / 1000))`
pub fn gdsf_score_scaled(worker: &WorkerMetrics, now_ms: u64) -> u128 {
    let cold_ms = worker.cold_import_ms.max(100) as u128;
    let freq_factor = 100u128 + 100u128 * (worker.hit_count.max(1).ilog2() as u128);
    let pss_mb = (worker.pss_bytes / MIB).max(64) as u128;
    let idle_ms = now_ms.saturating_sub(worker.last_used_ms);
    let idle_factor = 100u128 + (idle_ms / 1000) as u128;

    let numerator = cold_ms
        .saturating_mul(freq_factor)
        .saturating_mul(GDSF_SCALE);
    let denominator = pss_mb.saturating_mul(idle_factor).max(1);
    numerator / denominator
}

/// Dynamic `LEAN_NUM_THREADS` planner for `lake build`.
///
/// Gives a solo build on 8 CPUs `6..=8` threads (depending on busy LSP workers),
/// splits cleanly across concurrent builds, and preserves a minimum of `2` threads
/// when `effective_cpus >= 2` (or `1` when `effective_cpus <= 1`).
pub fn plan_build_threads(
    effective_cpus: usize,
    active_builds: usize,
    busy_lsp_workers: usize,
) -> usize {
    let cpus = effective_cpus.max(1);
    if cpus == 1 {
        return 1;
    }
    let available = cpus.saturating_sub(busy_lsp_workers).clamp(2, cpus);
    let share = available / active_builds.saturating_add(1);
    share.max(2).min(cpus)
}

/// Pure memory-driven scheduler learning per-`(project, lib_root)` `FileWorker` PSS EWMA
/// and driving `didClose` eviction and dynamic build admission.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResourceScheduler {
    boot_usable_bytes: u64,
    watchdog_idle_ttl_ms: u64,
    est_worker_pss_bytes: BTreeMap<String, BTreeMap<String, u64>>,
}

impl ResourceScheduler {
    pub fn new(boot_usable_bytes: u64) -> Self {
        Self {
            boot_usable_bytes,
            watchdog_idle_ttl_ms: DEFAULT_WATCHDOG_IDLE_TTL_MS,
            est_worker_pss_bytes: BTreeMap::new(),
        }
    }

    pub fn with_watchdog_idle_ttl_ms(mut self, ttl_ms: u64) -> Self {
        self.watchdog_idle_ttl_ms = ttl_ms;
        self
    }

    pub fn boot_usable_bytes(&self) -> u64 {
        self.boot_usable_bytes
    }

    pub fn watchdog_idle_ttl_ms(&self) -> u64 {
        self.watchdog_idle_ttl_ms
    }

    pub fn safety_floor_bytes(&self) -> u64 {
        safety_floor_bytes(self.boot_usable_bytes)
    }

    pub fn est_worker_pss(&self, project: &str, lib_root: &str) -> u64 {
        self.est_worker_pss_bytes
            .get(project)
            .and_then(|libs| libs.get(lib_root))
            .copied()
            .unwrap_or(DEFAULT_WORKER_PSS_PRIOR_BYTES)
    }

    /// Return the maximum learned `FileWorker` PSS estimate across all `lib_root`s for
    /// `project`, falling back to `DEFAULT_WORKER_PSS_PRIOR_BYTES` if unobserved.
    pub fn max_est_worker_pss_for_project(&self, project: &str) -> u64 {
        self.est_worker_pss_bytes
            .get(project)
            .and_then(|libs| libs.values().copied().max())
            .unwrap_or(DEFAULT_WORKER_PSS_PRIOR_BYTES)
    }

    /// Return the estimated build PSS for `project`, inheriting the maximum learned worker PSS
    /// across all observed layers when `project` is a freshly promoted layer with no direct
    /// observations yet.
    pub fn est_build_pss_for_project(&self, project: &str) -> u64 {
        self.est_worker_pss_bytes
            .get(project)
            .and_then(|libs| libs.values().copied().max())
            .or_else(|| {
                self.est_worker_pss_bytes
                    .values()
                    .flat_map(|libs| libs.values().copied())
                    .max()
            })
            .unwrap_or(DEFAULT_WORKER_PSS_PRIOR_BYTES)
    }

    /// Update the integer EWMA (`(ewma * 3 + pss) / 4`, clamped to `[256 MiB, 8 GiB]`)
    /// when `pss_bytes >= 64 MiB`.
    pub fn observe_worker_pss(&mut self, project: &str, lib_root: &str, pss_bytes: u64) {
        if pss_bytes < MIN_OBSERVED_PSS_BYTES {
            return;
        }
        let current = self.est_worker_pss(project, lib_root);
        let updated = (((current as u128)
            .saturating_mul(3)
            .saturating_add(pss_bytes as u128))
            / 4) as u64;
        let clamped = updated.clamp(MIN_WORKER_PSS_BYTES, MAX_WORKER_PSS_BYTES);
        self.est_worker_pss_bytes
            .entry(project.to_owned())
            .or_default()
            .insert(lib_root.to_owned(), clamped);
    }

    pub fn gdsf_score_scaled(worker: &WorkerMetrics, now_ms: u64) -> u128 {
        gdsf_score_scaled(worker, now_ms)
    }

    pub fn plan_build_threads(
        effective_cpus: usize,
        active_builds: usize,
        busy_lsp_workers: usize,
    ) -> usize {
        plan_build_threads(effective_cpus, active_builds, busy_lsp_workers)
    }

    fn worker_reclaim_estimate(&self, worker: &WorkerMetrics) -> u64 {
        if worker.pss_bytes > 0 {
            worker.pss_bytes
        } else {
            self.est_worker_pss(&worker.project, &worker.lib_root)
        }
    }

    /// Rank idle `FileWorker`s strictly in two tiers:
    /// - Tier 0: secondary open files (`!is_primary_file`)
    /// - Tier 1: primary open files (`is_primary_file`)
    ///
    /// Within each tier: ascending GDSF utility score with deterministic tie-breakers.
    fn rank_idle_workers<'a>(
        &self,
        workers: &'a [WorkerMetrics],
        now_ms: u64,
    ) -> Vec<&'a WorkerMetrics> {
        let mut idle: Vec<&WorkerMetrics> = workers.iter().filter(|w| !w.busy).collect();
        idle.sort_by(|a, b| {
            let tier_a = u8::from(a.is_primary_file);
            let tier_b = u8::from(b.is_primary_file);
            tier_a
                .cmp(&tier_b)
                .then_with(|| gdsf_score_scaled(a, now_ms).cmp(&gdsf_score_scaled(b, now_ms)))
                .then_with(|| a.last_used_ms.cmp(&b.last_used_ms))
                .then_with(|| a.session_key.cmp(&b.session_key))
                .then_with(|| a.doc_uri.cmp(&b.doc_uri))
                .then_with(|| a.session_gen.cmp(&b.session_gen))
        });
        idle
    }

    /// Collect idle watchdogs that have 0 remaining open documents after `close_docs`
    /// and have been idle for at least `watchdog_idle_ttl_ms`.
    fn collect_stale_watchdogs(
        &self,
        watchdogs: &[WatchdogMetrics],
        close_docs: &[DocVictim],
        now_ms: u64,
    ) -> Vec<(String, SessionGen)> {
        let mut closed_per_watchdog: BTreeMap<(&str, SessionGen), usize> = BTreeMap::new();
        for victim in close_docs {
            *closed_per_watchdog
                .entry((victim.session_key.as_str(), victim.session_gen))
                .or_insert(0) += 1;
        }

        let mut stale: Vec<&WatchdogMetrics> = watchdogs
            .iter()
            .filter(|wd| {
                if wd.busy {
                    return false;
                }
                let closed = closed_per_watchdog
                    .get(&(wd.session_key.as_str(), wd.session_gen))
                    .copied()
                    .unwrap_or(0);
                let remaining_docs = wd.open_doc_count.saturating_sub(closed);
                remaining_docs == 0
                    && now_ms.saturating_sub(wd.last_used_ms) >= self.watchdog_idle_ttl_ms
            })
            .collect();

        stale.sort_by(|a, b| {
            a.last_used_ms
                .cmp(&b.last_used_ms)
                .then_with(|| a.session_key.cmp(&b.session_key))
                .then_with(|| a.session_gen.cmp(&b.session_gen))
        });

        stale
            .into_iter()
            .map(|wd| (wd.session_key.clone(), wd.session_gen))
            .collect()
    }

    /// Decide whether a check/goal request can reuse a warm `FileWorker`, spawn a new
    /// `FileWorker` (optionally closing idle `FileWorker`s via `didClose`), or must wait.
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
        hard_worker_cap: Option<usize>,
    ) -> ScheduleDecision {
        if target_already_open_idle {
            return ScheduleDecision::AdmitWarm;
        }

        // Deadlock-free progress guarantee when no workers are running or spawning.
        if workers.is_empty() && spawning_count == 0 {
            return ScheduleDecision::AdmitSpawn {
                close_docs: Vec::new(),
                evict_watchdogs: Vec::new(),
                planned_reclaim_bytes: 0,
            };
        }

        let required_bytes = self.est_worker_pss(target_project, target_lib_root);
        let cold_busy_workers = workers
            .iter()
            .filter(|w| w.busy && w.cold_import_ms == 0)
            .count();
        let cold_busy_reserve: u64 = workers
            .iter()
            .filter(|w| w.busy && w.cold_import_ms == 0)
            .map(|w| {
                self.est_worker_pss(&w.project, &w.lib_root)
                    .saturating_sub(w.pss_bytes)
            })
            .fold(0u64, u64::saturating_add);
        let extra_spawning = spawning_count.saturating_sub(cold_busy_workers);
        let inflight_bytes = (extra_spawning as u64)
            .saturating_mul(required_bytes)
            .saturating_add(cold_busy_reserve);
        let effective_avail = mem.avail_bytes.saturating_sub(inflight_bytes);
        let floor = self.safety_floor_bytes();
        let mem_target = required_bytes.saturating_add(floor);

        let cap_satisfied = |closed: usize| -> bool {
            hard_worker_cap.is_none_or(|cap| {
                workers
                    .len()
                    .saturating_sub(closed)
                    .saturating_add(spawning_count)
                    < cap
            })
        };

        if effective_avail >= mem_target && cap_satisfied(0) {
            let evict_watchdogs = self.collect_stale_watchdogs(watchdogs, &[], mem.now_ms);
            return ScheduleDecision::AdmitSpawn {
                close_docs: Vec::new(),
                evict_watchdogs,
                planned_reclaim_bytes: 0,
            };
        }

        let ranked_idle = self.rank_idle_workers(workers, mem.now_ms);
        let mut close_docs = Vec::new();
        let mut reclaimed: u64 = 0;

        for worker in ranked_idle {
            if effective_avail.saturating_add(reclaimed) >= mem_target
                && cap_satisfied(close_docs.len())
            {
                break;
            }
            let est_reclaim = self.worker_reclaim_estimate(worker);
            reclaimed = reclaimed.saturating_add(est_reclaim);
            close_docs.push(DocVictim {
                session_key: worker.session_key.clone(),
                session_gen: worker.session_gen,
                doc_uri: worker.doc_uri.clone(),
                estimated_reclaim_bytes: est_reclaim,
            });
        }

        if effective_avail.saturating_add(reclaimed) >= mem_target
            && cap_satisfied(close_docs.len())
        {
            let evict_watchdogs = self.collect_stale_watchdogs(watchdogs, &close_docs, mem.now_ms);
            ScheduleDecision::AdmitSpawn {
                close_docs,
                evict_watchdogs,
                planned_reclaim_bytes: reclaimed,
            }
        } else {
            ScheduleDecision::WaitForRelease
        }
    }

    /// Decide whether a `lake build` can be admitted now, how many `LEAN_NUM_THREADS`
    /// it should receive, and which idle `FileWorker`s to close beforehand.
    #[allow(clippy::too_many_arguments)]
    pub fn plan_build_admission(
        &self,
        mem: HostMemSnapshot,
        effective_cpus: usize,
        active_builds: usize,
        explicit_build_slots: Option<usize>,
        est_build_pss_bytes: u64,
        workers: &[WorkerMetrics],
        watchdogs: &[WatchdogMetrics],
    ) -> BuildAdmission {
        let max_slots = explicit_build_slots.unwrap_or_else(|| (effective_cpus / 4).clamp(1, 4));
        if active_builds >= max_slots {
            return BuildAdmission::Wait;
        }

        let floor = self.safety_floor_bytes();
        let mem_target = est_build_pss_bytes.saturating_add(floor);
        let busy_lsp_workers = workers.iter().filter(|w| w.busy).count();
        let lean_threads = plan_build_threads(effective_cpus, active_builds, busy_lsp_workers);

        let mut close_docs = Vec::new();
        let mut reclaimed: u64 = 0;

        if mem.avail_bytes < mem_target {
            for worker in self.rank_idle_workers(workers, mem.now_ms) {
                if mem.avail_bytes.saturating_add(reclaimed) >= mem_target {
                    break;
                }
                let est_reclaim = self.worker_reclaim_estimate(worker);
                reclaimed = reclaimed.saturating_add(est_reclaim);
                close_docs.push(DocVictim {
                    session_key: worker.session_key.clone(),
                    session_gen: worker.session_gen,
                    doc_uri: worker.doc_uri.clone(),
                    estimated_reclaim_bytes: est_reclaim,
                });
            }
        }

        let headroom_met = mem.avail_bytes.saturating_add(reclaimed) >= mem_target;
        if active_builds == 0 || headroom_met {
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
