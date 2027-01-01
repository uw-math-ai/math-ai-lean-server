//! Pure decoupled 4-budget concurrency auto-sizing and pre-build memory shedding planner.

use serde::{Deserialize, Serialize};

const BYTES_PER_GIB: f64 = 1024.0 * 1024.0 * 1024.0;
const DEFAULT_BUILD_MEMORY_HEADROOM_MB: u64 = 3584;

/// Effective host/cgroup RAM and CPU resources passed explicitly into pure sizing logic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct HostResources {
    pub effective_ram_bytes: u64,
    pub effective_cpus: usize,
}

/// Decoupled 4-budget concurrency and memory limits derived purely from [`HostResources`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConcurrencyBudgets {
    pub max_lsp_sessions: usize,
    pub lsp_threads_per_session: usize,
    pub max_concurrent_checks: usize,
    pub ephemeral_slots_per_layer: usize,
    pub max_session_mem_mb: u64,
    pub build_slots: usize,
    pub build_lean_threads: usize,
    pub build_memory_headroom_mb: u64,
}

/// Compute RAM- and CPU-bounded concurrency budgets.
///
/// Decouples RAM-bounded warm snapshot residency (`max_lsp_sessions`, `ephemeral_slots_per_layer`)
/// from CPU-bounded active elaboration concurrency (`max_concurrent_checks`), because idle warm
/// LSP sessions hold `0%` CPU while preserving incremental file snapshots in memory.
///
/// Guarantees by construction:
/// - `1 <= max_lsp_sessions <= 24`
/// - `max_lsp_sessions == 1` when `ram_gb < 10.0`
/// - `lsp_threads_per_session == (cpus / 4).clamp(2, 8).min(cpus)`
/// - `max_concurrent_checks <= max_lsp_sessions`
/// - `ephemeral_slots_per_layer == max_lsp_sessions` (`>= max_concurrent_checks`)
/// - `3072 <= max_session_mem_mb <= 12288`
/// - `1 <= build_slots <= 2`
/// - `1 <= build_lean_threads <= 16`
pub fn auto_size_concurrency(resources: HostResources) -> ConcurrencyBudgets {
    let ram_gb = (resources.effective_ram_bytes as f64) / BYTES_PER_GIB;
    let cpus = resources.effective_cpus.max(1);

    let lsp_threads_per_session = (cpus / 4).clamp(2, 8).min(cpus);
    let ram_sessions = (((ram_gb - 3.5).max(1.0) / 3.0).floor() as usize).max(1);
    let max_lsp_sessions = if ram_gb < 10.0 {
        1
    } else {
        ram_sessions.clamp(1, 24)
    };
    let max_concurrent_checks = (cpus / lsp_threads_per_session)
        .max(1)
        .min(max_lsp_sessions);
    let ephemeral_slots_per_layer = max_lsp_sessions;
    let max_session_mem_mb = ((ram_gb * 1024.0 * 0.45) as u64).clamp(3072, 12288);
    let build_slots = (cpus / 4).clamp(1, 2);
    let build_lean_threads = cpus.clamp(1, 16);

    ConcurrencyBudgets {
        max_lsp_sessions,
        lsp_threads_per_session,
        max_concurrent_checks,
        ephemeral_slots_per_layer,
        max_session_mem_mb,
        build_slots,
        build_lean_threads,
        build_memory_headroom_mb: DEFAULT_BUILD_MEMORY_HEADROOM_MB,
    }
}

/// Pure pre-build memory shedding plan before launching `lake build`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShedPlan {
    /// Step 1: close idle open files across idle LSP sessions to release elaboration state.
    pub close_idle_files: bool,
    /// Step 2: evict idle LSP sessions in largest-PSS-first order until headroom is met.
    pub evict_session_keys: Vec<String>,
    pub deficit_bytes: u64,
    pub estimated_reclaimed_bytes: u64,
    pub headroom_met: bool,
}

/// Plan memory shedding prior to a build given available host RAM, required headroom, and
/// `(session_key, pss_bytes)` entries for currently idle sessions.
pub fn plan_pre_build_shed(
    avail_bytes: u64,
    headroom_bytes: u64,
    idle_sessions_by_pss_desc: &[(String, u64)],
) -> ShedPlan {
    if avail_bytes >= headroom_bytes {
        return ShedPlan {
            close_idle_files: false,
            evict_session_keys: Vec::new(),
            deficit_bytes: 0,
            estimated_reclaimed_bytes: 0,
            headroom_met: true,
        };
    }

    let deficit_bytes = headroom_bytes - avail_bytes;

    // Sort defensively by descending PSS with deterministic key tie-break.
    let mut ranked: Vec<(&str, u64)> = idle_sessions_by_pss_desc
        .iter()
        .map(|(k, pss)| (k.as_str(), *pss))
        .collect();
    ranked.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(b.0)));

    let mut evict_session_keys = Vec::new();
    let mut reclaimed: u64 = 0;

    for (key, pss) in ranked {
        if reclaimed >= deficit_bytes {
            break;
        }
        evict_session_keys.push(key.to_owned());
        reclaimed = reclaimed.saturating_add(pss);
    }

    ShedPlan {
        close_idle_files: true,
        evict_session_keys,
        deficit_bytes,
        estimated_reclaimed_bytes: reclaimed,
        headroom_met: avail_bytes.saturating_add(reclaimed) >= headroom_bytes,
    }
}
