//! Health reporting, drain state transitions, watchdog memory/TTL sweeps, and graceful shutdown.

use super::{LeanEngine, STATE_DRAINING, STATE_READY, STATE_STOPPED};
use crate::host::{
    ProcTreeSnapshot, monotonic_ms, read_hostname, read_open_fd_count, read_vm_max_map_count,
};
use lean_kernel::scheduler::plan_build_threads;
use serde_json::{Value, json};
use std::sync::atomic::Ordering;
use std::time::Duration;

impl LeanEngine {
    pub fn drain(&self) -> Value {
        let _ = self.state.compare_exchange(
            STATE_READY,
            STATE_DRAINING,
            Ordering::AcqRel,
            Ordering::Acquire,
        );
        json!({ "ok": true, "state": self.state_str() })
    }

    /// Health & metrics endpoint emitting BOTH `lean-klone` canonical keys AND `lean-server` aliases.
    pub async fn health(&self) -> Value {
        let (total_bytes, avail_bytes) = (self.memory_reader)();
        let custom_pss = self.custom_pss_reader.clone();
        // P2-1: Offload `/proc` tree sampling to `spawn_blocking` building `ppid -> children` once!
        let (pss_bytes, peak_child_vmas, open_fds, vm_max_map_count) =
            tokio::task::spawn_blocking(move || {
                let self_pid = std::process::id();
                let tree = ProcTreeSnapshot::capture();
                let pss = match &custom_pss {
                    Some(reader) => reader(self_pid),
                    None => tree.process_tree_pss_bytes(self_pid),
                };
                let max_vmas = tree.process_tree_max_vmas(self_pid);
                let fds = read_open_fd_count();
                let max_map = read_vm_max_map_count();
                (pss, max_vmas, fds, max_map)
            })
            .await
            .unwrap_or((0, 0, 0, None));
        let (warm, busy, loaded_file_workers, idle_watchdogs) =
            self.lsp_pool.session_breakdown().await;
        let (in_flight, queued) = self.check_gate.stats();
        let (active_builds, queued_builds) = self.build_manager.stats();
        let (cache_entries, cache_hits, cache_misses) = self.ephemeral_manager.cache_stats();
        let ws_count = self.workspace_manager.count();
        let gib = 1024.0 * 1024.0 * 1024.0;
        let total_gb = ((total_bytes as f64 / gib) * 1000.0).round() / 1000.0;
        let avail_gb = ((avail_bytes as f64 / gib) * 1000.0).round() / 1000.0;
        let pss_gb = ((pss_bytes as f64 / gib) * 1000.0).round() / 1000.0;
        let layers = self.project_manager.list_projects();
        let st = self.state_str();
        let pool_sizing_mode = if self.lsp_pool.is_dynamic_mode() {
            "dynamic"
        } else {
            "fixed"
        };
        let reported_max_sessions = if self.lsp_pool.is_dynamic_mode() {
            Value::Null
        } else {
            json!(self.max_lsp_sessions)
        };
        let build_lean_threads = plan_build_threads(self.cpu_count, active_builds, busy);
        let safety_floor_bytes = self
            .scheduler
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .safety_floor_bytes();
        let safety_floor_gb = ((safety_floor_bytes as f64 / gib) * 1000.0).round() / 1000.0;
        let mut warnings: Vec<String> = Vec::new();
        if let Some(limit) = vm_max_map_count
            && limit < 262_144
        {
            warnings.push(format!(
                "vm.max_map_count is {limit} (< 262144); concurrent Lean 4 FileWorkers may fail mmap allocations (raise via: sudo sysctl -w vm.max_map_count=262144)"
            ));
        }

        let mut out = json!({
            "ok": st == "ready",
            "state": st,
            "host": read_hostname(),
            "cpus": self.cpu_count,
            "cpu_count": self.cpu_count,
            "uptime_s": (self.started_at.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
            "projects": layers,
            "layers": layers,
            // lean-klone canonical keys
            "workspaces": ws_count,
            "warm_lsp_sessions": warm,
            "busy_lsp_sessions": busy,
            "max_lsp_sessions": reported_max_sessions,
            "in_flight_checks": in_flight,
            "active_builds": active_builds,
            "queued_builds": queued_builds,
            "pss_gb": pss_gb,
            // lean-server compatibility aliases
            "workspaces_count": ws_count,
            "lsp_warm": warm,
            "lsp_busy": busy,
            "lsp_max_sessions": reported_max_sessions,
            "checks_in_flight": in_flight,
            "checks_queued": queued,
            "ephemeral_cache_entries": cache_entries,
            "ephemeral_cache_hits": cache_hits,
            "ephemeral_cache_misses": cache_misses,
            "host_ram_total_gb": total_gb,
            "mem_total_gb": total_gb,
            "host_ram_available_gb": avail_gb,
            "process_pss_gb": pss_gb,
            "peak_child_vmas": peak_child_vmas,
            "open_fds": open_fds,
            "sandbox_mode": self.sandbox.mode_str(),
            "lsp_threads_per_session": self.lsp_threads_per_session,
            "build_slots": self.build_slots,
            "pool_sizing_mode": pool_sizing_mode,
            "build_lean_threads": build_lean_threads,
            "safety_floor_gb": safety_floor_gb,
            "shared_header_slot_checks": self.shared_header_slot_checks.load(Ordering::Relaxed),
            "workspace_dedicated_checks": self.workspace_dedicated_checks.load(Ordering::Relaxed),
            "vm_max_map_count": vm_max_map_count,
            "warnings": warnings,
        });
        if let Some(map) = out.as_object_mut() {
            map.insert("loaded_file_workers".to_owned(), json!(loaded_file_workers));
            map.insert("idle_watchdogs".to_owned(), json!(idle_watchdogs));
            map.insert(
                "max_concurrent_checks".to_owned(),
                json!(self.max_concurrent_checks),
            );
            map.insert(
                "ephemeral_slots_per_layer".to_owned(),
                json!(self.ephemeral_slots_per_layer),
            );
        }
        out
    }

    fn memory_used_pct(&self) -> f64 {
        let (total, avail) = (self.memory_reader)();
        if total == 0 {
            return 0.0;
        }
        (((total.saturating_sub(avail)) as f64 / total as f64) * 100.0).clamp(0.0, 100.0)
    }

    /// Single watchdog sweep: per-session PSS recycle, host/cgroup soft/critical memory shedding,
    /// idle open-file TTL, idle LSP TTL, and expired workspace reaping.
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

        let used_pct = self.memory_used_pct();
        if used_pct >= self.config.memory_critical_limit_pct as f64 {
            let mut ranked: Vec<(String, u64)> = pss_map.into_iter().collect();
            ranked.sort_by_key(|a| std::cmp::Reverse(a.1));
            for (key, _) in ranked {
                self.lsp_pool.evict(&key, false, true).await;
                if self.memory_used_pct() < self.config.memory_critical_limit_pct as f64 {
                    break;
                }
            }
        } else if used_pct >= self.config.memory_soft_limit_pct as f64 {
            while self.lsp_pool.evict_largest_idle().await.is_some() {
                if self.memory_used_pct() < self.config.memory_soft_limit_pct as f64 {
                    break;
                }
            }
        }

        if self.config.file_idle_ttl_s > 0.0 {
            let ttl_ms = (self.config.file_idle_ttl_s * 1000.0) as u64;
            self.lsp_pool.close_idle_files_older_than(ttl_ms).await;
        }
        if self.config.lsp_idle_ttl_s > 0.0 {
            let ttl_ms = (self.config.lsp_idle_ttl_s * 1000.0) as u64;
            self.lsp_pool.evict_idle_older_than(ttl_ms).await;
        }
        if self.config.workspace_ttl_s > 0.0 {
            let ttl_ms = (self.config.workspace_ttl_s * 1000.0) as u64;
            for ws_id in self.workspace_manager.collect_expired(ttl_ms) {
                if self.mailbox.pending(&ws_id) == 0
                    && !self.build_manager.has_active_for_workspace(&ws_id)
                {
                    self.lsp_pool.evict(&ws_id, true, false).await;
                    if !self.lsp_pool.has_session(&ws_id).await {
                        // P1-1: Atomically re-check TTL + pending == 0 + no active builds under lock!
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

        // P2-1: Periodically prune unpinned stale/oversized blobs from BlobStore.
        let now_ms = monotonic_ms();
        let last_prune = self.last_blob_prune_ms.load(Ordering::Acquire);
        if (last_prune == 0 || now_ms.saturating_sub(last_prune) >= 60_000)
            && self
                .last_blob_prune_ms
                .compare_exchange(last_prune, now_ms, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
        {
            let store = self.blob_store.clone();
            let _ = tokio::task::spawn_blocking(move || {
                store.prune(
                    Some(Duration::from_secs(3600)),
                    Some(4u64 * 1024 * 1024 * 1024),
                )
            })
            .await;
        }
    }

    pub async fn shutdown(&self) {
        let prev = self.state.swap(STATE_STOPPED, Ordering::AcqRel);
        if prev == STATE_STOPPED {
            return;
        }
        let _ = self.watchdog_stop.send(true);
        let wd = self
            .watchdog_handle
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take();
        if let Some(handle) = wd {
            let _ = tokio::time::timeout(Duration::from_secs(3), handle).await;
        }
        let mw = self
            .metrics_writer
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take();
        if let Some(writer) = mw {
            writer.stop().await;
        }
        self.build_manager.cancel_all_active();
        self.lsp_pool.evict_all().await;
    }
}
