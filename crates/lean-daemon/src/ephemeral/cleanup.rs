//! Ephemeral file cleanup guards and stale slot / layer eviction routines.

use super::{CacheKey, EphemeralManager, LayerSlotPool};
use crate::pool::LspPool;
use crate::sandbox::{prune_empty_parents, resolve_readable_within_roots, write_file_atomic};
use lean_kernel::types::{RelPath, Sha256Hex};
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex as StdMutex};

pub(super) fn cleanup_ephemeral_file(
    slot_path: &Path,
    project_path: &Path,
    allowed_ro_roots: &[PathBuf],
    rel_file: &RelPath,
    target: &Path,
) -> bool {
    let base_resolved =
        resolve_readable_within_roots(project_path, rel_file, allowed_ro_roots).ok();
    if let Some(base_src) = base_resolved.filter(|p| p.is_file()) {
        if let Ok(bytes) = fs::read(&base_src) {
            let _ = write_file_atomic(target, &bytes);
        }
        false
    } else if rel_file.as_str() != "Scratch.lean" {
        let _ = fs::remove_file(target);
        prune_empty_parents(target, slot_path);
        true
    } else {
        false
    }
}

/// RAII cleanup guard declared AFTER `lsp_lease` (which owns `SlotLease`) so on future
/// cancellation/drop or `op` error before `open_files.insert`, the written ephemeral file is
/// restored from `project_path` or unlinked/pruned WHILE the slot is still exclusively leased.
pub(super) struct EphemeralFileCleanupGuard {
    pools: Arc<StdMutex<HashMap<String, LayerSlotPool>>>,
    layer_name: String,
    slot_idx: usize,
    slot_path: PathBuf,
    project_path: PathBuf,
    allowed_ro_roots: Vec<PathBuf>,
    rel_file: RelPath,
    target: PathBuf,
    armed: bool,
}

impl EphemeralFileCleanupGuard {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        pools: Arc<StdMutex<HashMap<String, LayerSlotPool>>>,
        layer_name: String,
        slot_idx: usize,
        slot_path: PathBuf,
        project_path: PathBuf,
        allowed_ro_roots: Vec<PathBuf>,
        rel_file: RelPath,
        target: PathBuf,
    ) -> Self {
        Self {
            pools,
            layer_name,
            slot_idx,
            slot_path,
            project_path,
            allowed_ro_roots,
            rel_file,
            target,
            armed: true,
        }
    }

    pub(super) fn disarm(&mut self) {
        self.armed = false;
    }

    pub(super) fn run_now(&mut self) {
        if self.armed {
            self.armed = false;
            let unlinked = cleanup_ephemeral_file(
                &self.slot_path,
                &self.project_path,
                &self.allowed_ro_roots,
                &self.rel_file,
                &self.target,
            );
            if unlinked {
                // P2-2: Remove unlinked ephemeral file from slot's OverlayTrie!
                let mut guard = self.pools.lock().unwrap_or_else(|e| e.into_inner());
                if let Some(pool) = guard.get_mut(&self.layer_name) {
                    pool.slot_tries[self.slot_idx].remove_writable_path(self.rel_file.as_str());
                }
            }
        }
    }
}

impl Drop for EphemeralFileCleanupGuard {
    fn drop(&mut self) {
        self.run_now();
    }
}

impl EphemeralManager {
    /// Evict idle ephemeral LSP sessions in `layer_name` matching `sticky_affinities`
    /// (or all populated slots in `layer_name` when `evict_all_idle == true`), and mark
    /// any currently busy matching slots with `needs_recycle` so they are evicted immediately
    /// when their active `LspLease` releases.
    pub async fn evict_stale_layer_slots(
        &self,
        layer_name: &str,
        sticky_affinities: &[Sha256Hex],
        evict_all_idle: bool,
        lsp_pool: &LspPool,
    ) -> usize {
        let targets: Vec<(usize, bool, String)> = {
            let pools = self.pools.lock().unwrap_or_else(|e| e.into_inner());
            let Some(pool) = pools.get(layer_name) else {
                return 0;
            };
            pool.affinity
                .matching_slots(sticky_affinities, evict_all_idle)
                .into_iter()
                .map(|(idx, busy)| (idx, busy, format!("__ephemeral__:{layer_name}:{idx}")))
                .collect()
        };
        let mut evicted = 0usize;
        for (idx, _was_busy, key) in targets {
            let outcome = lsp_pool.evict_or_mark_recycle(&key, true).await;
            if outcome == crate::pool::EvictOutcome::EvictedIdle {
                evicted += 1;
            }
            // On EvictedIdle or Absent, clear stale affinity immediately (or mark `pending_reset`
            // if a new request holds `SlotLease` while waiting at `CheckGate`). On MarkedBusy,
            // mark `pending_reset` so `SlotLease::drop` clears affinity strictly *after* `LspLease`
            // finishes `close()` and runs `on_close` under the old `SessionGen`.
            let mut pools = self.pools.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(pool) = pools.get_mut(layer_name) {
                pool.affinity.clear_or_mark_stale_slot(idx);
            }
        }
        evicted
    }

    /// Evict all idle sticky ephemeral slots owned by `ws_id` (used on workspace deletion).
    pub async fn evict_workspace_sticky_slots(&self, ws_id: &str, lsp_pool: &LspPool) -> usize {
        let entries = {
            let mut map = self
                .ws_sticky_layers
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            map.remove(ws_id).unwrap_or_default()
        };
        let mut by_layer: BTreeMap<String, Vec<Sha256Hex>> = BTreeMap::new();
        for (_rel, (layer, sticky)) in entries {
            by_layer.entry(layer).or_default().push(sticky);
        }
        let mut total = 0usize;
        for (layer, stickies) in by_layer {
            total += self
                .evict_stale_layer_slots(&layer, &stickies, false, lsp_pool)
                .await;
        }
        total
    }

    /// Reap all slots and cache entries for a deleted/evicted promoted layer.
    pub async fn on_layer_removed(&self, layer_name: &str, lsp_pool: &LspPool) {
        {
            let mut map = self
                .ws_sticky_layers
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            map.retain(|_, inner| {
                inner.retain(|_, (layer, _)| layer != layer_name);
                !inner.is_empty()
            });
        }
        let (slot_keys, base_dir) = {
            let mut pools = self.pools.lock().unwrap_or_else(|e| e.into_inner());
            let mut lookup = self.slot_lookup.lock().unwrap_or_else(|e| e.into_inner());
            let mut fs_locks = self.slot_fs_locks.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(pool) = pools.remove(layer_name) {
                let keys: Vec<String> = (0..pool.slot_paths.len())
                    .map(|i| format!("__ephemeral__:{layer_name}:{i}"))
                    .collect();
                for k in &keys {
                    lookup.remove(k);
                    fs_locks.remove(k);
                }
                (keys, Some(pool.base_dir))
            } else {
                (Vec::new(), None)
            }
        };
        for k in slot_keys {
            lsp_pool.evict(&k, false, true).await;
        }
        if let Some(dir) = base_dir {
            let _ = tokio::task::spawn_blocking(move || fs::remove_dir_all(dir)).await;
        }
        let mut cache = self.cache.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(ref mut lru) = cache.entries {
            let stale: Vec<CacheKey> = lru
                .iter()
                .filter(|(k, _)| k.project_name == layer_name)
                .map(|(k, _)| k.clone())
                .collect();
            for k in stale {
                lru.pop(&k);
            }
        }
    }
}
