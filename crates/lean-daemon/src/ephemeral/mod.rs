//! Ephemeral check/goal/hover/definition/batch/warm manager backed directly by
//! `lean_kernel::pool_state::EphemeralAffinityState`.
//!
//! Strictly enforces:
//! - `P0-1`: `ReadOnlyEphemeralSlot` (`:ro` `.lake/{build,config,packages}` symlinks, copied seeded sources)
//! - `P0-2`: Single-owner `SessionGen` ephemeral lifecycle — files written ONLY *inside* holding
//!   the slot's LSP lease, and `on_close` callbacks gated by `EphemeralAffinityState::can_unlink_on_close`!
//! - `P0-5`: `/warm` imports validated via `lean_kernel::validation::validate_warm_imports`.
//! - `P1-4`: Content-hash LRU cache isolated by `(include_error_goals, max_error_goals)`.

mod cleanup;
mod shared_slot;
mod slots;
#[cfg(test)]
mod tests;

use crate::config::ProjectSpec;
use crate::host::monotonic_ms;
use crate::lsp_proc::OnCloseCallback;
use crate::sandbox::{
    prune_empty_parents, resolve_readable_within_roots, resolve_within_root_no_symlinks,
    write_file_atomic,
};
use lean_kernel::overlay_trie::OverlayTrie;
use lean_kernel::pool_state::{CloseFileAction, EphemeralAffinityState};
use lean_kernel::types::{ApiError, RelPath, SessionGen, Sha256Hex};
use lru::LruCache;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex as StdMutex};
use std::time::{Duration, Instant};
use tokio::sync::{Mutex as TokioMutex, Notify};

#[derive(Debug, Clone)]
pub struct EphemeralSlotInfo {
    pub key: String,
    pub layer_name: String,
    pub slot_idx: usize,
    pub path: PathBuf,
    pub project: ProjectSpec,
}

pub(super) struct LayerSlotPool {
    base_dir: PathBuf,
    project: ProjectSpec,
    affinity: EphemeralAffinityState,
    slot_paths: Vec<PathBuf>,
    slot_tries: Vec<OverlayTrie>,
    materialized: Vec<bool>,
    notify: Arc<Notify>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) struct CacheKey {
    project_name: String,
    project_path: PathBuf,
    rel_file: String,
    content_sha256: Sha256Hex,
    include_error_goals: bool,
    max_error_goals: usize,
}

struct EphemeralCache {
    entries: Option<LruCache<CacheKey, Value>>,
    hits: u64,
    misses: u64,
}

impl EphemeralCache {
    fn new(capacity: usize) -> Self {
        Self {
            entries: NonZeroUsize::new(capacity).map(LruCache::new),
            hits: 0,
            misses: 0,
        }
    }
}

type WsStickyMap = HashMap<String, BTreeMap<String, (String, Sha256Hex)>>;

/// Manages 4-tier affinity ephemeral slot pools, generation-fenced file cleanup, and LRU check caching.
pub struct EphemeralManager {
    root: PathBuf,
    slots_per_layer: usize,
    pools: Arc<StdMutex<HashMap<String, LayerSlotPool>>>,
    slot_lookup: Arc<StdMutex<HashMap<String, EphemeralSlotInfo>>>,
    slot_fs_locks: Arc<StdMutex<HashMap<String, Arc<TokioMutex<()>>>>>,
    extra_ro_roots: Arc<StdMutex<Vec<PathBuf>>>,
    cache: StdMutex<EphemeralCache>,
    /// Tracks `ws_id -> { rel_path -> (layer_name, sticky_sha) }` for heavy workspace files
    /// pinned in `SharedHeaderSlot` ephemeral sessions so `work rebase` can either reuse an
    /// import-identical warm layer or immediately evict stale old-layer workers.
    ws_sticky_layers: StdMutex<WsStickyMap>,
}

pub(super) struct SlotLease {
    pools: Arc<StdMutex<HashMap<String, LayerSlotPool>>>,
    layer_name: String,
    slot_idx: usize,
    slot_key: String,
    slot_path: PathBuf,
    project_path: PathBuf,
}

impl Drop for SlotLease {
    fn drop(&mut self) {
        let mut guard = self.pools.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(pool) = guard.get_mut(&self.layer_name) {
            pool.affinity.release_slot(self.slot_idx, monotonic_ms());
            pool.notify.notify_waiters();
        }
    }
}

pub(super) fn round_elapsed_ms(t0: Instant) -> f64 {
    (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0
}

pub(super) fn remaining_or_min(deadline: Instant) -> Duration {
    deadline
        .checked_duration_since(Instant::now())
        .unwrap_or(Duration::from_millis(50))
}

impl EphemeralManager {
    pub fn new(
        work_root: &Path,
        slots_per_layer: usize,
        cache_capacity: usize,
    ) -> Result<Self, ApiError> {
        let root = work_root.join("ephemeral");
        fs::create_dir_all(&root).map_err(|e| {
            ApiError::server_error(
                500,
                "ephemeral_root_init_failed",
                false,
                format!("failed creating {}: {e}", root.display()),
            )
        })?;
        Ok(Self {
            root,
            slots_per_layer: slots_per_layer.max(1),
            pools: Arc::new(StdMutex::new(HashMap::new())),
            slot_lookup: Arc::new(StdMutex::new(HashMap::new())),
            slot_fs_locks: Arc::new(StdMutex::new(HashMap::new())),
            extra_ro_roots: Arc::new(StdMutex::new(Vec::new())),
            cache: StdMutex::new(EphemeralCache::new(cache_capacity)),
            ws_sticky_layers: StdMutex::new(HashMap::new()),
        })
    }

    /// Register canonical immutable base/promoted roots allowed for reading symlinked base files.
    pub fn set_extra_ro_roots(&self, roots: Vec<PathBuf>) {
        *self
            .extra_ro_roots
            .lock()
            .unwrap_or_else(|e| e.into_inner()) = roots;
    }

    pub(super) fn allowed_ro_roots_for(&self, project_path: &Path) -> Vec<PathBuf> {
        let mut roots = self
            .extra_ro_roots
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone();
        let proj_canon =
            fs::canonicalize(project_path).unwrap_or_else(|_| project_path.to_path_buf());
        if !roots.contains(&proj_canon) {
            roots.push(proj_canon);
        }
        roots
    }

    /// Look up slot metadata for `LspPool` spawner.
    pub fn lookup_slot(&self, key: &str) -> Option<EphemeralSlotInfo> {
        self.slot_lookup
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(key)
            .cloned()
    }

    /// Update the slot's active `SessionGen` when a fresh LSP process is spawned for `slot_key`
    /// and construct its generation-fenced `on_close` callback (`P0-2`).
    pub fn register_lsp_generation(
        &self,
        slot_key: &str,
        new_gen: SessionGen,
    ) -> Option<OnCloseCallback> {
        let info = self.lookup_slot(slot_key)?;
        {
            let mut guard = self.pools.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(pool) = guard.get_mut(&info.layer_name) {
                pool.affinity.reset_slot_session(info.slot_idx, new_gen);
            }
        }
        let pools = Arc::clone(&self.pools);
        let layer_name = info.layer_name.clone();
        let slot_idx = info.slot_idx;
        let slot_path = info.path.clone();
        let project_path = info.project.path.clone();
        let extra_ro_roots = Arc::clone(&self.extra_ro_roots);

        Some(Arc::new(
            move |callback_gen: SessionGen, rel_file: String| {
                let Ok(rel_parsed) = RelPath::parse(&rel_file) else {
                    return;
                };
                let mut allowed_ro = extra_ro_roots
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .clone();
                allowed_ro.push(project_path.clone());
                let base_resolved =
                    resolve_readable_within_roots(&project_path, &rel_parsed, &allowed_ro).ok();
                let is_base_seeded = base_resolved.as_ref().is_some_and(|p| p.is_file());
                let action = {
                    let mut guard = pools.lock().unwrap_or_else(|e| e.into_inner());
                    let Some(pool) = guard.get_mut(&layer_name) else {
                        return;
                    };
                    let act = pool.affinity.can_unlink_on_close(
                        slot_idx,
                        callback_gen,
                        &rel_file,
                        is_base_seeded,
                    );
                    if act != CloseFileAction::IgnoreStaleGen {
                        pool.affinity
                            .record_closed_file(slot_idx, callback_gen, &rel_file);
                    }
                    act
                };

                let Ok(target) = resolve_within_root_no_symlinks(&slot_path, &rel_parsed, true)
                else {
                    return;
                };
                match action {
                    CloseFileAction::IgnoreStaleGen => {}
                    CloseFileAction::RestoreFromBase => {
                        if let Some(base_src) = base_resolved
                            && let Ok(bytes) = fs::read(&base_src)
                        {
                            let _ = write_file_atomic(&target, &bytes);
                        }
                    }
                    CloseFileAction::UnlinkAndPrune => {
                        if rel_file != "Scratch.lean" {
                            let _ = fs::remove_file(&target);
                            prune_empty_parents(&target, &slot_path);
                            // P2-2: Remove unlinked ephemeral file from slot's OverlayTrie!
                            let mut guard = pools.lock().unwrap_or_else(|e| e.into_inner());
                            if let Some(pool) = guard.get_mut(&layer_name) {
                                pool.slot_tries[slot_idx].remove_writable_path(&rel_file);
                            }
                        }
                    }
                }
            },
        ))
    }

    pub fn cache_stats(&self) -> (usize, u64, u64) {
        let c = self.cache.lock().unwrap_or_else(|e| e.into_inner());
        (
            c.entries.as_ref().map_or(0, LruCache::len),
            c.hits,
            c.misses,
        )
    }

    /// Record that `(ws_id, rel_path)` is pinned with `sticky` on `layer_name`.
    pub fn record_ws_sticky(
        &self,
        ws_id: &str,
        rel_path: &str,
        layer_name: &str,
        sticky: &Sha256Hex,
    ) {
        let mut map = self
            .ws_sticky_layers
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        map.entry(ws_id.to_owned())
            .or_default()
            .insert(rel_path.to_owned(), (layer_name.to_owned(), sticky.clone()));
    }

    /// Return all `(rel_path, layer_name, sticky)` entries recorded for `ws_id`.
    pub fn ws_sticky_entries(&self, ws_id: &str) -> Vec<(String, String, Sha256Hex)> {
        let map = self
            .ws_sticky_layers
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        map.get(ws_id)
            .map(|inner| {
                inner
                    .iter()
                    .map(|(rel, (layer, sticky))| (rel.clone(), layer.clone(), sticky.clone()))
                    .collect()
            })
            .unwrap_or_default()
    }

    /// Remove a single `(ws_id, rel_path)` sticky layer record.
    pub fn remove_ws_sticky_rel(&self, ws_id: &str, rel_path: &str) {
        let mut map = self
            .ws_sticky_layers
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if let Some(inner) = map.get_mut(ws_id) {
            inner.remove(rel_path);
            if inner.is_empty() {
                map.remove(ws_id);
            }
        }
    }

    /// Return `(layer_name, slot_key)` for the most-recently-used layer that currently holds a
    /// warm ephemeral slot matching `sticky` (if any).
    pub fn find_warm_layer_for_sticky(&self, sticky: &Sha256Hex) -> Option<(String, String)> {
        let pools = self.pools.lock().unwrap_or_else(|e| e.into_inner());
        pools
            .iter()
            .filter_map(|(layer, pool)| {
                pool.affinity
                    .has_heavy_prefix_slot(sticky)
                    .map(|(idx, seq)| (seq, layer.clone(), format!("__ephemeral__:{layer}:{idx}")))
            })
            .max_by(|(sa, la, _), (sb, lb, _)| sa.cmp(sb).then_with(|| la.cmp(lb)))
            .map(|(_, layer, slot_key)| (layer, slot_key))
    }

    /// Return all layer names that still have recorded live sticky workspace pins.
    pub fn active_warm_layer_names(&self) -> Vec<String> {
        let map = self
            .ws_sticky_layers
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let mut out = BTreeSet::new();
        for inner in map.values() {
            for (layer, _) in inner.values() {
                out.insert(layer.clone());
            }
        }
        out.into_iter().collect()
    }
}
