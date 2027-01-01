//! Unified `SharedHeaderSlot` & ephemeral check/goal slot pool with 4-tier affinity,
//! heavy-file prefix preservation, sticky warm-layer tracking, and generation-fenced cleanup.

use crate::ProjectSpec;
use crate::imports::{extract_import_header_sha256, shared_slot_relpath};
use crate::lean::{
    ApiError, OneBasedCol, OneBasedLine, RelPath, SessionGen, Sha256Hex, sha256_hex,
};
use crate::lsp::{LeanLspSession, LspCheckResult, OnCloseCallback, summarize_check_results};
use crate::overlay::{
    OverlayTrie, apply_fs_ops, list_layer_dir_from_map, materialize_cow_dir_with_trie,
    prune_empty_parents, resolve_readable_within_roots, resolve_within_root_no_symlinks,
    write_file_atomic,
};
use crate::pool::{CheckGate, EvictOutcome, LspPool, check_queue_budget};
use crate::projects::has_base_module_olean;
use crate::sandbox::monotonic_ms;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex as StdMutex};
use std::time::{Duration, Instant};
use tokio::sync::{Mutex as TokioMutex, Notify};

// Note [Heavy body prefix affinity]
//
// Lean 4's FileWorker elaborates a file top-to-bottom into a command SnapshotTree.
// When two 1,000+ line files both start with `import Mathlib`, routing them onto
// the same virtual slot preserves the imports, but overwrites lines 1..N on every
// check and forces Lean to re-elaborate the entire file from line 1.
//
// To avoid that thrashing, files with at least `HEAVY_BODY_PREFIX_MIN_LINES` lines
// are additionally keyed by the SHA-256 of their first `HEAVY_BODY_PREFIX_FIXED_LINES`
// lines. Those two thresholds are empirical: 250 lines separates short scratch/lemma
// checks from long proof modules, and the first 160 lines anchor a file's imports,
// opens, and early definitions while staying stable as agents edit proofs further down.
pub const HEAVY_BODY_PREFIX_MIN_LINES: usize = 250;
pub const HEAVY_BODY_PREFIX_FIXED_LINES: usize = 160;

pub fn extract_heavy_body_prefix_sha256(content: &str) -> Option<Sha256Hex> {
    let lines: Vec<&str> = content.lines().collect();
    if lines.len() < HEAVY_BODY_PREFIX_MIN_LINES {
        return None;
    }
    Some(sha256_hex(
        lines[..HEAVY_BODY_PREFIX_FIXED_LINES].join("\n").as_bytes(),
    ))
}

fn normalize_lib_root(lib_root: &str) -> String {
    let trimmed = lib_root.trim().trim_matches('/');
    if trimmed.is_empty() || trimmed == "." {
        String::new()
    } else {
        trimmed.to_owned()
    }
}

fn slot_rel_path(norm_root: &str, fixed_rel: Option<&str>, slot_idx: usize) -> String {
    if let Some(rel) = fixed_rel {
        return rel.to_owned();
    }
    if norm_root.is_empty() {
        format!("__ls_slot_{slot_idx}.lean")
    } else {
        format!("{norm_root}/__ls_slot_{slot_idx}.lean")
    }
}

fn is_rel_in_lib_root(rel_path: &str, lib_root: Option<&str>, norm_root: &str) -> bool {
    if lib_root.is_none() {
        return true;
    }
    if norm_root.is_empty() {
        // Root-level library: only match top-level files, not nested library roots.
        !rel_path.contains('/')
    } else {
        rel_path
            .strip_prefix(norm_root)
            .is_some_and(|rest| rest.starts_with('/'))
    }
}

/// Fingerprints of a file currently open in a slot's Lean FileWorker.
#[derive(Debug, Clone)]
struct OpenFileFingerprint {
    content_sha: Sha256Hex,
    header_sha: Sha256Hex,
    heavy_prefix_sha: Option<Sha256Hex>,
}

impl OpenFileFingerprint {
    fn matches_heavy_prefix(&self, expected: Option<&Sha256Hex>) -> bool {
        match expected {
            Some(prefix) => self.heavy_prefix_sha.as_ref() == Some(prefix),
            None => true,
        }
    }

    fn matches_any_sticky(&self, stickies: &[Sha256Hex]) -> bool {
        self.heavy_prefix_sha
            .as_ref()
            .is_some_and(|prefix| stickies.contains(prefix))
    }
}

/// Shared-slot affinity claim held while a check/goal request is actively executing.
#[derive(Debug, Clone)]
struct ActiveSharedClaim {
    lib_root: String,
    header_sha: Sha256Hex,
    heavy_prefix_sha: Option<Sha256Hex>,
}

impl ActiveSharedClaim {
    fn matches(
        &self,
        norm_root: &str,
        header_sha: &Sha256Hex,
        heavy_prefix_sha: Option<&Sha256Hex>,
    ) -> bool {
        let prefix_matches = match heavy_prefix_sha {
            Some(prefix) => self.heavy_prefix_sha.as_ref() == Some(prefix),
            None => true,
        };
        self.lib_root == norm_root && &self.header_sha == header_sha && prefix_matches
    }

    fn matches_any_sticky(&self, stickies: &[Sha256Hex]) -> bool {
        self.heavy_prefix_sha
            .as_ref()
            .is_some_and(|prefix| stickies.contains(prefix))
    }
}

/// Routing inputs for selecting a warm virtual LSP slot.
struct SlotPickRequest<'a> {
    lib_root: Option<&'a str>,
    fixed_rel: Option<&'a str>,
    content_sha: &'a Sha256Hex,
    header_sha: &'a Sha256Hex,
    heavy_prefix_sha: Option<&'a Sha256Hex>,
    /// Why: `work {check,goal}` sets this to `true` so concurrent short checks sharing
    /// an import header coalesce onto one warm worker instead of spawning redundant
    /// cold Mathlib imports. Stateless `/v1/{check,goal}` sets it to `false` so burst
    /// requests fan out across all idle slots.
    coalesce_short: bool,
}

#[derive(Debug, Clone)]
struct SlotMeta {
    busy: bool,
    // Invariant: if a reset/recycle is requested while `busy == true`, we set
    // `pending_reset` and defer clearing `open_files` + bumping `session_gen`
    // until `release()` so an in-flight worker never loses its own tracking state.
    pending_reset: bool,
    // Invariant: monotonic generation tag fencing async `didClose` callbacks so a
    // callback from an evicted FileWorker cannot remove metadata for a newer session.
    session_gen: SessionGen,
    lru_seq: u64,
    active_shared: Option<ActiveSharedClaim>,
    open_files: BTreeMap<String, OpenFileFingerprint>,
}

impl SlotMeta {
    fn open_file(&self, rel_path: &str) -> Option<&OpenFileFingerprint> {
        self.open_files.get(rel_path)
    }

    fn holds_busy_shared(
        &self,
        slot_idx: usize,
        norm_root: &str,
        header_sha: &Sha256Hex,
        heavy_prefix_sha: Option<&Sha256Hex>,
    ) -> bool {
        if !self.busy {
            return false;
        }
        if self
            .active_shared
            .as_ref()
            .is_some_and(|claim| claim.matches(norm_root, header_sha, heavy_prefix_sha))
        {
            return true;
        }
        let virtual_rel = slot_rel_path(norm_root, None, slot_idx);
        if self.open_file(&virtual_rel).is_some_and(|file| {
            &file.header_sha == header_sha && file.matches_heavy_prefix(heavy_prefix_sha)
        }) {
            return true;
        }
        // For short files, any open file in the same library root with the same
        // import header counts as a warm busy match.
        heavy_prefix_sha.is_none()
            && self.open_files.iter().any(|(rel, file)| {
                &file.header_sha == header_sha
                    && is_rel_in_lib_root(rel, Some(norm_root), norm_root)
            })
    }

    fn has_any_sticky_prefix(&self, stickies: &[Sha256Hex]) -> bool {
        let active_match = self
            .active_shared
            .as_ref()
            .is_some_and(|claim| claim.matches_any_sticky(stickies));
        active_match
            || self
                .open_files
                .values()
                .any(|file| file.matches_any_sticky(stickies))
    }
}

// Note [Shared header routing]
//
// Lean 4's LSP server spawns one heavyweight FileWorker process per open URI, and
// restarts that FileWorker from scratch whenever a file's `import` header changes.
// Opening a distinct URI per agent exhausts RAM (1.5-3 GiB per Mathlib worker);
// blindly reusing one URI across unrelated files forces cold import restarts or
// wipes out in-file elaboration caches.
//
// `AffinityTable` multiplexes N concurrent agents onto a bounded pool of virtual
// slot URIs (`__ls_slot_{idx}.lean`) using four tiers in priority order:
//   1. Exact content match (MRU): 0ms reuse (e.g. `check` followed by `goal`).
//   2. Heavy-file `(header, body-prefix)` match: keeps >=250L files pinned to their
//      own warm SnapshotTree (see Note [Heavy body prefix affinity]).
//   3. Matching import header: lets `didChange` rewrite below the imports without
//      restarting FileWorker. Heavy files pick LRU here to spare the hottest prefix;
//      short files pick MRU.
//   4. LRU idle slot fallback (after optional short-file coalescing).
struct AffinityTable {
    slots: Vec<SlotMeta>,
    next_seq: u64,
}

impl AffinityTable {
    fn new(count: usize) -> Self {
        let slot_count = count.max(1);
        let slots = (0..slot_count)
            .map(|idx| SlotMeta {
                busy: false,
                pending_reset: false,
                session_gen: SessionGen::new(1),
                lru_seq: idx as u64,
                active_shared: None,
                open_files: BTreeMap::new(),
            })
            .collect();
        Self {
            slots,
            next_seq: slot_count as u64,
        }
    }

    fn alloc_seq(&mut self) -> u64 {
        let seq = self.next_seq;
        self.next_seq = self.next_seq.saturating_add(1);
        seq
    }

    fn pick_mru(&self, predicate: impl Fn(usize, &SlotMeta) -> bool) -> Option<usize> {
        self.slots
            .iter()
            .enumerate()
            .filter(|(idx, slot)| !slot.busy && predicate(*idx, slot))
            .max_by(|(idx_a, slot_a), (idx_b, slot_b)| {
                slot_a
                    .lru_seq
                    .cmp(&slot_b.lru_seq)
                    .then_with(|| idx_b.cmp(idx_a))
            })
            .map(|(idx, _)| idx)
    }

    fn pick_lru(&self, predicate: impl Fn(usize, &SlotMeta) -> bool) -> Option<usize> {
        self.slots
            .iter()
            .enumerate()
            .filter(|(idx, slot)| !slot.busy && predicate(*idx, slot))
            .min_by(|(idx_a, slot_a), (idx_b, slot_b)| {
                slot_a
                    .lru_seq
                    .cmp(&slot_b.lru_seq)
                    .then_with(|| idx_a.cmp(idx_b))
            })
            .map(|(idx, _)| idx)
    }

    fn pick_preferred(
        &self,
        prefer_lru: bool,
        predicate: impl Fn(usize, &SlotMeta) -> bool,
    ) -> Option<usize> {
        if prefer_lru {
            self.pick_lru(predicate)
        } else {
            self.pick_mru(predicate)
        }
    }

    fn has_busy_shared(
        &self,
        norm_root: &str,
        header_sha: &Sha256Hex,
        heavy_prefix_sha: Option<&Sha256Hex>,
    ) -> bool {
        self.slots
            .iter()
            .enumerate()
            .any(|(idx, slot)| slot.holds_busy_shared(idx, norm_root, header_sha, heavy_prefix_sha))
    }

    /// Select an idle slot for `req`, or return `None` if the caller should wait
    /// because all slots are busy or a matching warm slot is currently in flight.
    /// See Note [Shared header routing].
    fn pick_slot(&self, req: &SlotPickRequest<'_>) -> Option<usize> {
        let norm_root = req.lib_root.map(normalize_lib_root).unwrap_or_default();
        let target_rel = |idx: usize| slot_rel_path(&norm_root, req.fixed_rel, idx);

        // Tier 1: exact content match (0ms check -> goal).
        if let Some(idx) = self.pick_mru(|idx, slot| {
            slot.open_file(&target_rel(idx))
                .is_some_and(|file| &file.content_sha == req.content_sha)
        }) {
            return Some(idx);
        }

        // Tier 2: heavy-file (header, body-prefix) affinity.
        // See Note [Heavy body prefix affinity].
        if let Some(want_prefix) = req.heavy_prefix_sha {
            if let Some(idx) = self.pick_mru(|idx, slot| {
                slot.open_file(&target_rel(idx)).is_some_and(|file| {
                    &file.header_sha == req.header_sha
                        && file.heavy_prefix_sha.as_ref() == Some(want_prefix)
                })
            }) {
                return Some(idx);
            }
            // Why: if another request for this exact heavy file is already running on a
            // warm slot, wait for it instead of cold-elaborating a duplicate copy.
            if req.lib_root.is_some()
                && self.has_busy_shared(&norm_root, req.header_sha, Some(want_prefix))
            {
                return None;
            }
            // Prefer an unused slot over evicting a different heavy file's warm cache.
            if let Some(empty_idx) = self.pick_lru(|_, slot| slot.open_files.is_empty()) {
                return Some(empty_idx);
            }
        }

        // Tier 3: matching import header (avoid restarting FileWorker).
        // Why: heavy files pick LRU so they overwrite the coldest prefix rather than
        // clobbering the hottest heavy file; short files pick MRU to stay hot.
        let prefer_lru = req.heavy_prefix_sha.is_some();
        if let Some(idx) = self.pick_preferred(prefer_lru, |idx, slot| {
            slot.open_file(&target_rel(idx))
                .is_some_and(|file| &file.header_sha == req.header_sha)
        }) {
            return Some(idx);
        }
        if let Some(idx) = self.pick_preferred(prefer_lru, |_, slot| {
            slot.open_files.iter().any(|(rel, file)| {
                &file.header_sha == req.header_sha
                    && is_rel_in_lib_root(rel, req.lib_root, &norm_root)
            })
        }) {
            return Some(idx);
        }

        // Tier 3.5: short-file single-flight coalescing (`work {check,goal}` only).
        if req.coalesce_short
            && req.heavy_prefix_sha.is_none()
            && req.lib_root.is_some()
            && self.has_busy_shared(&norm_root, req.header_sha, None)
        {
            return None;
        }

        // Tier 4: fall back to the least-recently-used idle slot.
        self.pick_lru(|_, _| true)
    }

    fn acquire(&mut self, idx: usize, shared: Option<ActiveSharedClaim>) -> Option<SessionGen> {
        if self.slots.get(idx).is_none_or(|slot| slot.busy) {
            return None;
        }
        let seq = self.alloc_seq();
        let slot = &mut self.slots[idx];
        slot.busy = true;
        slot.active_shared = shared;
        slot.lru_seq = seq;
        Some(slot.session_gen)
    }

    fn release(&mut self, idx: usize) {
        if idx >= self.slots.len() {
            return;
        }
        let seq = self.alloc_seq();
        let slot = &mut self.slots[idx];
        slot.busy = false;
        slot.active_shared = None;
        if slot.pending_reset {
            slot.pending_reset = false;
            slot.session_gen = slot.session_gen.next();
            slot.open_files.clear();
            slot.lru_seq = 0;
        } else {
            slot.lru_seq = seq;
        }
    }

    fn clear_or_mark_stale(&mut self, idx: usize) {
        let Some(slot) = self.slots.get_mut(idx) else {
            return;
        };
        if slot.busy {
            slot.pending_reset = true;
        } else {
            slot.pending_reset = false;
            slot.session_gen = slot.session_gen.next();
            slot.open_files.clear();
            slot.active_shared = None;
            slot.lru_seq = 0;
        }
    }

    fn matching_slots(&self, stickies: &[Sha256Hex], all_slots: bool) -> Vec<(usize, bool)> {
        self.slots
            .iter()
            .enumerate()
            .filter(|(_, slot)| all_slots || slot.has_any_sticky_prefix(stickies))
            .map(|(idx, slot)| (idx, slot.busy))
            .collect()
    }
}

#[derive(Debug, Clone)]
pub struct EphemeralSlotInfo {
    pub key: String,
    pub layer_name: String,
    pub slot_idx: usize,
    pub path: PathBuf,
    pub project: ProjectSpec,
}

struct LayerSlotPool {
    base_dir: PathBuf,
    project: ProjectSpec,
    affinity: AffinityTable,
    slot_paths: Vec<PathBuf>,
    slot_tries: Vec<OverlayTrie>,
    materialized: Vec<bool>,
    notify: Arc<Notify>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct CacheKey {
    project_name: String,
    project_path: PathBuf,
    rel_file: String,
    content_sha256: Sha256Hex,
    include_error_goals: bool,
    max_error_goals: usize,
}

struct SimpleCache {
    cap: usize,
    map: HashMap<CacheKey, Value>,
    order: VecDeque<CacheKey>,
    hits: u64,
    misses: u64,
}

impl SimpleCache {
    fn new(cap: usize) -> Self {
        Self {
            cap,
            map: HashMap::new(),
            order: VecDeque::new(),
            hits: 0,
            misses: 0,
        }
    }

    fn get(&mut self, key: &CacheKey) -> Option<Value> {
        if self.cap == 0 {
            return None;
        }
        if let Some(v) = self.map.get(key).cloned() {
            self.hits += 1;
            Some(v)
        } else {
            self.misses += 1;
            None
        }
    }

    fn put(&mut self, key: CacheKey, val: Value) {
        if self.cap == 0 {
            return;
        }
        if !self.map.contains_key(&key) {
            while self.map.len() >= self.cap {
                if let Some(old) = self.order.pop_front() {
                    self.map.remove(&old);
                } else {
                    break;
                }
            }
            self.order.push_back(key.clone());
        }
        self.map.insert(key, val);
    }

    fn remove_layer(&mut self, layer: &str) {
        self.map.retain(|k, _| k.project_name != layer);
        self.order.retain(|k| k.project_name != layer);
    }
}

struct SlotLease {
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
            pool.affinity.release(self.slot_idx);
            pool.notify.notify_waiters();
        }
    }
}

struct FileCleanupGuard {
    pools: Arc<StdMutex<HashMap<String, LayerSlotPool>>>,
    layer_name: String,
    slot_idx: usize,
    slot_path: PathBuf,
    project_path: PathBuf,
    allowed_ro: Vec<PathBuf>,
    rel_file: RelPath,
    target: PathBuf,
    armed: bool,
}

impl FileCleanupGuard {
    fn disarm(&mut self) {
        self.armed = false;
    }

    fn run_now(&mut self) {
        if !self.armed {
            return;
        }
        self.armed = false;
        let base_src =
            resolve_readable_within_roots(&self.project_path, &self.rel_file, &self.allowed_ro)
                .ok()
                .filter(|p| p.is_file());
        if let Some(src) = base_src {
            if let Ok(b) = fs::read(&src) {
                let _ = write_file_atomic(&self.target, &b);
            }
        } else if self.rel_file.as_str() != "Scratch.lean" {
            let _ = fs::remove_file(&self.target);
            prune_empty_parents(&self.target, &self.slot_path);
            let mut g = self.pools.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(pool) = g.get_mut(&self.layer_name) {
                pool.slot_tries[self.slot_idx].remove_writable_path(self.rel_file.as_str());
            }
        }
    }
}

impl Drop for FileCleanupGuard {
    fn drop(&mut self) {
        self.run_now();
    }
}

type WsStickyMap = HashMap<String, BTreeMap<String, (String, Sha256Hex)>>;

pub struct SharedSlotPool {
    root: PathBuf,
    slots_per_layer: usize,
    pools: Arc<StdMutex<HashMap<String, LayerSlotPool>>>,
    slot_lookup: Arc<StdMutex<HashMap<String, EphemeralSlotInfo>>>,
    slot_fs_locks: Arc<StdMutex<HashMap<String, Arc<TokioMutex<()>>>>>,
    extra_ro_roots: Arc<StdMutex<Vec<PathBuf>>>,
    cache: StdMutex<SimpleCache>,
    ws_sticky_layers: StdMutex<WsStickyMap>,
}

fn round_elapsed_ms(t0: Instant) -> f64 {
    (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0
}

fn remaining_or_min(deadline: Instant) -> Duration {
    deadline
        .checked_duration_since(Instant::now())
        .unwrap_or(Duration::from_millis(50))
}

impl SharedSlotPool {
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
            cache: StdMutex::new(SimpleCache::new(cache_capacity)),
            ws_sticky_layers: StdMutex::new(HashMap::new()),
        })
    }

    pub fn set_extra_ro_roots(&self, roots: Vec<PathBuf>) {
        *self
            .extra_ro_roots
            .lock()
            .unwrap_or_else(|e| e.into_inner()) = roots;
    }

    fn allowed_ro_roots_for(&self, project_path: &Path) -> Vec<PathBuf> {
        let mut roots = self
            .extra_ro_roots
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone();
        let proj = fs::canonicalize(project_path).unwrap_or_else(|_| project_path.to_path_buf());
        if !roots.contains(&proj) {
            roots.push(proj);
        }
        roots
    }

    pub fn lookup_slot(&self, key: &str) -> Option<EphemeralSlotInfo> {
        self.slot_lookup
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(key)
            .cloned()
    }

    pub fn register_lsp_generation(
        &self,
        slot_key: &str,
        new_gen: SessionGen,
    ) -> Option<OnCloseCallback> {
        let info = self.lookup_slot(slot_key)?;
        {
            let mut g = self.pools.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(pool) = g.get_mut(&info.layer_name)
                && let Some(s) = pool.affinity.slots.get_mut(info.slot_idx)
            {
                s.pending_reset = false;
                s.session_gen = new_gen;
                s.open_files.clear();
            }
        }
        let (pools, layer_name, slot_idx, slot_path, project_path, extra_ro) = (
            Arc::clone(&self.pools),
            info.layer_name,
            info.slot_idx,
            info.path,
            info.project.path,
            Arc::clone(&self.extra_ro_roots),
        );
        Some(Arc::new(move |cb_gen: SessionGen, rel_file: String| {
            let Ok(rel_parsed) = RelPath::parse(&rel_file) else {
                return;
            };
            let mut allowed = extra_ro.lock().unwrap_or_else(|e| e.into_inner()).clone();
            allowed.push(project_path.clone());
            let base_res = resolve_readable_within_roots(&project_path, &rel_parsed, &allowed)
                .ok()
                .filter(|p| p.is_file());
            let is_current = {
                let mut g = pools.lock().unwrap_or_else(|e| e.into_inner());
                let Some(pool) = g.get_mut(&layer_name) else {
                    return;
                };
                let Some(slot) = pool.affinity.slots.get_mut(slot_idx) else {
                    return;
                };
                if slot.session_gen != cb_gen {
                    false
                } else {
                    slot.open_files.remove(&rel_file);
                    true
                }
            };
            if !is_current {
                return;
            }
            let Ok(target) = resolve_within_root_no_symlinks(&slot_path, &rel_parsed, true) else {
                return;
            };
            if let Some(src) = base_res {
                if let Ok(b) = fs::read(&src) {
                    let _ = write_file_atomic(&target, &b);
                }
            } else if rel_file != "Scratch.lean" {
                let _ = fs::remove_file(&target);
                prune_empty_parents(&target, &slot_path);
                let mut g = pools.lock().unwrap_or_else(|e| e.into_inner());
                if let Some(pool) = g.get_mut(&layer_name) {
                    pool.slot_tries[slot_idx].remove_writable_path(&rel_file);
                }
            }
        }))
    }

    pub fn cache_stats(&self) -> (usize, u64, u64) {
        let c = self.cache.lock().unwrap_or_else(|e| e.into_inner());
        (c.map.len(), c.hits, c.misses)
    }

    pub fn record_ws_sticky(&self, ws_id: &str, rel: &str, layer: &str, sticky: &Sha256Hex) {
        self.ws_sticky_layers
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .entry(ws_id.to_owned())
            .or_default()
            .insert(rel.to_owned(), (layer.to_owned(), sticky.clone()));
    }

    pub fn ws_sticky_entries(&self, ws_id: &str) -> Vec<(String, String, Sha256Hex)> {
        self.ws_sticky_layers
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(ws_id)
            .map(|m| {
                m.iter()
                    .map(|(r, (l, s))| (r.clone(), l.clone(), s.clone()))
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn remove_ws_sticky_rel(&self, ws_id: &str, rel: &str) {
        let mut map = self
            .ws_sticky_layers
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if let Some(inner) = map.get_mut(ws_id) {
            inner.remove(rel);
            if inner.is_empty() {
                map.remove(ws_id);
            }
        }
    }

    pub fn find_warm_layer_for_sticky(&self, sticky: &Sha256Hex) -> Option<(String, String)> {
        let pools = self.pools.lock().unwrap_or_else(|e| e.into_inner());
        let target = std::slice::from_ref(sticky);
        pools
            .iter()
            .filter_map(|(layer, pool)| {
                pool.affinity
                    .slots
                    .iter()
                    .enumerate()
                    .filter(|(_, slot)| !slot.pending_reset && slot.has_any_sticky_prefix(target))
                    .max_by(|(idx_a, slot_a), (idx_b, slot_b)| {
                        slot_a
                            .lru_seq
                            .cmp(&slot_b.lru_seq)
                            .then_with(|| idx_a.cmp(idx_b))
                    })
                    .map(|(idx, slot)| {
                        (
                            slot.lru_seq,
                            layer.clone(),
                            format!("__ephemeral__:{layer}:{idx}"),
                        )
                    })
            })
            .max_by(|(seq_a, layer_a, _), (seq_b, layer_b, _)| {
                seq_a.cmp(seq_b).then_with(|| layer_a.cmp(layer_b))
            })
            .map(|(_, layer, key)| (layer, key))
    }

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

    fn ensure_layer_pool(&self, project: &ProjectSpec) -> Arc<Notify> {
        let mut pools = self.pools.lock().unwrap_or_else(|e| e.into_inner());
        let name = project.name.as_str();
        if let Some(p) = pools.get(name) {
            return Arc::clone(&p.notify);
        }
        let base_dir = self.root.join(name);
        let slot_paths: Vec<PathBuf> = (0..self.slots_per_layer)
            .map(|i| base_dir.join(format!("slot-{i}")))
            .collect();
        let notify = Arc::new(Notify::new());
        let mut lookup = self.slot_lookup.lock().unwrap_or_else(|e| e.into_inner());
        let mut fs_locks = self.slot_fs_locks.lock().unwrap_or_else(|e| e.into_inner());
        for (i, p) in slot_paths.iter().enumerate() {
            let key = format!("__ephemeral__:{name}:{i}");
            lookup.insert(
                key.clone(),
                EphemeralSlotInfo {
                    key: key.clone(),
                    layer_name: name.to_owned(),
                    slot_idx: i,
                    path: p.clone(),
                    project: project.clone(),
                },
            );
            fs_locks
                .entry(key)
                .or_insert_with(|| Arc::new(TokioMutex::new(())));
        }
        let slot_tries = (0..self.slots_per_layer)
            .map(|_| OverlayTrie::from_layer_top_entries(name, &BTreeSet::new()).0)
            .collect();
        pools.insert(
            name.to_owned(),
            LayerSlotPool {
                base_dir,
                project: project.clone(),
                affinity: AffinityTable::new(self.slots_per_layer),
                slot_paths,
                slot_tries,
                materialized: vec![false; self.slots_per_layer],
                notify: Arc::clone(&notify),
            },
        );
        notify
    }

    #[allow(clippy::too_many_arguments)]
    async fn acquire_slot(
        &self,
        project: &ProjectSpec,
        lib_root: Option<&str>,
        fixed_rel: Option<&str>,
        content_sha: &Sha256Hex,
        header_sha: &Sha256Hex,
        heavy_prefix: Option<&Sha256Hex>,
        coalesce_short: bool,
        deadline: Instant,
    ) -> Result<SlotLease, ApiError> {
        let notify = self.ensure_layer_pool(project);
        let layer_name = project.name.as_str().to_owned();

        let (slot_idx, slot_path, needs_mat) = loop {
            let notified = notify.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();
            let picked = {
                let mut pools = self.pools.lock().unwrap_or_else(|e| e.into_inner());
                let pool = pools.get_mut(&layer_name).expect("pool initialized");
                let pick_req = SlotPickRequest {
                    lib_root,
                    fixed_rel,
                    content_sha,
                    header_sha,
                    heavy_prefix_sha: heavy_prefix,
                    coalesce_short,
                };
                pool.affinity.pick_slot(&pick_req).and_then(|idx| {
                    let shared = lib_root.map(|root| ActiveSharedClaim {
                        lib_root: normalize_lib_root(root),
                        header_sha: header_sha.clone(),
                        heavy_prefix_sha: heavy_prefix.cloned(),
                    });
                    pool.affinity.acquire(idx, shared)?;
                    let slot_path = pool.slot_paths[idx].clone();
                    let needs_materialization = !pool.materialized[idx]
                        || pool.project.path != project.path
                        || !slot_path.is_dir();
                    Some((idx, slot_path, needs_materialization))
                })
            };
            if let Some(res) = picked {
                break res;
            }
            let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
                return Err(ApiError::server_error(
                    503,
                    "ephemeral_slots_busy",
                    true,
                    format!("all ephemeral slots for project {layer_name:?} are busy"),
                ));
            };
            if tokio::time::timeout(rem, &mut notified).await.is_err() {
                return Err(ApiError::server_error(
                    503,
                    "ephemeral_slots_busy",
                    true,
                    format!("all ephemeral slots for project {layer_name:?} are busy"),
                ));
            }
        };

        let slot_key = format!("__ephemeral__:{layer_name}:{slot_idx}");
        let lease = SlotLease {
            pools: Arc::clone(&self.pools),
            layer_name: layer_name.clone(),
            slot_idx,
            slot_key: slot_key.clone(),
            slot_path: slot_path.clone(),
            project_path: project.path.clone(),
        };

        if needs_mat {
            let fs_lock = self
                .slot_fs_locks
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .get(&slot_key)
                .cloned();
            let _g = match fs_lock {
                Some(ref m) => Some(m.lock().await),
                None => None,
            };
            let (pc, sp) = (project.clone(), slot_path.clone());
            let new_trie = tokio::task::spawn_blocking(move || {
                let _ = fs::remove_dir_all(&sp);
                materialize_cow_dir_with_trie(&pc, &sp, false)
            })
            .await
            .map_err(|e| {
                ApiError::server_error(
                    500,
                    "materialize_failed",
                    false,
                    format!("slot materialization join failed: {e}"),
                )
            })??;
            let mut pools = self.pools.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(pool) = pools.get_mut(&layer_name) {
                pool.slot_tries[slot_idx] = new_trie;
                pool.materialized[slot_idx] = true;
                pool.project = project.clone();
            }
        }
        Ok(lease)
    }

    #[allow(clippy::too_many_arguments)]
    async fn run_in_acquired_slot<T, F, Fut>(
        &self,
        slot_lease: SlotLease,
        rel_file: &RelPath,
        content: &str,
        content_sha: Sha256Hex,
        header_sha: Sha256Hex,
        heavy_affinity: Option<Sha256Hex>,
        deadline: Instant,
        lsp_pool: &LspPool,
        op: F,
    ) -> Result<T, ApiError>
    where
        F: FnOnce(Arc<LeanLspSession>) -> Fut,
        Fut: std::future::Future<Output = Result<T, ApiError>>,
    {
        let mut lsp_lease = lsp_pool
            .acquire_for_target(
                &slot_lease.slot_key,
                Some(slot_lease.layer_name.as_str()),
                Some(rel_file.as_str()),
                remaining_or_min(deadline),
            )
            .await?;
        let (layer_name, slot_idx, slot_path, project_path) = (
            slot_lease.layer_name.clone(),
            slot_lease.slot_idx,
            slot_lease.slot_path.clone(),
            slot_lease.project_path.clone(),
        );
        // Attach SlotLease to LspLease so SlotLease drops strictly AFTER LspLease releases!
        lsp_lease.attach_guard(slot_lease);
        let (session_gen, session) = (lsp_lease.session_gen(), Arc::clone(lsp_lease.session()));

        // Split ancestor spine in OverlayTrie before writing so we never mutate immutable layers.
        let cur_trie = self
            .pools
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(&layer_name)
            .map(|p| p.slot_tries[slot_idx].clone());
        if let Some(mut trie) = cur_trie
            && trie.is_beneath_symlink(rel_file.as_str())
        {
            let lp = BTreeMap::from([(layer_name.clone(), project_path.clone())]);
            let ops = trie.split_for_writable_paths(
                &BTreeSet::from([rel_file.as_str().to_owned()]),
                |lid, dir| list_layer_dir_from_map(&lp, lid, dir),
            );
            let sp = slot_path.clone();
            let res = tokio::task::spawn_blocking(move || apply_fs_ops(&sp, &ops, &lp)).await;
            if let Err(e) = res
                .map_err(|e| format!("{e}"))
                .and_then(|r| r.map_err(|e| format!("{e}")))
            {
                lsp_lease.release().await;
                return Err(ApiError::server_error(
                    500,
                    "ephemeral_split_failed",
                    false,
                    format!("failed splitting slot for {}: {e}", rel_file.as_str()),
                ));
            }
            if let Some(pool) = self
                .pools
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .get_mut(&layer_name)
            {
                pool.slot_tries[slot_idx] = trie;
            }
        }

        let target = match resolve_within_root_no_symlinks(&slot_path, rel_file, true) {
            Ok(p) => p,
            Err(e) => {
                lsp_lease.release().await;
                return Err(e);
            }
        };
        if let Err(e) = write_file_atomic(&target, content.as_bytes()) {
            lsp_lease.release().await;
            return Err(ApiError::server_error(
                500,
                "ephemeral_write_failed",
                false,
                format!("failed writing {}: {e}", rel_file.as_str()),
            ));
        }

        let mut cleanup = FileCleanupGuard {
            pools: Arc::clone(&self.pools),
            layer_name: layer_name.clone(),
            slot_idx,
            slot_path,
            project_path: project_path.clone(),
            allowed_ro: self.allowed_ro_roots_for(&project_path),
            rel_file: rel_file.clone(),
            target,
            armed: true,
        };

        let res = op(Arc::clone(&session)).await;
        let heavy_pfx = heavy_affinity.or_else(|| extract_heavy_body_prefix_sha256(content));

        if session.is_alive() && !session.needs_recycle() && session.has_open_file(rel_file).await {
            cleanup.disarm();
            if let Some(pool) = self
                .pools
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .get_mut(&layer_name)
                && let Some(slot) = pool.affinity.slots.get_mut(slot_idx)
                && slot.session_gen == session_gen
            {
                slot.open_files.insert(
                    rel_file.as_str().to_owned(),
                    OpenFileFingerprint {
                        content_sha,
                        header_sha,
                        heavy_prefix_sha: heavy_pfx,
                    },
                );
            }
        } else {
            cleanup.run_now();
            if session.needs_recycle()
                && let Some(pool) = self
                    .pools
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .get_mut(&layer_name)
            {
                pool.affinity.clear_or_mark_stale(slot_idx);
            }
        }

        lsp_lease.release().await;
        res
    }

    fn validate_ephemeral_target(
        project: &ProjectSpec,
        file_name: &str,
    ) -> Result<RelPath, ApiError> {
        let rel = RelPath::parse_writable(file_name)?;
        if has_base_module_olean(project, &rel) {
            return Err(ApiError::bad_request(
                "olean_shadow_conflict",
                format!(
                    "ephemeral file {:?} shadows compiled base module in project {:?}",
                    rel.as_str(),
                    project.name.as_str()
                ),
            ));
        }
        Ok(rel)
    }

    #[allow(clippy::too_many_arguments)]
    pub async fn check(
        &self,
        project: &ProjectSpec,
        content: &str,
        file_name: &str,
        timeout: Duration,
        include_error_goals: bool,
        max_error_goals: usize,
        check_gate: &CheckGate,
        lsp_pool: &LspPool,
    ) -> Result<Value, ApiError> {
        let t0 = Instant::now();
        let rel_file = Self::validate_ephemeral_target(project, file_name)?;
        let eff_eg = max_error_goals.clamp(1, 10);
        let content_sha = sha256_hex(content.as_bytes());
        let cache_key = CacheKey {
            project_name: project.name.as_str().to_owned(),
            project_path: project.path.clone(),
            rel_file: rel_file.as_str().to_owned(),
            content_sha256: content_sha.clone(),
            include_error_goals,
            max_error_goals: if include_error_goals { eff_eg } else { 0 },
        };
        if let Some(mut hit) = self
            .cache
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .get(&cache_key)
        {
            if let Some(m) = hit.as_object_mut() {
                m.insert("elapsed_ms".into(), json!(round_elapsed_ms(t0)));
                m.insert("lsp_elapsed_ms".into(), json!(0.0));
                m.insert("cache_hit".into(), json!(true));
                m.insert("cached".into(), json!(true));
            }
            return Ok(hit);
        }

        let header_sha = extract_import_header_sha256(content);
        let exec_timeout = timeout.max(Duration::from_millis(100));
        let queue_dl = Instant::now() + check_queue_budget(exec_timeout);
        // `coalesce_short = false` so concurrent `/v1/check` calls fan out across all workers!
        let slot_lease = self
            .acquire_slot(
                project,
                None,
                Some(rel_file.as_str()),
                &content_sha,
                &header_sha,
                None,
                false,
                queue_dl,
            )
            .await?;
        let _permit = check_gate.acquire(queue_dl).await?;
        let exec_dl = Instant::now() + exec_timeout;
        let rel_clone = rel_file.clone();
        let lsp_res = self
            .run_in_acquired_slot(
                slot_lease,
                &rel_file,
                content,
                content_sha,
                header_sha,
                None,
                exec_dl,
                lsp_pool,
                move |sess| async move {
                    sess.check(
                        &rel_clone,
                        remaining_or_min(exec_dl),
                        include_error_goals,
                        eff_eg,
                    )
                    .await
                },
            )
            .await?;

        let mut summary = summarize_check_results(&[lsp_res], t0.elapsed().as_secs_f64());
        if let Some(m) = summary.as_object_mut() {
            m.insert("project".into(), json!(project.name.as_str()));
            m.insert("base_layer".into(), json!(project.name.as_str()));
            m.insert("toolchain".into(), json!(project.toolchain));
            m.insert("file".into(), json!(rel_file.as_str()));
            m.insert("cache_hit".into(), json!(false));
            m.insert("cached".into(), json!(false));
        }
        self.cache
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .put(cache_key, summary.clone());
        Ok(summary)
    }

    #[allow(clippy::too_many_arguments)]
    pub async fn goal(
        &self,
        project: &ProjectSpec,
        content: &str,
        file_name: &str,
        line: OneBasedLine,
        col: Option<OneBasedCol>,
        timeout: Duration,
        check_gate: &CheckGate,
        lsp_pool: &LspPool,
    ) -> Result<Value, ApiError> {
        let t0 = Instant::now();
        let rel_file = Self::validate_ephemeral_target(project, file_name)?;
        let content_sha = sha256_hex(content.as_bytes());
        let header_sha = extract_import_header_sha256(content);
        let exec_timeout = timeout.max(Duration::from_millis(100));
        let queue_dl = Instant::now() + check_queue_budget(exec_timeout);
        let slot_lease = self
            .acquire_slot(
                project,
                None,
                Some(rel_file.as_str()),
                &content_sha,
                &header_sha,
                None,
                false,
                queue_dl,
            )
            .await?;
        let _permit = check_gate.acquire(queue_dl).await?;
        let exec_dl = Instant::now() + exec_timeout;
        let rel_clone = rel_file.clone();
        let fields = self
            .run_in_acquired_slot(
                slot_lease,
                &rel_file,
                content,
                content_sha,
                header_sha,
                None,
                exec_dl,
                lsp_pool,
                move |sess| async move {
                    let rem = remaining_or_min(exec_dl);
                    if let Some(c) = col {
                        let goals = sess.goal(&rel_clone, line, c, rem).await?;
                        Ok(json!({ "col": c.get(), "goals": goals, "goal_count": goals.len() }))
                    } else {
                        let (before, after) = sess.goal_for_line(&rel_clone, line, rem).await?;
                        Ok(json!({ "goals_before": before, "goals_after": after }))
                    }
                },
            )
            .await?;
        let mut resp = json!({
            "ok": true,
            "project": project.name.as_str(),
            "base_layer": project.name.as_str(),
            "toolchain": project.toolchain,
            "file": rel_file.as_str(),
            "line": line.get(),
            "elapsed_ms": round_elapsed_ms(t0),
        });
        if let (Some(dst), Some(src)) = (resp.as_object_mut(), fields.as_object()) {
            for (k, v) in src {
                dst.insert(k.clone(), v.clone());
            }
        }
        Ok(resp)
    }

    #[allow(clippy::too_many_arguments)]
    pub async fn check_shared_slot(
        &self,
        project: &ProjectSpec,
        lib_root: &str,
        caller_rel: &RelPath,
        content: &str,
        sticky_affinity: Option<Sha256Hex>,
        exec_timeout: Duration,
        include_error_goals: bool,
        max_error_goals: usize,
        check_gate: &CheckGate,
        lsp_pool: &LspPool,
    ) -> Result<LspCheckResult, ApiError> {
        let _ = shared_slot_relpath(lib_root, 0)?;
        let content_sha = sha256_hex(content.as_bytes());
        let header_sha = extract_import_header_sha256(content);
        let heavy_pfx = sticky_affinity.or_else(|| extract_heavy_body_prefix_sha256(content));
        let eff_eg = max_error_goals.clamp(1, 10);
        let queue_dl = Instant::now() + check_queue_budget(exec_timeout);

        let slot_lease = self
            .acquire_slot(
                project,
                Some(lib_root),
                None,
                &content_sha,
                &header_sha,
                heavy_pfx.as_ref(),
                true,
                queue_dl,
            )
            .await?;
        let slot_rel = shared_slot_relpath(lib_root, slot_lease.slot_idx)?;
        let _permit = check_gate.acquire(queue_dl).await?;
        let exec_dl = Instant::now() + exec_timeout;
        let slot_rel_op = slot_rel.clone();
        let mut res = self
            .run_in_acquired_slot(
                slot_lease,
                &slot_rel,
                content,
                content_sha,
                header_sha,
                heavy_pfx,
                exec_dl,
                lsp_pool,
                move |sess| async move {
                    sess.check(
                        &slot_rel_op,
                        remaining_or_min(exec_dl),
                        include_error_goals,
                        eff_eg,
                    )
                    .await
                },
            )
            .await?;

        let (slot_s, caller_s) = (slot_rel.as_str(), caller_rel.as_str());
        res.file = caller_s.to_owned();
        for d in &mut res.diagnostics {
            if d.file == slot_s || d.file.is_empty() {
                d.file = caller_s.to_owned();
            }
        }
        if let Some(ref mut egs) = res.error_goals {
            for eg in egs {
                if eg.file == slot_s || eg.file.is_empty() {
                    eg.file = caller_s.to_owned();
                }
            }
        }
        Ok(res)
    }

    #[allow(clippy::too_many_arguments)]
    pub async fn goal_shared_slot(
        &self,
        project: &ProjectSpec,
        lib_root: &str,
        content: &str,
        sticky_affinity: Option<Sha256Hex>,
        line: OneBasedLine,
        col: Option<OneBasedCol>,
        deadline: Instant,
        lsp_pool: &LspPool,
    ) -> Result<Value, ApiError> {
        let _ = shared_slot_relpath(lib_root, 0)?;
        let content_sha = sha256_hex(content.as_bytes());
        let header_sha = extract_import_header_sha256(content);
        let heavy_pfx = sticky_affinity.or_else(|| extract_heavy_body_prefix_sha256(content));
        let slot_lease = self
            .acquire_slot(
                project,
                Some(lib_root),
                None,
                &content_sha,
                &header_sha,
                heavy_pfx.as_ref(),
                true,
                deadline,
            )
            .await?;
        let slot_rel = shared_slot_relpath(lib_root, slot_lease.slot_idx)?;
        let slot_rel_op = slot_rel.clone();
        self.run_in_acquired_slot(
            slot_lease,
            &slot_rel,
            content,
            content_sha,
            header_sha,
            heavy_pfx,
            deadline,
            lsp_pool,
            move |sess| async move {
                let rem = remaining_or_min(deadline);
                if let Some(c) = col {
                    let goals = sess.goal(&slot_rel_op, line, c, rem).await?;
                    Ok(json!({ "col": c.get(), "goals": goals, "goal_count": goals.len() }))
                } else {
                    let (before, after) = sess.goal_for_line(&slot_rel_op, line, rem).await?;
                    Ok(json!({ "goals_before": before, "goals_after": after }))
                }
            },
        )
        .await
    }

    pub async fn evict_stale_layer_slots(
        &self,
        layer_name: &str,
        stickies: &[Sha256Hex],
        evict_all: bool,
        lsp_pool: &LspPool,
    ) -> usize {
        let targets: Vec<(usize, String)> = {
            let pools = self.pools.lock().unwrap_or_else(|e| e.into_inner());
            let Some(pool) = pools.get(layer_name) else {
                return 0;
            };
            pool.affinity
                .matching_slots(stickies, evict_all)
                .into_iter()
                .map(|(idx, _)| (idx, format!("__ephemeral__:{layer_name}:{idx}")))
                .collect()
        };
        let mut evicted = 0;
        for (idx, key) in targets {
            if lsp_pool.evict_or_mark_recycle(&key, true).await == EvictOutcome::EvictedIdle {
                evicted += 1;
            }
            if let Some(pool) = self
                .pools
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .get_mut(layer_name)
            {
                pool.affinity.clear_or_mark_stale(idx);
            }
        }
        evicted
    }

    pub async fn evict_workspace_sticky_slots(&self, ws_id: &str, lsp_pool: &LspPool) -> usize {
        let entries = self
            .ws_sticky_layers
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .remove(ws_id)
            .unwrap_or_default();
        let mut by_layer: BTreeMap<String, Vec<Sha256Hex>> = BTreeMap::new();
        for (_, (layer, sticky)) in entries {
            by_layer.entry(layer).or_default().push(sticky);
        }
        let mut total = 0;
        for (layer, stickies) in by_layer {
            total += self
                .evict_stale_layer_slots(&layer, &stickies, false, lsp_pool)
                .await;
        }
        total
    }

    pub async fn on_layer_removed(&self, layer_name: &str, lsp_pool: &LspPool) {
        {
            let mut map = self
                .ws_sticky_layers
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            map.retain(|_, inner| {
                inner.retain(|_, (l, _)| l != layer_name);
                !inner.is_empty()
            });
        }
        let (keys, base_dir) = {
            let mut pools = self.pools.lock().unwrap_or_else(|e| e.into_inner());
            let mut lookup = self.slot_lookup.lock().unwrap_or_else(|e| e.into_inner());
            let mut fs_locks = self.slot_fs_locks.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(pool) = pools.remove(layer_name) {
                let ks: Vec<String> = (0..pool.slot_paths.len())
                    .map(|i| format!("__ephemeral__:{layer_name}:{i}"))
                    .collect();
                for k in &ks {
                    lookup.remove(k);
                    fs_locks.remove(k);
                }
                (ks, Some(pool.base_dir))
            } else {
                (Vec::new(), None)
            }
        };
        for k in keys {
            lsp_pool.evict(&k, false, true).await;
        }
        if let Some(dir) = base_dir {
            let _ = tokio::task::spawn_blocking(move || fs::remove_dir_all(dir)).await;
        }
        self.cache
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .remove_layer(layer_name);
    }

    pub fn last_touch_ms(&self) -> u64 {
        monotonic_ms()
    }
}
