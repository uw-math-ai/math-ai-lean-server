//! Pure deterministic LSP pool state machine, 4-tier ephemeral slot affinity, and
//! `SessionGen` callback fencing.

use crate::types::{SessionGen, Sha256Hex, sha256_hex};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Metadata for a document currently open inside a warm LSP session.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OpenFileMeta {
    pub rel_path: String,
    pub content_sha256: Sha256Hex,
    pub header_sha256: Sha256Hex,
    pub last_used_ms: u64,
}

/// Pure state of a single entry in [`LspPoolState`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PoolEntry {
    pub busy: bool,
    pub session_gen: SessionGen,
    pub last_used_ms: u64,
    pub lru_seq: u64,
    pub pss_bytes: u64,
    pub open_files: Vec<OpenFileMeta>,
}

/// Decision produced by [`LspPoolState::acquire_decision`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AcquireAction {
    ReuseWarm {
        session_gen: SessionGen,
    },
    SpawnNew {
        session_gen: SessionGen,
        evict_victim: Option<(String, SessionGen)>,
    },
    WaitBusy,
}

/// Pure LRU-bounded LSP session pool state machine with monotonic [`SessionGen`] tokens.
#[derive(Debug, Clone)]
pub struct LspPoolState {
    max_sessions: usize,
    next_gen: SessionGen,
    next_seq: u64,
    entries: BTreeMap<String, PoolEntry>,
}

impl LspPoolState {
    pub fn new(max_sessions: usize) -> Self {
        Self {
            max_sessions: max_sessions.max(1),
            next_gen: SessionGen::new(1),
            next_seq: 1,
            entries: BTreeMap::new(),
        }
    }

    pub fn max_sessions(&self) -> usize {
        self.max_sessions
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

    fn insert_new_busy(&mut self, key: &str, now_ms: u64) -> SessionGen {
        let session_gen = self.alloc_gen();
        let lru_seq = self.alloc_seq();
        self.entries.insert(
            key.to_owned(),
            PoolEntry {
                busy: true,
                session_gen,
                last_used_ms: now_ms,
                lru_seq,
                pss_bytes: 0,
                open_files: Vec::new(),
            },
        );
        session_gen
    }

    /// Decide whether `key` can reuse a warm session, must spawn a new session (optionally
    /// evicting an LRU idle victim), or must wait because the session/pool is busy.
    pub fn acquire_decision(&mut self, key: &str, now_ms: u64) -> AcquireAction {
        if let Some(existing) = self.entries.get(key) {
            if existing.busy {
                return AcquireAction::WaitBusy;
            }
            let seq = self.alloc_seq();
            let entry = self.entries.get_mut(key).expect("key verified present");
            entry.busy = true;
            entry.last_used_ms = now_ms;
            entry.lru_seq = seq;
            return AcquireAction::ReuseWarm {
                session_gen: entry.session_gen,
            };
        }

        if self.entries.len() < self.max_sessions {
            let session_gen = self.insert_new_busy(key, now_ms);
            return AcquireAction::SpawnNew {
                session_gen,
                evict_victim: None,
            };
        }

        let victim = self
            .entries
            .iter()
            .filter(|(_, e)| !e.busy)
            .min_by(|(ka, ea), (kb, eb)| ea.lru_seq.cmp(&eb.lru_seq).then_with(|| ka.cmp(kb)))
            .map(|(k, e)| (k.clone(), e.session_gen));

        let Some((victim_key, victim_gen)) = victim else {
            return AcquireAction::WaitBusy;
        };

        self.entries.remove(&victim_key);
        let session_gen = self.insert_new_busy(key, now_ms);
        AcquireAction::SpawnNew {
            session_gen,
            evict_victim: Some((victim_key, victim_gen)),
        }
    }

    /// Returns `true` iff `key` is currently backed by generation `session_gen`.
    /// Fences all asynchronous `on_close` / watchdog / recycle callbacks against ABA races.
    pub fn is_current_gen(&self, key: &str, session_gen: SessionGen) -> bool {
        self.entries
            .get(key)
            .is_some_and(|e| e.session_gen == session_gen)
    }

    /// Acquire an idle session for internal maintenance (e.g. watchdog idle-file sweep or
    /// scheduler `didClose`) without modifying `last_used_ms` or `lru_seq`.
    pub fn acquire_for_maintenance(&mut self, key: &str) -> Option<SessionGen> {
        let entry = self.entries.get_mut(key)?;
        if entry.busy {
            return None;
        }
        entry.busy = true;
        Some(entry.session_gen)
    }

    /// Release a previously acquired session. If `needs_recycle` is true, the entry is removed.
    pub fn release(
        &mut self,
        key: &str,
        session_gen: SessionGen,
        now_ms: u64,
        needs_recycle: bool,
    ) -> bool {
        if !self.is_current_gen(key, session_gen) {
            return false;
        }
        if needs_recycle {
            self.entries.remove(key);
            return true;
        }
        let seq = self.alloc_seq();
        if let Some(entry) = self.entries.get_mut(key) {
            entry.busy = false;
            entry.last_used_ms = now_ms;
            entry.lru_seq = seq;
            return true;
        }
        false
    }

    /// Release a session after internal maintenance without mutating `last_used_ms` or `lru_seq`.
    pub fn release_preserving_lru(
        &mut self,
        key: &str,
        session_gen: SessionGen,
        needs_recycle: bool,
    ) -> bool {
        if !self.is_current_gen(key, session_gen) {
            return false;
        }
        if needs_recycle {
            self.entries.remove(key);
            return true;
        }
        if let Some(entry) = self.entries.get_mut(key) {
            entry.busy = false;
            return true;
        }
        false
    }

    pub fn update_pss(&mut self, key: &str, session_gen: SessionGen, pss_bytes: u64) -> bool {
        self.entries
            .get_mut(key)
            .filter(|e| e.session_gen == session_gen)
            .map(|e| e.pss_bytes = pss_bytes)
            .is_some()
    }

    pub fn set_open_files(
        &mut self,
        key: &str,
        session_gen: SessionGen,
        open_files: Vec<OpenFileMeta>,
    ) -> bool {
        self.entries
            .get_mut(key)
            .filter(|e| e.session_gen == session_gen)
            .map(|e| e.open_files = open_files)
            .is_some()
    }

    pub fn evict(&mut self, key: &str, only_if_idle: bool) -> Option<SessionGen> {
        let can_evict = self
            .entries
            .get(key)
            .is_some_and(|e| !only_if_idle || !e.busy);
        can_evict
            .then(|| self.entries.remove(key).map(|e| e.session_gen))
            .flatten()
    }

    /// Evict all idle sessions idle for at least `max_idle_ms` at timestamp `now_ms`.
    pub fn evict_idle_older_than(
        &mut self,
        now_ms: u64,
        max_idle_ms: u64,
    ) -> Vec<(String, SessionGen)> {
        let stale: Vec<(String, SessionGen)> = self
            .entries
            .iter()
            .filter(|(_, e)| !e.busy && now_ms.saturating_sub(e.last_used_ms) >= max_idle_ms)
            .map(|(k, e)| (k.clone(), e.session_gen))
            .collect();
        for (k, _) in &stale {
            self.entries.remove(k);
        }
        stale
    }

    /// Evict the single idle session with largest `pss_bytes` (tie-broken by oldest `lru_seq`).
    pub fn evict_largest_idle(&mut self) -> Option<(String, SessionGen, u64)> {
        let victim = self
            .entries
            .iter()
            .filter(|(_, e)| !e.busy)
            .max_by(|(ka, ea), (kb, eb)| {
                ea.pss_bytes
                    .cmp(&eb.pss_bytes)
                    .then_with(|| eb.lru_seq.cmp(&ea.lru_seq))
                    .then_with(|| kb.cmp(ka))
            })
            .map(|(k, e)| (k.clone(), e.session_gen, e.pss_bytes))?;
        self.entries.remove(&victim.0);
        Some(victim)
    }

    /// Return idle `(key, pss_bytes)` pairs sorted descending by PSS for pre-build shedding.
    pub fn idle_sessions_by_pss_desc(&self) -> Vec<(String, u64)> {
        let mut out: Vec<(String, u64)> = self
            .entries
            .iter()
            .filter(|(_, e)| !e.busy)
            .map(|(k, e)| (k.clone(), e.pss_bytes))
            .collect();
        out.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        out
    }

    pub fn entry(&self, key: &str) -> Option<&PoolEntry> {
        self.entries.get(key)
    }

    /// Return `(warm_count, busy_count)`.
    pub fn stats(&self) -> (usize, usize) {
        (
            self.entries.len(),
            self.entries.values().filter(|e| e.busy).count(),
        )
    }
}

/// Safe cleanup decision when an ephemeral slot file closes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CloseFileAction {
    /// Callback came from an evicted or restarted LSP generation: ignore completely.
    IgnoreStaleGen,
    /// File is part of the base-seeded layer sources: restore clean base content, never unlink.
    RestoreFromBase,
    /// Ephemeral scratch file from the current active generation: safe to unlink and prune.
    UnlinkAndPrune,
}

/// Minimum line count above which a Lean file is treated as a heavy-prefix file whose
/// in-file incremental elaboration snapshot should not be clobbered by a *different* heavy
/// file sharing the same import header when an unused slot is available.
pub const HEAVY_BODY_PREFIX_MIN_LINES: usize = 250;

/// Fixed leading line count hashed by [`extract_heavy_body_prefix_sha256`].
/// Using a fixed prefix length (instead of `lines.len() / 2`) keeps the fingerprint 100%
/// invariant when an agent appends or edits proofs below line 160!
pub const HEAVY_BODY_PREFIX_FIXED_LINES: usize = 160;

/// Compute a deterministic SHA-256 fingerprint of a heavy Lean file's leading fixed prefix
/// (`>= 250` total lines, hashing the first `160` lines).
/// Returns `None` for short files (`< 250` lines) so short files coalesce onto a single warm
/// `SharedHeaderSlot` worker without extra memory overhead.
pub fn extract_heavy_body_prefix_sha256(content: &str) -> Option<Sha256Hex> {
    let lines: Vec<&str> = content.lines().collect();
    if lines.len() < HEAVY_BODY_PREFIX_MIN_LINES {
        return None;
    }
    let prefix = lines[..HEAVY_BODY_PREFIX_FIXED_LINES].join("\n");
    Some(sha256_hex(prefix.as_bytes()))
}

#[derive(Debug, Clone)]
struct EphemeralSlotMeta {
    busy: bool,
    pending_reset: bool,
    session_gen: SessionGen,
    last_used_ms: u64,
    lru_seq: u64,
    active_shared_header: Option<(String, Sha256Hex, Option<Sha256Hex>)>,
    /// `rel_path -> (content_sha256, header_sha256, heavy_prefix_sha256)`
    open_files: BTreeMap<String, (Sha256Hex, Sha256Hex, Option<Sha256Hex>)>,
}

/// Pure 4-tier ephemeral slot affinity and generation-fenced close-action state machine.
#[derive(Debug, Clone)]
pub struct EphemeralAffinityState {
    slots: Vec<EphemeralSlotMeta>,
    next_seq: u64,
}

impl EphemeralAffinityState {
    pub fn new(slot_count: usize) -> Self {
        let count = slot_count.max(1);
        let slots = (0..count)
            .map(|i| EphemeralSlotMeta {
                busy: false,
                pending_reset: false,
                session_gen: SessionGen::new(1),
                last_used_ms: 0,
                lru_seq: i as u64,
                active_shared_header: None,
                open_files: BTreeMap::new(),
            })
            .collect();
        Self {
            slots,
            next_seq: count as u64,
        }
    }

    pub fn slot_count(&self) -> usize {
        self.slots.len()
    }

    pub fn slot_gen(&self, slot_idx: usize) -> Option<SessionGen> {
        self.slots.get(slot_idx).map(|s| s.session_gen)
    }

    fn alloc_seq(&mut self) -> u64 {
        let s = self.next_seq;
        self.next_seq = self.next_seq.saturating_add(1);
        s
    }

    fn pick_mru_matching_idx(
        &self,
        pred: impl Fn(usize, &EphemeralSlotMeta) -> bool,
    ) -> Option<usize> {
        self.slots
            .iter()
            .enumerate()
            .filter(|(idx, s)| !s.busy && pred(*idx, s))
            .max_by(|(ia, sa), (ib, sb)| sa.lru_seq.cmp(&sb.lru_seq).then_with(|| ib.cmp(ia)))
            .map(|(idx, _)| idx)
    }

    fn pick_lru_matching_idx(
        &self,
        pred: impl Fn(usize, &EphemeralSlotMeta) -> bool,
    ) -> Option<usize> {
        self.slots
            .iter()
            .enumerate()
            .filter(|(idx, s)| !s.busy && pred(*idx, s))
            .min_by(|(ia, sa), (ib, sb)| sa.lru_seq.cmp(&sb.lru_seq).then_with(|| ia.cmp(ib)))
            .map(|(idx, _)| idx)
    }

    fn pick_mru_matching(&self, pred: impl Fn(&EphemeralSlotMeta) -> bool) -> Option<usize> {
        self.pick_mru_matching_idx(|_, s| pred(s))
    }

    /// Select the best idle slot using strict 4-tier affinity:
    /// 1. Exact `(rel_file, content_sha256)` match (0 ms for `check` -> `goal`)
    /// 2. Same `(rel_file, header_sha256)` match (ranged `didChange` preserves warm imports)
    /// 3. Any open file matching `header_sha256`
    /// 4. LRU idle slot
    pub fn pick_idle_slot(
        &self,
        rel_file: &str,
        content_sha256: &Sha256Hex,
        header_sha256: &Sha256Hex,
    ) -> Option<usize> {
        self.pick_mru_matching(|s| {
            s.open_files
                .get(rel_file)
                .is_some_and(|(c, _, _)| c == content_sha256)
        })
        .or_else(|| {
            self.pick_mru_matching(|s| {
                s.open_files
                    .get(rel_file)
                    .is_some_and(|(_, h, _)| h == header_sha256)
            })
        })
        .or_else(|| {
            self.pick_mru_matching(|s| s.open_files.values().any(|(_, h, _)| h == header_sha256))
        })
        .or_else(|| {
            self.slots
                .iter()
                .enumerate()
                .filter(|(_, s)| !s.busy)
                .min_by(|(ia, sa), (ib, sb)| sa.lru_seq.cmp(&sb.lru_seq).then_with(|| ia.cmp(ib)))
                .map(|(idx, _)| idx)
        })
    }

    /// Select the best idle slot for a `SharedHeaderSlot` check under `lib_root`:
    /// 1. Exact `(shared_slot_relpath(lib_root, slot_idx), content_sha256)` match per slot
    /// 2. Same `(shared_slot_relpath(lib_root, slot_idx), header_sha256)` match per slot
    /// 3. Any open file scoped under `<lib_root>/` matching `header_sha256`
    /// 4. LRU idle slot
    pub fn pick_idle_shared_slot(
        &self,
        lib_root: &str,
        content_sha256: &Sha256Hex,
        header_sha256: &Sha256Hex,
    ) -> Option<usize> {
        let trimmed = lib_root.trim().trim_matches('/');
        let slot_rel = |idx: usize| -> String {
            if trimmed.is_empty() || trimmed == "." {
                format!("__ls_slot_{idx}.lean")
            } else {
                format!("{trimmed}/__ls_slot_{idx}.lean")
            }
        };
        let lib_prefix = if trimmed.is_empty() || trimmed == "." {
            None
        } else {
            Some(format!("{trimmed}/"))
        };

        self.pick_mru_matching_idx(|idx, s| {
            let rel = slot_rel(idx);
            s.open_files
                .get(&rel)
                .is_some_and(|(c, _, _)| c == content_sha256)
        })
        .or_else(|| {
            self.pick_mru_matching_idx(|idx, s| {
                let rel = slot_rel(idx);
                s.open_files
                    .get(&rel)
                    .is_some_and(|(_, h, _)| h == header_sha256)
            })
        })
        .or_else(|| {
            self.pick_mru_matching(|s| {
                s.open_files.iter().any(|(rel, (_, h, _))| {
                    h == header_sha256
                        && match &lib_prefix {
                            Some(pfx) => rel.starts_with(pfx),
                            None => !rel.contains('/'),
                        }
                })
            })
        })
        .or_else(|| {
            self.slots
                .iter()
                .enumerate()
                .filter(|(_, s)| !s.busy)
                .min_by(|(ia, sa), (ib, sb)| sa.lru_seq.cmp(&sb.lru_seq).then_with(|| ia.cmp(ib)))
                .map(|(idx, _)| idx)
        })
    }

    /// Returns `true` if any currently busy slot is already warming or serving
    /// `(lib_root, header_sha256)` (optionally restricted to matching `heavy_prefix_sha256`).
    pub fn has_busy_shared_header(&self, lib_root: &str, header_sha256: &Sha256Hex) -> bool {
        self.has_busy_shared_header_for_prefix(lib_root, header_sha256, None)
    }

    fn has_busy_shared_header_for_prefix(
        &self,
        lib_root: &str,
        header_sha256: &Sha256Hex,
        heavy_prefix_sha256: Option<&Sha256Hex>,
    ) -> bool {
        let norm_root = normalize_shared_lib_root(lib_root);
        let lib_prefix = if norm_root.is_empty() {
            None
        } else {
            Some(format!("{norm_root}/"))
        };
        self.slots.iter().enumerate().any(|(idx, s)| {
            if !s.busy {
                return false;
            }
            if s.active_shared_header.as_ref().is_some_and(|(r, h, p)| {
                r == &norm_root
                    && h == header_sha256
                    && match heavy_prefix_sha256 {
                        Some(want) => p.as_ref() == Some(want),
                        None => true,
                    }
            }) {
                return true;
            }
            let slot_rel = if norm_root.is_empty() {
                format!("__ls_slot_{idx}.lean")
            } else {
                format!("{norm_root}/__ls_slot_{idx}.lean")
            };
            if s.open_files.get(&slot_rel).is_some_and(|(_, h, p)| {
                h == header_sha256
                    && match heavy_prefix_sha256 {
                        Some(want) => p.as_ref() == Some(want),
                        None => true,
                    }
            }) {
                return true;
            }
            heavy_prefix_sha256.is_none()
                && s.open_files.iter().any(|(rel, (_, h, _))| {
                    h == header_sha256
                        && match &lib_prefix {
                            Some(pfx) => rel.starts_with(pfx),
                            None => !rel.contains('/'),
                        }
                })
        })
    }

    /// Single-flight + warm-header coalescing shared-slot picker (short-file convenience wrapper).
    pub fn pick_shared_slot_coalesced(
        &self,
        lib_root: &str,
        content_sha256: &Sha256Hex,
        header_sha256: &Sha256Hex,
    ) -> Option<usize> {
        self.pick_shared_slot_for_file(lib_root, content_sha256, header_sha256, None)
    }

    /// Heavy-prefix-preserving + single-flight coalescing shared-slot picker:
    /// 1. Idle exact `(shared_slot_relpath(lib_root, idx), content_sha256)` match (0 ms)
    /// 2. If `heavy_prefix_sha256` is `Some(pfx)`:
    ///    - Idle slot already holding `(slot_rel, header_sha256, Some(pfx))` (preserves full
    ///      in-file incremental elaboration prefix on 1,000–4,000 line files!).
    ///    - Single-flight wait if a busy slot is already serving that exact `(header, pfx)`.
    ///    - Prefer an empty/unused idle slot before clobbering another active heavy file's warm
    ///      body prefix!
    /// 3. Idle `(slot_rel, header_sha256)` match (warm header reuse for short files or when all
    ///    slots are occupied).
    /// 4. Short-file single-flight coalescing (`heavy_prefix_sha256.is_none()` and a busy slot is
    ///    already warming/serving `(lib_root, header_sha256)`).
    /// 5. LRU idle slot.
    pub fn pick_shared_slot_for_file(
        &self,
        lib_root: &str,
        content_sha256: &Sha256Hex,
        header_sha256: &Sha256Hex,
        heavy_prefix_sha256: Option<&Sha256Hex>,
    ) -> Option<usize> {
        let norm_root = normalize_shared_lib_root(lib_root);
        let slot_rel = |idx: usize| -> String {
            if norm_root.is_empty() {
                format!("__ls_slot_{idx}.lean")
            } else {
                format!("{norm_root}/__ls_slot_{idx}.lean")
            }
        };
        let lib_prefix = if norm_root.is_empty() {
            None
        } else {
            Some(format!("{norm_root}/"))
        };

        // Tier 1: exact content match (0 ms check -> goal)
        if let Some(idx) = self.pick_mru_matching_idx(|idx, s| {
            let rel = slot_rel(idx);
            s.open_files
                .get(&rel)
                .is_some_and(|(c, _, _)| c == content_sha256)
        }) {
            return Some(idx);
        }

        // Tier 2: heavy-file exact (header, body-prefix) preservation
        if let Some(want_pfx) = heavy_prefix_sha256 {
            if let Some(idx) = self.pick_mru_matching_idx(|idx, s| {
                let rel = slot_rel(idx);
                s.open_files
                    .get(&rel)
                    .is_some_and(|(_, h, p)| h == header_sha256 && p.as_ref() == Some(want_pfx))
            }) {
                return Some(idx);
            }
            if self.has_busy_shared_header_for_prefix(lib_root, header_sha256, Some(want_pfx)) {
                return None;
            }
            if let Some(empty_idx) = self
                .slots
                .iter()
                .enumerate()
                .filter(|(_, s)| !s.busy && s.open_files.is_empty())
                .min_by(|(ia, sa), (ib, sb)| sa.lru_seq.cmp(&sb.lru_seq).then_with(|| ia.cmp(ib)))
                .map(|(idx, _)| idx)
            {
                return Some(empty_idx);
            }
        }

        // Tier 3: idle slot with matching header.
        // For heavy files (when all slots are occupied), evict the *LRU* matching-header slot so
        // we never clobber the hottest active agent's warm body prefix; for short files, reuse
        // the *MRU* matching-header slot so short files coalesce tightly onto one warm worker!
        let tier3_exact = |idx: usize, s: &EphemeralSlotMeta| {
            let rel = slot_rel(idx);
            s.open_files
                .get(&rel)
                .is_some_and(|(_, h, _)| h == header_sha256)
        };
        if let Some(idx) = if heavy_prefix_sha256.is_some() {
            self.pick_lru_matching_idx(tier3_exact)
        } else {
            self.pick_mru_matching_idx(tier3_exact)
        } {
            return Some(idx);
        }
        let tier3_scoped = |_idx: usize, s: &EphemeralSlotMeta| {
            s.open_files.iter().any(|(rel, (_, h, _))| {
                h == header_sha256
                    && match &lib_prefix {
                        Some(pfx) => rel.starts_with(pfx),
                        None => !rel.contains('/'),
                    }
            })
        };
        if let Some(idx) = if heavy_prefix_sha256.is_some() {
            self.pick_lru_matching_idx(tier3_scoped)
        } else {
            self.pick_mru_matching_idx(tier3_scoped)
        } {
            return Some(idx);
        }

        // Tier 3.5: short-file single-flight coalescing
        if heavy_prefix_sha256.is_none() && self.has_busy_shared_header(lib_root, header_sha256) {
            return None;
        }

        // Tier 4: LRU idle slot
        self.slots
            .iter()
            .enumerate()
            .filter(|(_, s)| !s.busy)
            .min_by(|(ia, sa), (ib, sb)| sa.lru_seq.cmp(&sb.lru_seq).then_with(|| ia.cmp(ib)))
            .map(|(idx, _)| idx)
    }

    pub fn acquire_slot(&mut self, slot_idx: usize, now_ms: u64) -> Option<SessionGen> {
        if self.slots.get(slot_idx).is_none_or(|s| s.busy) {
            return None;
        }
        let seq = self.alloc_seq();
        let slot = &mut self.slots[slot_idx];
        slot.busy = true;
        slot.active_shared_header = None;
        slot.last_used_ms = now_ms;
        slot.lru_seq = seq;
        Some(slot.session_gen)
    }

    /// Acquire `slot_idx` for a `SharedHeaderSlot` request, recording `(lib_root, header_sha256)`
    /// as in-flight so concurrent requests with the identical header coalesce onto this slot
    /// rather than thundering-herd spawning duplicate cold workers.
    pub fn acquire_shared_slot(
        &mut self,
        slot_idx: usize,
        lib_root: &str,
        header_sha256: Sha256Hex,
        now_ms: u64,
    ) -> Option<SessionGen> {
        self.acquire_shared_slot_with_prefix(slot_idx, lib_root, header_sha256, None, now_ms)
    }

    /// Acquire `slot_idx` for a `SharedHeaderSlot` request, recording `(lib_root, header_sha256,
    /// heavy_prefix_sha256)` as in-flight so concurrent requests targeting the same short header
    /// or the same heavy file coalesce without clobbering distinct heavy files' body prefixes.
    pub fn acquire_shared_slot_with_prefix(
        &mut self,
        slot_idx: usize,
        lib_root: &str,
        header_sha256: Sha256Hex,
        heavy_prefix_sha256: Option<Sha256Hex>,
        now_ms: u64,
    ) -> Option<SessionGen> {
        if self.slots.get(slot_idx).is_none_or(|s| s.busy) {
            return None;
        }
        let seq = self.alloc_seq();
        let slot = &mut self.slots[slot_idx];
        slot.busy = true;
        slot.active_shared_header = Some((
            normalize_shared_lib_root(lib_root),
            header_sha256,
            heavy_prefix_sha256,
        ));
        slot.last_used_ms = now_ms;
        slot.lru_seq = seq;
        Some(slot.session_gen)
    }

    pub fn release_slot(&mut self, slot_idx: usize, now_ms: u64) {
        if slot_idx >= self.slots.len() {
            return;
        }
        let seq = self.alloc_seq();
        let slot = &mut self.slots[slot_idx];
        slot.busy = false;
        slot.active_shared_header = None;
        if slot.pending_reset {
            slot.pending_reset = false;
            slot.session_gen = slot.session_gen.next();
            slot.open_files.clear();
            slot.last_used_ms = now_ms;
            slot.lru_seq = 0;
        } else {
            slot.last_used_ms = now_ms;
            slot.lru_seq = seq;
        }
    }

    /// Advance the slot's [`SessionGen`] and clear open-file cache upon LSP eviction/restart.
    pub fn reset_slot_session(&mut self, slot_idx: usize, new_gen: SessionGen) -> bool {
        let Some(slot) = self.slots.get_mut(slot_idx) else {
            return false;
        };
        slot.pending_reset = false;
        slot.session_gen = new_gen;
        slot.open_files.clear();
        true
    }

    /// Return `(slot_idx, lru_seq)` for the most-recently-used slot currently holding
    /// `heavy_prefix_sha256` (in `open_files` or in-flight `active_shared_header`).
    pub fn has_heavy_prefix_slot(&self, heavy_prefix_sha256: &Sha256Hex) -> Option<(usize, u64)> {
        self.slots
            .iter()
            .enumerate()
            .filter(|(_, s)| {
                !s.pending_reset
                    && (s
                        .active_shared_header
                        .as_ref()
                        .is_some_and(|(_, _, p)| p.as_ref() == Some(heavy_prefix_sha256))
                        || s.open_files
                            .values()
                            .any(|(_, _, p)| p.as_ref() == Some(heavy_prefix_sha256)))
            })
            .max_by(|(ia, sa), (ib, sb)| sa.lru_seq.cmp(&sb.lru_seq).then_with(|| ia.cmp(ib)))
            .map(|(idx, s)| (idx, s.lru_seq))
    }

    /// Return the highest `lru_seq` among slots currently holding `heavy_prefix_sha256`
    /// (in `open_files` or in-flight `active_shared_header`).
    pub fn has_heavy_prefix(&self, heavy_prefix_sha256: &Sha256Hex) -> Option<u64> {
        self.has_heavy_prefix_slot(heavy_prefix_sha256)
            .map(|(_, seq)| seq)
    }

    /// Return indices of idle slots that hold any of `sticky_affinities` (or any non-empty
    /// open-file cache when `all_idle` is `true`).
    pub fn matching_idle_slots(
        &self,
        sticky_affinities: &[Sha256Hex],
        all_idle: bool,
    ) -> Vec<usize> {
        self.matching_slots(sticky_affinities, all_idle)
            .into_iter()
            .filter_map(|(idx, busy)| (!busy).then_some(idx))
            .collect()
    }

    /// Return `(slot_idx, is_busy)` for all slots (idle or busy) holding any of
    /// `sticky_affinities` (in `open_files` or in-flight `active_shared_header`), or all
    /// slots in this layer (including 0-doc watchdogs) when `all_slots` is `true`.
    pub fn matching_slots(
        &self,
        sticky_affinities: &[Sha256Hex],
        all_slots: bool,
    ) -> Vec<(usize, bool)> {
        self.slots
            .iter()
            .enumerate()
            .filter(|(_, s)| {
                if all_slots {
                    return true;
                }
                s.active_shared_header.as_ref().is_some_and(|(_, _, p)| {
                    p.as_ref().is_some_and(|h| sticky_affinities.contains(h))
                }) || s
                    .open_files
                    .values()
                    .any(|(_, _, p)| p.as_ref().is_some_and(|h| sticky_affinities.contains(h)))
            })
            .map(|(idx, s)| (idx, s.busy))
            .collect()
    }

    /// Clear cached open-file metadata on an idle slot whose LSP session was evicted.
    pub fn clear_idle_slot(&mut self, slot_idx: usize) -> bool {
        let Some(slot) = self.slots.get_mut(slot_idx) else {
            return false;
        };
        if slot.busy {
            return false;
        }
        slot.pending_reset = false;
        slot.session_gen = slot.session_gen.next();
        slot.open_files.clear();
        slot.active_shared_header = None;
        slot.lru_seq = 0;
        true
    }

    /// Clear cached open-file metadata immediately if `slot_idx` is idle; if currently busy,
    /// mark `pending_reset` so `release_slot` clears it strictly *after* the active lease's
    /// `LspLease` finishes `close()` and runs `on_close` cleanup under the old `SessionGen`.
    pub fn clear_or_mark_stale_slot(&mut self, slot_idx: usize) -> bool {
        let Some(slot) = self.slots.get_mut(slot_idx) else {
            return false;
        };
        if !slot.busy {
            slot.pending_reset = false;
            slot.session_gen = slot.session_gen.next();
            slot.open_files.clear();
            slot.active_shared_header = None;
            slot.lru_seq = 0;
            true
        } else {
            slot.pending_reset = true;
            false
        }
    }

    pub fn record_open_file(
        &mut self,
        slot_idx: usize,
        session_gen: SessionGen,
        rel_file: String,
        content_sha256: Sha256Hex,
        header_sha256: Sha256Hex,
    ) -> bool {
        self.record_open_file_with_prefix(
            slot_idx,
            session_gen,
            rel_file,
            content_sha256,
            header_sha256,
            None,
        )
    }

    pub fn record_open_file_with_prefix(
        &mut self,
        slot_idx: usize,
        session_gen: SessionGen,
        rel_file: String,
        content_sha256: Sha256Hex,
        header_sha256: Sha256Hex,
        heavy_prefix_sha256: Option<Sha256Hex>,
    ) -> bool {
        let Some(slot) = self.slots.get_mut(slot_idx) else {
            return false;
        };
        if slot.session_gen != session_gen {
            return false;
        }
        slot.open_files.insert(
            rel_file,
            (content_sha256, header_sha256, heavy_prefix_sha256),
        );
        true
    }

    pub fn record_closed_file(
        &mut self,
        slot_idx: usize,
        session_gen: SessionGen,
        rel_file: &str,
    ) -> bool {
        let Some(slot) = self.slots.get_mut(slot_idx) else {
            return false;
        };
        slot.session_gen == session_gen && slot.open_files.remove(rel_file).is_some()
    }

    /// Generation-fenced decision for whether an `on_close` callback may unlink `rel_file`.
    pub fn can_unlink_on_close(
        &self,
        slot_idx: usize,
        callback_gen: SessionGen,
        _rel_file: &str,
        is_base_seeded: bool,
    ) -> CloseFileAction {
        let Some(slot) = self.slots.get(slot_idx) else {
            return CloseFileAction::IgnoreStaleGen;
        };
        if slot.session_gen != callback_gen {
            return CloseFileAction::IgnoreStaleGen;
        }
        if is_base_seeded {
            CloseFileAction::RestoreFromBase
        } else {
            CloseFileAction::UnlinkAndPrune
        }
    }
}

fn normalize_shared_lib_root(lib_root: &str) -> String {
    let trimmed = lib_root.trim().trim_matches('/');
    if trimmed.is_empty() || trimmed == "." {
        String::new()
    } else {
        trimmed.to_owned()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn heavy_prefix_files_avoid_clobbering_while_short_files_coalesce() {
        let hdr = sha256_hex(b"import Mathlib\nimport P2M.Util\n");
        let short_a = "import Mathlib\nimport P2M.Util\ntheorem a : True := trivial\n";
        assert!(extract_heavy_body_prefix_sha256(short_a).is_none());

        let mut heavy_a = String::from("import Mathlib\nimport P2M.Util\n");
        let mut heavy_b = String::from("import Mathlib\nimport P2M.Util\n");
        for i in 0..300 {
            heavy_a.push_str(&format!("lemma a_{i} : True := trivial\n"));
            heavy_b.push_str(&format!("lemma b_{i} : True := trivial\n"));
        }
        let pfx_a = extract_heavy_body_prefix_sha256(&heavy_a).expect("heavy A prefix");
        let pfx_b = extract_heavy_body_prefix_sha256(&heavy_b).expect("heavy B prefix");
        assert_ne!(pfx_a, pfx_b);

        let mut heavy_a_edit = heavy_a.clone();
        heavy_a_edit.push_str("theorem tail_a : True := by sorry\n");
        assert_eq!(
            extract_heavy_body_prefix_sha256(&heavy_a_edit),
            Some(pfx_a.clone())
        );

        let mut state = EphemeralAffinityState::new(3);
        let c_a = sha256_hex(heavy_a.as_bytes());
        let c_a2 = sha256_hex(heavy_a_edit.as_bytes());
        let c_b = sha256_hex(heavy_b.as_bytes());

        // Heavy A takes slot 0 and finishes
        let s_a = state
            .pick_shared_slot_for_file("P2M", &c_a, &hdr, Some(&pfx_a))
            .unwrap();
        assert_eq!(s_a, 0);
        let gen_a = state
            .acquire_shared_slot_with_prefix(s_a, "P2M", hdr.clone(), Some(pfx_a.clone()), 10)
            .unwrap();
        state.record_open_file_with_prefix(
            s_a,
            gen_a,
            "P2M/__ls_slot_0.lean".to_owned(),
            c_a,
            hdr.clone(),
            Some(pfx_a.clone()),
        );
        state.release_slot(s_a, 20);

        // Heavy B (same header, different heavy prefix) takes unused slot 1 instead of clobbering slot 0!
        let s_b = state
            .pick_shared_slot_for_file("P2M", &c_b, &hdr, Some(&pfx_b))
            .unwrap();
        assert_eq!(s_b, 1);
        let gen_b = state
            .acquire_shared_slot_with_prefix(s_b, "P2M", hdr.clone(), Some(pfx_b.clone()), 30)
            .unwrap();
        state.record_open_file_with_prefix(
            s_b,
            gen_b,
            "P2M/__ls_slot_1.lean".to_owned(),
            c_b,
            hdr.clone(),
            Some(pfx_b.clone()),
        );
        state.release_slot(s_b, 40);

        // Edited Heavy A returns to slot 0 (preserving its full incremental elaboration prefix!)
        let s_a2 = state
            .pick_shared_slot_for_file("P2M", &c_a2, &hdr, Some(&pfx_a))
            .unwrap();
        assert_eq!(s_a2, 0);

        // Meanwhile short files still coalesce onto a single busy slot!
        let mut short_state = EphemeralAffinityState::new(3);
        let c_s1 = sha256_hex(short_a.as_bytes());
        let c_s2 = sha256_hex(b"import Mathlib\nimport P2M.Util\ntheorem b : True := trivial\n");
        let s0 = short_state
            .pick_shared_slot_for_file("P2M", &c_s1, &hdr, None)
            .unwrap();
        short_state
            .acquire_shared_slot_with_prefix(s0, "P2M", hdr.clone(), None, 10)
            .unwrap();
        assert_eq!(
            short_state.pick_shared_slot_for_file("P2M", &c_s2, &hdr, None),
            None
        );
    }
}
