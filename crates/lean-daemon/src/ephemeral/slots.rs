//! Ephemeral slot pool materialization, affinity acquisition, and check/goal/hover/definition handlers.

use super::cleanup::EphemeralFileCleanupGuard;
use super::{
    CacheKey, EphemeralManager, EphemeralSlotInfo, LayerSlotPool, SlotLease, remaining_or_min,
    round_elapsed_ms,
};
use crate::config::ProjectSpec;
use crate::host::monotonic_ms;
use crate::lsp_proc::{
    DefinitionResult, HoverResult, LeanLspSession, LspCheckResult, summarize_check_results,
};
use crate::pool::{CheckGate, LspPool};
use crate::projects::{has_base_module_olean, materialize_cow_dir_with_trie};
use crate::sandbox::{
    apply_fs_ops, list_layer_dir_from_map, resolve_within_root_no_symlinks, write_file_atomic,
};
use lean_kernel::imports::extract_import_header_sha256;
use lean_kernel::overlay_trie::OverlayTrie;
use lean_kernel::pool_state::{EphemeralAffinityState, extract_heavy_body_prefix_sha256};
use lean_kernel::types::{ApiError, OneBasedCol, OneBasedLine, RelPath, Sha256Hex, sha256_hex};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::{Duration, Instant};
use tokio::sync::{Mutex as TokioMutex, Notify};

impl EphemeralManager {
    pub(super) fn ensure_layer_pool(&self, project: &ProjectSpec) -> Arc<Notify> {
        let mut pools = self.pools.lock().unwrap_or_else(|e| e.into_inner());
        let name = project.name.as_str();
        if let Some(existing) = pools.get(name) {
            return Arc::clone(&existing.notify);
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
        let slot_tries: Vec<OverlayTrie> = (0..self.slots_per_layer)
            .map(|_| OverlayTrie::from_layer_top_entries(name, &BTreeSet::new()).0)
            .collect();
        pools.insert(
            name.to_owned(),
            LayerSlotPool {
                base_dir,
                project: project.clone(),
                affinity: EphemeralAffinityState::new(self.slots_per_layer),
                slot_paths,
                slot_tries,
                materialized: vec![false; self.slots_per_layer],
                notify: Arc::clone(&notify),
            },
        );
        notify
    }

    pub(super) async fn acquire_slot_with_picker<F>(
        &self,
        project: &ProjectSpec,
        deadline: Instant,
        shared_header: Option<(&str, &Sha256Hex, Option<&Sha256Hex>)>,
        mut picker: F,
    ) -> Result<SlotLease, ApiError>
    where
        F: FnMut(&EphemeralAffinityState) -> Option<usize>,
    {
        let notify = self.ensure_layer_pool(project);
        let layer_name = project.name.as_str().to_owned();

        let (slot_idx, slot_path, needs_materialize) = loop {
            // P1-1: Pin & enable `notified` BEFORE acquiring `self.pools` lock!
            let notified = notify.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();

            let picked = {
                let mut pools = self.pools.lock().unwrap_or_else(|e| e.into_inner());
                let pool = pools.get_mut(&layer_name).expect("pool initialized");
                if let Some(idx) = picker(&pool.affinity) {
                    let acquired = match shared_header {
                        Some((lib_root, h_sha, heavy_pfx)) => {
                            pool.affinity.acquire_shared_slot_with_prefix(
                                idx,
                                lib_root,
                                h_sha.clone(),
                                heavy_pfx.cloned(),
                                monotonic_ms(),
                            )
                        }
                        None => pool.affinity.acquire_slot(idx, monotonic_ms()),
                    };
                    if acquired.is_some() {
                        let p = pool.slot_paths[idx].clone();
                        let need_mat = !pool.materialized[idx]
                            || pool.project.path != project.path
                            || !p.is_dir();
                        Some((idx, p, need_mat))
                    } else {
                        None
                    }
                } else {
                    None
                }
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

        if needs_materialize {
            let fs_lock = self
                .slot_fs_locks
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .get(&slot_key)
                .cloned();
            let _guard = match fs_lock {
                Some(ref m) => Some(m.lock().await),
                None => None,
            };
            let proj_clone = project.clone();
            let slot_path_clone = slot_path.clone();
            let new_trie = tokio::task::spawn_blocking(move || {
                let _ = fs::remove_dir_all(&slot_path_clone);
                materialize_cow_dir_with_trie(&proj_clone, &slot_path_clone, false)
            })
            .await
            .map_err(|e| {
                ApiError::server_error(
                    500,
                    "materialize_failed",
                    false,
                    format!("ephemeral slot materialization task failed: {e}"),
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

    pub(super) async fn acquire_slot(
        &self,
        project: &ProjectSpec,
        rel_file: &RelPath,
        content_sha: &Sha256Hex,
        header_sha: &Sha256Hex,
        deadline: Instant,
    ) -> Result<SlotLease, ApiError> {
        self.acquire_slot_with_picker(project, deadline, None, |affinity| {
            affinity.pick_idle_slot(rel_file.as_str(), content_sha, header_sha)
        })
        .await
    }

    pub(super) fn validate_ephemeral_target(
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

    /// Execute an LSP closure inside an already-acquired `SlotLease`, strictly enforcing:
    /// - `P0-1`: symlink-free path containment before writing
    /// - `P0-2`: file written ONLY after acquiring the slot's LSP session lease
    /// - `P1-2`: `SlotLease` attached to `LspLease` so `SlotLease` drops ONLY AFTER `LspLease` finishes releasing!
    #[allow(clippy::too_many_arguments)]
    pub(super) async fn run_in_acquired_slot<T, F, Fut>(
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
        F: FnOnce(Arc<LeanLspSession>, PathBuf) -> Fut,
        Fut: std::future::Future<Output = Result<T, ApiError>>,
    {
        let rem_lsp = remaining_or_min(deadline);
        // P0-2 + P0-4: Acquire the LSP session lease FIRST with explicit `(project, rel_file)`
        // target so ephemeral and `SharedHeaderSlot` checks ALWAYS go through `ResourceScheduler`!
        let mut lsp_lease = lsp_pool
            .acquire_for_target(
                &slot_lease.slot_key,
                Some(slot_lease.layer_name.as_str()),
                Some(rel_file.as_str()),
                rem_lsp,
            )
            .await?;
        let layer_name = slot_lease.layer_name.clone();
        let slot_idx = slot_lease.slot_idx;
        let slot_path = slot_lease.slot_path.clone();
        let project_path = slot_lease.project_path.clone();
        // P1-2: Attach SlotLease to LspLease so SlotLease is dropped ONLY AFTER LspLease finishes releasing!
        lsp_lease.attach_guard(slot_lease);

        let session_gen = lsp_lease.session_gen();
        let session = Arc::clone(lsp_lease.session());

        // Phase 2B: Split ONLY `rel_file`'s ancestor spine in the slot's OverlayTrie so writing
        // never follows a symlink into the immutable layer!
        let split_res: Result<(), ApiError> = {
            let mut cur_trie = {
                let guard = self.pools.lock().unwrap_or_else(|e| e.into_inner());
                guard
                    .get(&layer_name)
                    .map(|p| p.slot_tries[slot_idx].clone())
            };
            if let Some(ref mut trie) = cur_trie
                && (trie.is_beneath_symlink(rel_file.as_str())
                    || !trie.is_writable_file(rel_file.as_str()))
            {
                let mut lp = BTreeMap::new();
                lp.insert(layer_name.clone(), project_path.clone());
                let mut split_set = BTreeSet::new();
                split_set.insert(rel_file.as_str().to_owned());
                let ops = trie.split_for_writable_paths(&split_set, |lid, dir| {
                    list_layer_dir_from_map(&lp, lid, dir)
                });
                let sp = slot_path.clone();
                let apply_res = tokio::task::spawn_blocking(move || apply_fs_ops(&sp, &ops, &lp))
                    .await
                    .map_err(|e| {
                        ApiError::server_error(
                            500,
                            "ephemeral_split_failed",
                            false,
                            format!("ephemeral trie split join failed: {e}"),
                        )
                    })?;
                if let Err(e) = apply_res {
                    Err(ApiError::server_error(
                        500,
                        "ephemeral_split_failed",
                        false,
                        format!(
                            "failed splitting ephemeral slot for {}: {e}",
                            rel_file.as_str()
                        ),
                    ))
                } else {
                    let mut guard = self.pools.lock().unwrap_or_else(|e| e.into_inner());
                    if let Some(pool) = guard.get_mut(&layer_name) {
                        pool.slot_tries[slot_idx] = trie.clone();
                    }
                    Ok(())
                }
            } else {
                Ok(())
            }
        };
        if let Err(e) = split_res {
            lsp_lease.release().await;
            return Err(e);
        }

        // NOW it is safe to verify containment and write the ephemeral file (single owner inside LSP lease!).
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
                format!("failed writing ephemeral file {}: {e}", rel_file.as_str()),
            ));
        }

        // P1-5: Guard declared AFTER `lsp_lease` so cancellation/drop runs cleanup BEFORE `lsp_lease`
        // (and its attached `SlotLease`) drop, preventing cross-request slot contamination!
        let allowed_ro = self.allowed_ro_roots_for(&project_path);
        let mut cleanup_guard = EphemeralFileCleanupGuard::new(
            Arc::clone(&self.pools),
            layer_name.clone(),
            slot_idx,
            slot_path.clone(),
            project_path,
            allowed_ro,
            rel_file.clone(),
            target,
        );

        let res = op(Arc::clone(&session), slot_path).await;

        let heavy_prefix = heavy_affinity.or_else(|| extract_heavy_body_prefix_sha256(content));
        // Record open file in affinity table so future check/goal/hover/definition hits Tier 1/2!
        // If the session was marked `needs_recycle` while busy (e.g. stale-layer eviction during
        // an upstream rebase), clean up and reset slot affinity instead of caching stale metadata.
        if session.is_alive() && !session.needs_recycle() && session.has_open_file(rel_file).await {
            cleanup_guard.disarm();
            let mut pools = self.pools.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(pool) = pools.get_mut(&layer_name) {
                pool.affinity.record_open_file_with_prefix(
                    slot_idx,
                    session_gen,
                    rel_file.as_str().to_owned(),
                    content_sha,
                    header_sha,
                    heavy_prefix,
                );
            }
        } else {
            cleanup_guard.run_now();
            if session.needs_recycle() {
                // Defer slot affinity reset until `SlotLease::drop` (which runs AFTER
                // `lsp_lease.release().await` finishes `close()` and `on_close` file cleanup
                // under the old `SessionGen`).
                let mut pools = self.pools.lock().unwrap_or_else(|e| e.into_inner());
                if let Some(pool) = pools.get_mut(&layer_name) {
                    pool.affinity.clear_or_mark_stale_slot(slot_idx);
                }
            }
        }

        lsp_lease.release().await;
        res
    }

    /// Execute an LSP closure inside an ephemeral slot strictly enforcing `P0-2`:
    /// file content is written ONLY *after* acquiring the slot's LSP session lease!
    /// Gives the LSP operation its full `exec_timeout` budget *after* `CheckGate` admission.
    #[allow(clippy::too_many_arguments)]
    pub(super) async fn run_in_slot<T, F, Fut>(
        &self,
        project: &ProjectSpec,
        rel_file: &RelPath,
        content: &str,
        exec_timeout: Duration,
        check_gate: &CheckGate,
        lsp_pool: &LspPool,
        op: F,
    ) -> Result<T, ApiError>
    where
        F: FnOnce(Arc<LeanLspSession>, PathBuf, Instant) -> Fut,
        Fut: std::future::Future<Output = Result<T, ApiError>>,
    {
        let content_sha = sha256_hex(content.as_bytes());
        let header_sha = extract_import_header_sha256(content);

        let queue_deadline = Instant::now() + crate::pool::check_queue_budget(exec_timeout);
        // Strict global lock hierarchy `SlotLease -> CheckGate -> LspLease` (matching
        // `check_shared_slot` and `warm_slots_parallel`) to prevent AB-BA deadlocks.
        let slot_lease = self
            .acquire_slot(project, rel_file, &content_sha, &header_sha, queue_deadline)
            .await?;
        let _permit = check_gate.acquire(queue_deadline).await?;
        let exec_deadline = Instant::now() + exec_timeout;

        self.run_in_acquired_slot(
            slot_lease,
            rel_file,
            content,
            content_sha,
            header_sha,
            None,
            exec_deadline,
            lsp_pool,
            move |sess, slot_dir| op(sess, slot_dir, exec_deadline),
        )
        .await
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
        let eff_max_eg = max_error_goals.clamp(1, 10);
        let cache_key = CacheKey {
            project_name: project.name.as_str().to_owned(),
            project_path: project.path.clone(),
            rel_file: rel_file.as_str().to_owned(),
            content_sha256: sha256_hex(content.as_bytes()),
            include_error_goals,
            max_error_goals: if include_error_goals { eff_max_eg } else { 0 },
        };

        {
            let mut cache = self.cache.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(ref mut lru) = cache.entries {
                if let Some(mut hit) = lru.get(&cache_key).cloned() {
                    cache.hits += 1;
                    if let Some(map) = hit.as_object_mut() {
                        map.insert("elapsed_ms".to_owned(), json!(round_elapsed_ms(t0)));
                        map.insert("lsp_elapsed_ms".to_owned(), json!(0.0));
                        map.insert("cache_hit".to_owned(), json!(true));
                        map.insert("cached".to_owned(), json!(true));
                    }
                    return Ok(hit);
                }
                cache.misses += 1;
            }
        }

        let exec_timeout = timeout.max(Duration::from_millis(100));
        let rel_clone = rel_file.clone();
        let lsp_res: LspCheckResult = self
            .run_in_slot(
                project,
                &rel_file,
                content,
                exec_timeout,
                check_gate,
                lsp_pool,
                move |sess, _slot_dir, exec_deadline| async move {
                    sess.check(
                        &rel_clone,
                        remaining_or_min(exec_deadline),
                        include_error_goals,
                        eff_max_eg,
                    )
                    .await
                },
            )
            .await?;

        let mut summary = summarize_check_results(&[lsp_res], t0.elapsed().as_secs_f64());
        if let Some(map) = summary.as_object_mut() {
            map.insert("project".to_owned(), json!(project.name.as_str()));
            map.insert("base_layer".to_owned(), json!(project.name.as_str()));
            map.insert("toolchain".to_owned(), json!(project.toolchain));
            map.insert("file".to_owned(), json!(rel_file.as_str()));
            map.insert("cache_hit".to_owned(), json!(false));
            map.insert("cached".to_owned(), json!(false));
        }

        if let Some(ref mut lru) = self.cache.lock().unwrap_or_else(|e| e.into_inner()).entries {
            lru.put(cache_key, summary.clone());
        }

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
        let exec_timeout = timeout.max(Duration::from_millis(100));
        let rel_clone = rel_file.clone();

        let goal_fields = self
            .run_in_slot(
                project,
                &rel_file,
                content,
                exec_timeout,
                check_gate,
                lsp_pool,
                move |sess, _slot_dir, exec_deadline| async move {
                    let rem = remaining_or_min(exec_deadline);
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
        if let (Some(dst), Some(src)) = (resp.as_object_mut(), goal_fields.as_object()) {
            for (k, v) in src {
                dst.insert(k.clone(), v.clone());
            }
        }
        Ok(resp)
    }

    #[allow(clippy::too_many_arguments)]
    pub async fn hover(
        &self,
        project: &ProjectSpec,
        content: &str,
        file_name: &str,
        line: OneBasedLine,
        col: OneBasedCol,
        timeout: Duration,
        check_gate: &CheckGate,
        lsp_pool: &LspPool,
    ) -> Result<Value, ApiError> {
        let t0 = Instant::now();
        let rel_file = Self::validate_ephemeral_target(project, file_name)?;
        let exec_timeout = timeout.max(Duration::from_millis(100));
        let rel_clone = rel_file.clone();

        let res: HoverResult = self
            .run_in_slot(
                project,
                &rel_file,
                content,
                exec_timeout,
                check_gate,
                lsp_pool,
                move |sess, _slot_dir, exec_deadline| async move {
                    sess.hover(&rel_clone, line, col, remaining_or_min(exec_deadline))
                        .await
                },
            )
            .await?;

        Ok(json!({
            "ok": true,
            "project": project.name.as_str(),
            "base_layer": project.name.as_str(),
            "toolchain": project.toolchain,
            "file": rel_file.as_str(),
            "line": line.get(),
            "col": col.get(),
            "found": res.found,
            "contents": res.contents,
            "range": res.range,
            "elapsed_ms": round_elapsed_ms(t0),
        }))
    }

    #[allow(clippy::too_many_arguments)]
    pub async fn definition(
        &self,
        project: &ProjectSpec,
        content: &str,
        file_name: &str,
        line: OneBasedLine,
        col: OneBasedCol,
        preview_lines: usize,
        timeout: Duration,
        check_gate: &CheckGate,
        lsp_pool: &LspPool,
    ) -> Result<Value, ApiError> {
        let t0 = Instant::now();
        let rel_file = Self::validate_ephemeral_target(project, file_name)?;
        let exec_timeout = timeout.max(Duration::from_millis(100));
        let rel_clone = rel_file.clone();
        let proj_clone = project.clone();

        let allowed_ro_extra = self.allowed_ro_roots_for(&project.path);
        let res: DefinitionResult = self
            .run_in_slot(
                project,
                &rel_file,
                content,
                exec_timeout,
                check_gate,
                lsp_pool,
                move |sess, slot_dir, exec_deadline| async move {
                    let mut allowed = vec![
                        slot_dir.clone(),
                        proj_clone.path.clone(),
                        proj_clone.toolchain_dir.clone(),
                    ];
                    for r in allowed_ro_extra {
                        if !allowed.contains(&r) {
                            allowed.push(r);
                        }
                    }
                    for link in [
                        slot_dir.join(".lake/packages"),
                        proj_clone.path.join(".lake/packages"),
                    ] {
                        if let Ok(canon) = fs::canonicalize(&link) {
                            allowed.push(canon);
                        }
                    }
                    sess.definition(
                        &rel_clone,
                        line,
                        col,
                        &allowed,
                        &slot_dir,
                        Some(&proj_clone.toolchain_dir),
                        Some(&proj_clone.path),
                        preview_lines,
                        remaining_or_min(exec_deadline),
                    )
                    .await
                },
            )
            .await?;

        Ok(json!({
            "ok": true,
            "project": project.name.as_str(),
            "base_layer": project.name.as_str(),
            "toolchain": project.toolchain,
            "file": rel_file.as_str(),
            "line": line.get(),
            "col": col.get(),
            "found": res.found,
            "locations": res.locations,
            "elapsed_ms": round_elapsed_ms(t0),
        }))
    }
}
