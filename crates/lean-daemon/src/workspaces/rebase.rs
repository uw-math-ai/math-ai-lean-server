//! Mount-fingerprint-verified, sub-10ms CoW symlink in-place workspace rebasing
//! powered by [`lean_kernel::overlay_trie::OverlayTrie::plan_rebase`].

use super::WorkspaceManager;
use super::fs_helpers::{
    LAKE_CONFIG_FILES, compute_manifest_sha256, is_lake_config_file, purge_module_artifacts,
};
use crate::config::ProjectSpec;
use crate::lsp_proc::{WATCHED_FILE_CHANGED, WATCHED_FILE_CREATED, WATCHED_FILE_DELETED};
use crate::pool::LspPool;
use crate::projects::{
    LayerManifest, LayerPin, ProjectManager, build_mount_plan_with_promoted_root,
    overlay_import_graph,
};
use crate::sandbox::{Sandbox, apply_fs_ops, list_layer_dir_from_map};
use lean_kernel::imports::{
    artifact_relpaths_for_module, compute_reverse_import_closure, extract_lean_imports,
    module_to_rel_stem, relpath_to_module,
};
use lean_kernel::mount::{DirRole, MountPlan};
use lean_kernel::overlay_trie::OverlayTrie;
use lean_kernel::routing::select_invalidated_open_docs_with_own_module;
use lean_kernel::types::{ApiError, RelPath, Sha256Hex, sha256_hex};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::Ordering;

enum RebaseBlockingErr {
    NoDiskMutation(ApiError),
    DiskMutation(ApiError),
}

struct RebaseBlockingOutcome {
    before_plan: MountPlan,
    after_plan: MountPlan,
    new_trie: OverlayTrie,
    changed_base_modules: BTreeSet<String>,
    invalidated_modules: Vec<String>,
    events: Vec<(RelPath, u32)>,
    refreshed_manifest: BTreeMap<String, Sha256Hex>,
    kept_overlays: BTreeMap<String, Sha256Hex>,
    kept_built_modules: BTreeSet<String>,
    refreshed_sha: Sha256Hex,
}

impl WorkspaceManager {
    /// Mount-fingerprint-verified in-place `rebase` onto `target_project` (`P0-3` + Phase 2B `OverlayTrie`).
    pub async fn rebase(
        &self,
        ws_id: &str,
        target_project: &ProjectSpec,
        target_pin: Option<LayerPin>,
        project_manager: &ProjectManager,
        sandbox: &Sandbox,
        lsp_pool: &LspPool,
    ) -> Result<Value, ApiError> {
        let rec = self.get(ws_id)?;
        let _fs = rec.fs_lock.lock().await;
        if rec.reclaimed.load(Ordering::Acquire) {
            return Err(ApiError::conflict(
                "workspace_reclaimed",
                format!("workspace was reclaimed: {ws_id}"),
            ));
        }

        let old_project = rec.project();
        if old_project.toolchain != target_project.toolchain {
            return Err(ApiError::conflict(
                "rebase_toolchain_mismatch",
                format!(
                    "cannot rebase across toolchains ({} -> {})",
                    old_project.toolchain, target_project.toolchain
                ),
            ));
        }

        // Fetch cached immutable layer manifests (lazily computed once per layer inside spawn_blocking).
        let (old_layer, new_layer) = tokio::try_join!(
            project_manager.get_or_scan_manifest(&old_project),
            project_manager.get_or_scan_manifest(target_project),
        )?;

        let (overlay_keys, built_local_modules, mut trie) = {
            let meta = rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            (
                meta.overlay_files.keys().cloned().collect::<BTreeSet<_>>(),
                meta.built_local_modules.clone(),
                meta.trie.clone(),
            )
        };

        let ws_path = rec.path.clone();
        let old_proj_owned = old_project.clone();
        let target_proj_owned = target_project.clone();
        let mut extra_ro_binds = sandbox.extra_ro_binds().to_vec();
        for base_root in project_manager.base_project_roots() {
            if !extra_ro_binds.contains(&base_root) {
                extra_ro_binds.push(base_root);
            }
        }
        let promoted_root = project_manager.promoted_root().to_path_buf();
        let layer_paths = project_manager.layer_paths_map();
        let import_graph_scans = Arc::clone(&self.rebase_import_graph_scans);
        let new_layer_for_blocking = Arc::clone(&new_layer);

        // Offload ALL blocking filesystem/SHA-256 work to Tokio's blocking thread pool so
        // /v1/health, metrics-jsonl, and unrelated workspaces never stall.
        let blocking_res = tokio::task::spawn_blocking(
            move || -> Result<RebaseBlockingOutcome, RebaseBlockingErr> {
                let before_plan = build_mount_plan_with_promoted_root(
                    &old_proj_owned,
                    &ws_path,
                    DirRole::WritableWorkspace,
                    None,
                    &extra_ro_binds,
                    Some(&promoted_root),
                )
                .map_err(RebaseBlockingErr::NoDiskMutation)?;

                let old_base_files = &old_layer.files;
                let new_base_files = &new_layer_for_blocking.files;
                let old_src_dirs = &old_layer.src_dirs;
                let new_src_dirs = &new_layer_for_blocking.src_dirs;

                let mut changed_base_files = BTreeSet::new();
                for (rel, new_sha) in new_base_files {
                    if old_base_files.get(rel) != Some(new_sha) {
                        changed_base_files.insert(rel.clone());
                    }
                }
                for rel in old_base_files.keys() {
                    if !new_base_files.contains_key(rel) {
                        changed_base_files.insert(rel.clone());
                    }
                }

                let mut changed_base_modules = BTreeSet::new();
                for f in &changed_base_files {
                    if let Some(m) = relpath_to_module(f, new_src_dirs)
                        .or_else(|| relpath_to_module(f, old_src_dirs))
                    {
                        changed_base_modules.insert(m);
                    }
                }

                // P0-3: Pre-filter `overlay_keys` BEFORE computing `overlay_modules`,
                // `invalidated_modules`, and `writable_overlay_paths`: any overlay file whose
                // SHA-256 on disk already equals `new_base_files.get(ov)` has converged to
                // `target_project` (e.g. rebasing onto a self-promoted layer) and must be
                // excluded so `OverlayTrie::plan_rebase` cleanly repoints BOTH source and
                // `.olean`s to `target_project` without purging its `.olean`!
                let mut diverged_overlay_keys = BTreeSet::new();
                let mut converged_overlay_modules = BTreeSet::new();
                for ov in &overlay_keys {
                    let ov_path = ws_path.join(ov);
                    let converged = ov_path
                        .symlink_metadata()
                        .is_ok_and(|m| m.file_type().is_file())
                        && fs::read(&ov_path).ok().map(|b| sha256_hex(&b)).as_ref()
                            == new_base_files.get(ov);
                    if converged {
                        if ov.ends_with(".lean")
                            && let Some(m) = relpath_to_module(ov, new_src_dirs)
                                .or_else(|| relpath_to_module(ov, old_src_dirs))
                        {
                            converged_overlay_modules.insert(m);
                        }
                    } else {
                        diverged_overlay_keys.insert(ov.clone());
                    }
                }

                let mut overlay_modules = BTreeSet::new();
                for ov in &diverged_overlay_keys {
                    if ov.ends_with(".lean")
                        && let Some(m) = relpath_to_module(ov, new_src_dirs)
                            .or_else(|| relpath_to_module(ov, old_src_dirs))
                    {
                        overlay_modules.insert(m);
                    }
                }

                // Compute invalidated overlay modules using cached `new_layer` import graph + ONLY `diverged_overlay_keys`.
                let invalidated_modules: Vec<String> = if overlay_modules.is_empty()
                    || changed_base_modules.is_empty()
                {
                    Vec::new()
                } else {
                    import_graph_scans.fetch_add(1, Ordering::Relaxed);
                    let seed_changed: Vec<String> = changed_base_modules.iter().cloned().collect();
                    let (mod_imports, mod_to_file, src_dirs) = overlay_import_graph(
                        &new_layer_for_blocking,
                        &ws_path,
                        &diverged_overlay_keys,
                    );
                    let closure = compute_reverse_import_closure(
                        &mod_imports,
                        &mod_to_file,
                        &seed_changed,
                        &src_dirs,
                    );
                    closure
                        .affected_modules
                        .into_iter()
                        .filter(|m| overlay_modules.contains(m))
                        .collect()
                };
                let invalidated_set: BTreeSet<String> =
                    invalidated_modules.iter().cloned().collect();

                // Build `changed_relpaths` = changed source files + changed base module artifacts.
                let mut changed_relpaths = changed_base_files.clone();
                for m in &changed_base_modules {
                    for art in artifact_relpaths_for_module(m) {
                        changed_relpaths.insert(art);
                    }
                }

                // Build `writable_overlay_paths` preserved across `OverlayTrie::plan_rebase`:
                // - All diverged local source overlays (`diverged_overlay_keys`)
                // - Existing local real `.lake/build` artifacts for unaffected overlay / built modules
                //   (excluding converged modules whose `.olean` already exists in `target_project`,
                //   so `plan_rebase` repoints them cleanly to `target_project`!)
                // - Artifact paths of invalidated overlay modules (so `plan_rebase` never symlinks
                //   stale target-layer `.olean`s over modified overlay modules; purged immediately after!)
                let mut writable_overlay_paths: BTreeSet<String> = diverged_overlay_keys.clone();
                let mut kept_built_modules = BTreeSet::new();
                let target_has_olean = |m: &str| -> bool {
                    let stem = module_to_rel_stem(m);
                    target_proj_owned
                        .path
                        .join(format!(".lake/build/lib/lean/{stem}.olean"))
                        .is_file()
                        || target_proj_owned
                            .path
                            .join(format!(".lake/build/lib/{stem}.olean"))
                            .is_file()
                };
                for m in overlay_modules.iter().chain(built_local_modules.iter()) {
                    if converged_overlay_modules.contains(m) && target_has_olean(m) {
                        continue;
                    }
                    let is_invalidated = invalidated_set.contains(m);
                    let base_changed = changed_base_modules.contains(m);
                    let is_overlay = overlay_modules.contains(m);
                    if is_invalidated || (is_overlay && base_changed) {
                        if is_overlay {
                            for art in artifact_relpaths_for_module(m) {
                                writable_overlay_paths.insert(art);
                            }
                        }
                    } else if !base_changed {
                        if built_local_modules.contains(m) && (!target_has_olean(m) || is_overlay) {
                            kept_built_modules.insert(m.clone());
                        }
                        if is_overlay || !target_has_olean(m) {
                            for art in artifact_relpaths_for_module(m) {
                                let p = ws_path.join(&art);
                                if p.symlink_metadata()
                                    .is_ok_and(|md| md.file_type().is_file())
                                {
                                    writable_overlay_paths.insert(art);
                                }
                            }
                        }
                    }
                }

                // Perform sub-10ms CoW symlink rebase atomically guarded: any I/O failure marks dirty & evicts LSP.
                let disk_res: Result<(), ApiError> = (|| {
                    let rebase_ops = trie.plan_rebase(
                        target_proj_owned.name.as_str(),
                        &changed_relpaths,
                        &writable_overlay_paths,
                        |lid, dir| list_layer_dir_from_map(&layer_paths, lid, dir),
                    );
                    apply_fs_ops(&ws_path, &rebase_ops, &layer_paths).map_err(|e| {
                        ApiError::server_error(
                            500,
                            "rebase_io_error",
                            false,
                            format!("failed applying OverlayTrie rebase ops: {e}"),
                        )
                    })?;

                    // P0-2: Ensure `.lake/build` top-level container dirs remain real `SplitDir`s
                    // after rebase (keeping child module subdirs as `ImmutableSymlink`s).
                    let mut post_split_ops = Vec::new();
                    for dir_rel in [
                        ".lake",
                        ".lake/build",
                        ".lake/build/lib",
                        ".lake/build/lib/lean",
                        ".lake/build/ir",
                        ".lake/build/bin",
                    ] {
                        post_split_ops.extend(trie.split_dir(dir_rel, |lid, dir| {
                            list_layer_dir_from_map(&layer_paths, lid, dir)
                        }));
                    }
                    if !post_split_ops.is_empty() {
                        apply_fs_ops(&ws_path, &post_split_ops, &layer_paths).map_err(|e| {
                            ApiError::server_error(
                                500,
                                "rebase_io_error",
                                false,
                                format!("failed preserving .lake/build SplitDirs on rebase: {e}"),
                            )
                        })?;
                    }

                    // Purge invalidated overlay module `.olean` artifacts on disk (never follows symlinks!).
                    for m in &invalidated_modules {
                        for purged_art in purge_module_artifacts(&ws_path, m, new_src_dirs) {
                            trie.remove_writable_path(&purged_art);
                        }
                    }
                    Ok(())
                })();

                disk_res.map_err(RebaseBlockingErr::DiskMutation)?;

                // Emit LSP `didChangeWatchedFiles` events ONLY for changed non-overlay base files.
                let mut events: Vec<(RelPath, u32)> = Vec::new();
                for rel in &changed_base_files {
                    if diverged_overlay_keys.contains(rel) || is_lake_config_file(rel) {
                        continue;
                    }
                    let Ok(rp) = RelPath::parse_writable(rel) else {
                        continue;
                    };
                    let in_old = old_base_files.contains_key(rel);
                    let in_new = new_base_files.contains_key(rel);
                    match (in_old, in_new) {
                        (false, true) => events.push((rp, WATCHED_FILE_CREATED)),
                        (true, true) => events.push((rp, WATCHED_FILE_CHANGED)),
                        (true, false) => events.push((rp, WATCHED_FILE_DELETED)),
                        (false, false) => {}
                    }
                }

                let after_plan = build_mount_plan_with_promoted_root(
                    &target_proj_owned,
                    &ws_path,
                    DirRole::WritableWorkspace,
                    None,
                    &extra_ro_binds,
                    Some(&promoted_root),
                )
                .map_err(RebaseBlockingErr::NoDiskMutation)?;

                // Incrementally compute refreshed manifest & kept_overlays from cached target layer
                // manifest + only the diverged local overlay files (O(|overlays|) instead of full-repo scan).
                let mut refreshed_manifest: BTreeMap<String, Sha256Hex> = new_base_files.clone();
                let mut kept_overlays: BTreeMap<String, Sha256Hex> = BTreeMap::new();
                for ov in &diverged_overlay_keys {
                    let ov_path = ws_path.join(ov);
                    if ov_path
                        .symlink_metadata()
                        .is_ok_and(|m| m.file_type().is_file())
                        && let Ok(bytes) = fs::read(&ov_path)
                    {
                        let sha = sha256_hex(&bytes);
                        if new_base_files.get(ov) != Some(&sha) {
                            kept_overlays.insert(ov.clone(), sha.clone());
                        }
                        refreshed_manifest.insert(ov.clone(), sha);
                    } else {
                        refreshed_manifest.remove(ov);
                    }
                }
                for cfg in LAKE_CONFIG_FILES {
                    if !refreshed_manifest.contains_key(*cfg) {
                        let cfg_path = ws_path.join(cfg);
                        if cfg_path.is_file()
                            && let Ok(bytes) = fs::read(&cfg_path)
                        {
                            refreshed_manifest.insert((*cfg).to_owned(), sha256_hex(&bytes));
                        }
                    }
                }
                let refreshed_sha = compute_manifest_sha256(&refreshed_manifest);

                Ok(RebaseBlockingOutcome {
                    before_plan,
                    after_plan,
                    new_trie: trie,
                    changed_base_modules,
                    invalidated_modules,
                    events,
                    refreshed_manifest,
                    kept_overlays,
                    kept_built_modules,
                    refreshed_sha,
                })
            },
        )
        .await
        .map_err(|e| {
            ApiError::server_error(
                500,
                "rebase_join_failed",
                false,
                format!("workspace rebase task failed: {e}"),
            )
        })?;

        let outcome = match blocking_res {
            Ok(out) => out,
            Err(RebaseBlockingErr::NoDiskMutation(e)) => return Err(e),
            Err(RebaseBlockingErr::DiskMutation(e)) => {
                rec.dirty.store(true, Ordering::Release);
                lsp_pool.evict(ws_id, false, true).await;
                return Err(e);
            }
        };

        let kept_overlay_keys: BTreeSet<String> = outcome.kept_overlays.keys().cloned().collect();
        let _old_pin = {
            let mut meta = rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            meta.project = target_project.clone();
            let prev_pin = meta.layer_pin.take();
            meta.layer_pin = target_pin;
            meta.trie = outcome.new_trie;
            meta.overlay_files = outcome.kept_overlays;
            meta.built_local_modules = outcome.kept_built_modules;
            meta.deleted_local_modules.clear();
            meta.manifest = outcome.refreshed_manifest;
            meta.manifest_sha256 = Some(outcome.refreshed_sha.clone());
            prev_pin
        };
        rec.dirty.store(false, Ordering::Release);
        rec.touch();

        // P0-3: If sandbox is isolated and MountPlan fingerprint changed, MUST evict warm sandboxed LSP!
        let requires_restart = sandbox.is_isolated()
            && MountPlan::requires_sandbox_restart(&outcome.before_plan, &outcome.after_plan);
        let mut closed_open_docs: Vec<String> = Vec::new();
        let (lsp_restarted, lsp_notified) = if requires_restart {
            let evicted = lsp_pool.evict(ws_id, false, false).await;
            (evicted, false)
        } else {
            if !outcome.changed_base_modules.is_empty() {
                let open_docs = lsp_pool.open_doc_relpaths(ws_id).await;
                if !open_docs.is_empty() {
                    let ws_path = rec.path.clone();
                    let layer_for_sel = Arc::clone(&new_layer);
                    let changed_mods = outcome.changed_base_modules.clone();
                    let invalidated_docs = tokio::task::spawn_blocking(move || {
                        compute_invalidated_open_docs(
                            &layer_for_sel,
                            &ws_path,
                            &kept_overlay_keys,
                            &open_docs,
                            &changed_mods,
                        )
                    })
                    .await
                    .unwrap_or_default();
                    if !invalidated_docs.is_empty() {
                        let _ = lsp_pool
                            .close_docs_in_session(ws_id, &invalidated_docs)
                            .await;
                        closed_open_docs = invalidated_docs.into_iter().collect();
                    }
                }
            }
            let notified = lsp_pool.notify_if_warm(ws_id, &outcome.events, false).await;
            (false, notified)
        };

        Ok(json!({
            "ok": true,
            "workspace_id": ws_id,
            "previous_layer": old_project.name.as_str(),
            "layer": target_project.name.as_str(),
            "project": target_project.name.as_str(),
            "toolchain": target_project.toolchain,
            "changed_base_modules": outcome.changed_base_modules.into_iter().collect::<Vec<_>>(),
            "invalidated_modules": outcome.invalidated_modules,
            "closed_open_docs": closed_open_docs,
            "lsp_restarted": lsp_restarted,
            "lsp_notified": lsp_notified,
            "manifest_sha256": outcome.refreshed_sha.as_str(),
            "before_mount_fingerprint": outcome.before_plan.mount_fingerprint().as_str(),
            "after_mount_fingerprint": outcome.after_plan.mount_fingerprint().as_str(),
        }))
    }
}

fn compute_invalidated_open_docs(
    new_layer: &LayerManifest,
    ws_path: &Path,
    overlay_keys: &BTreeSet<String>,
    open_docs: &[String],
    changed_base_modules: &BTreeSet<String>,
) -> BTreeSet<String> {
    if changed_base_modules.is_empty() || open_docs.is_empty() {
        return BTreeSet::new();
    }
    let (mod_imports, _mod_to_file, src_dirs) =
        overlay_import_graph(new_layer, ws_path, overlay_keys);
    let mut open_doc_map: BTreeMap<String, (Option<String>, BTreeSet<String>)> = BTreeMap::new();
    for rel in open_docs {
        let own_mod = relpath_to_module(rel, &src_dirs);
        let direct_imports: Vec<String> = own_mod
            .as_deref()
            .and_then(|m| mod_imports.get(m).cloned())
            .unwrap_or_else(|| {
                fs::read_to_string(ws_path.join(rel))
                    .map(|s| extract_lean_imports(&s))
                    .unwrap_or_default()
            });
        let mut transitive = BTreeSet::new();
        let mut queue: VecDeque<String> = VecDeque::new();
        for imp in direct_imports {
            if transitive.insert(imp.clone()) {
                queue.push_back(imp);
            }
        }
        while let Some(cur) = queue.pop_front() {
            if let Some(deps) = mod_imports.get(&cur) {
                for dep in deps {
                    if transitive.insert(dep.clone()) {
                        queue.push_back(dep.clone());
                    }
                }
            }
        }
        open_doc_map.insert(rel.clone(), (own_mod, transitive));
    }
    select_invalidated_open_docs_with_own_module(&open_doc_map, changed_base_modules)
}
