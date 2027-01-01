//! Dual inline UTF-8 and content-addressed manifest/delta workspace synchronization.

use super::WorkspaceManager;
use super::fs_helpers::{
    base_file_sha256, compute_manifest_sha256, is_lake_config_file, purge_module_artifacts,
    read_src_dirs, restore_base_module_artifacts,
};
use crate::blobs::BlobStore;
use crate::config::ProjectSpec;
use crate::lsp_proc::{WATCHED_FILE_CHANGED, WATCHED_FILE_CREATED, WATCHED_FILE_DELETED};
use crate::pool::LspPool;
use crate::projects::{LayerManifest, ProjectManager};
use crate::sandbox::{
    apply_fs_ops, list_layer_dir_from_map, prune_empty_parents, resolve_readable_within_roots,
    resolve_within_root_no_symlinks, validate_writable_or_tracked_symlink, write_file_atomic,
};
use lean_kernel::imports::{artifact_relpaths_for_module, module_to_rel_stem, relpath_to_module};
use lean_kernel::overlay_trie::OverlayTrie;
use lean_kernel::types::{ApiError, RelPath, Sha256Hex, WorkspaceId, sha256_hex};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::Ordering;

fn check_lake_config_write(
    rel: &RelPath,
    sha: &Sha256Hex,
    base_sha: Option<&Sha256Hex>,
) -> Result<(), ApiError> {
    if is_lake_config_file(rel.as_str()) && base_sha != Some(sha) {
        return Err(ApiError::conflict(
            "metadata_change_requires_layer_rebuild",
            format!("modifying {} requires a layer rebuild", rel.as_str()),
        ));
    }
    Ok(())
}

fn check_lake_config_delete(rel: &RelPath, ws_path: &Path, has_base: bool) -> Result<(), ApiError> {
    if is_lake_config_file(rel.as_str())
        && (has_base || ws_path.join(rel.as_str()).symlink_metadata().is_ok())
    {
        return Err(ApiError::conflict(
            "metadata_change_requires_layer_rebuild",
            format!("deleting {} requires a layer rebuild", rel.as_str()),
        ));
    }
    Ok(())
}

fn missing_blobs_error(missing: BTreeSet<String>) -> ApiError {
    let need_blobs: Vec<String> = missing.into_iter().collect();
    ApiError::conflict(
        "missing_blobs",
        format!(
            "{} blob(s) must be uploaded to /v1/blobs before sync",
            need_blobs.len()
        ),
    )
    .with_details(json!({ "need_blobs": need_blobs }))
}

fn read_base_or_blob(
    proj_path: &Path,
    rel: &RelPath,
    sha: &Sha256Hex,
    base_sha: Option<&Sha256Hex>,
    bs: &BlobStore,
    allowed_ro_roots: &[PathBuf],
) -> Result<Vec<u8>, ApiError> {
    if base_sha == Some(sha) {
        let base_src = resolve_readable_within_roots(proj_path, rel, allowed_ro_roots)?;
        fs::read(&base_src)
            .map_err(|e| ApiError::server_error(500, "sync_read_failed", false, format!("{e}")))
    } else {
        bs.read_blob(sha).ok_or_else(|| {
            ApiError::conflict(
                "missing_blobs",
                format!("blob disappeared during sync: {sha}"),
            )
            .with_details(json!({ "need_blobs": [sha.as_str()] }))
        })
    }
}

fn remove_ws_file_and_purge(
    ws_path: &Path,
    trie: &mut OverlayTrie,
    rel: &RelPath,
    src_dirs: &[String],
    purged: &mut BTreeSet<String>,
) -> Result<bool, ApiError> {
    let target = resolve_within_root_no_symlinks(ws_path, rel, true)?;
    let mut removed = false;
    if let Ok(md) = target.symlink_metadata() {
        let res = if md.file_type().is_dir() {
            fs::remove_dir_all(&target)
        } else {
            fs::remove_file(&target)
        };
        if res.is_ok() {
            prune_empty_parents(&target, ws_path);
            removed = true;
        }
    }
    // P2-2: Keep OverlayTrie clean when unlinking writable files!
    trie.remove_writable_path(rel.as_str());
    if rel.as_str().ends_with(".lean") {
        let purged_arts = purge_module_artifacts(ws_path, rel.as_str(), src_dirs);
        for art in &purged_arts {
            trie.remove_writable_path(art);
        }
        purged.extend(purged_arts);
    }
    Ok(removed)
}

/// P0-3: Restore a reverted/converged `.lean` module's `.lake/build` artifacts back to the base
/// layer (repointing `OverlayTrie` symlinks when present in base, or removing local artifacts
/// absent from base) so edit-then-revert never leaves permanent `.olean` holes!
#[allow(clippy::too_many_arguments)]
fn restore_converged_module_artifacts(
    trie: &mut OverlayTrie,
    ws_path: &Path,
    proj_path: &Path,
    layer_paths: &BTreeMap<String, PathBuf>,
    rel: &str,
    src_dirs: &[String],
    allowed_ro_roots: &[PathBuf],
    built_modules: &mut BTreeSet<String>,
) {
    if !rel.ends_with(".lean") || is_lake_config_file(rel) {
        return;
    }
    let Some(module) = relpath_to_module(rel, src_dirs) else {
        return;
    };
    let base_layer_id = trie.base_layer_id().to_owned();
    let mut candidate_arts: BTreeSet<String> =
        artifact_relpaths_for_module(&module).into_iter().collect();

    // Also include any stem-prefix sibling artifacts in base layer (e.g. `.c.o.export.trace`).
    let stem = module_to_rel_stem(&module);
    let (parent_sub, leaf) = match stem.rsplit_once('/') {
        Some((p, l)) => (Some(p), l),
        None => (None, stem.as_str()),
    };
    let leaf_dot = format!("{leaf}.");
    for root_sub in [".lake/build/lib/lean", ".lake/build/lib", ".lake/build/ir"] {
        let dir_rel = match parent_sub {
            Some(p) => format!("{root_sub}/{p}"),
            None => root_sub.to_owned(),
        };
        for entry in list_layer_dir_from_map(layer_paths, &base_layer_id, &dir_rel) {
            if entry == leaf || entry.starts_with(&leaf_dot) {
                candidate_arts.insert(format!("{dir_rel}/{entry}"));
            }
        }
    }

    let mut restore_ops = Vec::new();
    for art in &candidate_arts {
        let Ok(rp) = RelPath::parse(art) else {
            continue;
        };
        let base_exists = resolve_readable_within_roots(proj_path, &rp, allowed_ro_roots)
            .ok()
            .is_some_and(|p| p.is_file());
        if trie.is_beneath_symlink(art) {
            continue;
        }
        let ops = trie.restore_path_to_layer(art, &base_layer_id, base_exists);
        restore_ops.extend(ops);
        // Handle untracked real files on disk (e.g. created directly by `lake build`).
        let dst = ws_path.join(art);
        if !base_exists
            && dst
                .symlink_metadata()
                .is_ok_and(|md| md.file_type().is_file())
        {
            let _ = fs::remove_file(&dst);
        }
    }
    if !restore_ops.is_empty() {
        let _ = apply_fs_ops(ws_path, &restore_ops, layer_paths);
    }
    // Fallback copy if any base `.olean` is still missing on disk (e.g., parent dir not in trie).
    if !proj_path
        .join(format!(".lake/build/lib/lean/{stem}.olean"))
        .is_file()
    {
        built_modules.remove(&module);
        return;
    }
    let ws_olean = ws_path.join(format!(".lake/build/lib/lean/{stem}.olean"));
    if ws_olean.symlink_metadata().is_err() {
        restore_base_module_artifacts(proj_path, ws_path, rel, src_dirs, allowed_ro_roots);
    }
    built_modules.remove(&module);
}

fn parse_manifest_map(
    raw: &BTreeMap<String, String>,
) -> Result<BTreeMap<RelPath, Sha256Hex>, ApiError> {
    let mut out = BTreeMap::new();
    for (p, sha_raw) in raw {
        out.insert(
            RelPath::parse_writable(p)?,
            Sha256Hex::parse(&sha_raw.to_ascii_lowercase())?,
        );
    }
    Ok(out)
}

fn lookup_base_sha_with_cache(
    proj_path: &Path,
    cached_base: Option<&LayerManifest>,
    local_cache: &mut BTreeMap<String, Option<Sha256Hex>>,
    allowed_ro_roots: &[PathBuf],
    rel: &str,
) -> Option<Sha256Hex> {
    if let Some(lm) = cached_base {
        if let Some(sha) = lm.files.get(rel) {
            return Some(sha.clone());
        }
        let is_excluded_name = rel
            .split('/')
            .any(|c| c.starts_with(".tmp-") || c.starts_with(".staging-"));
        if !is_excluded_name {
            return None;
        }
    }
    local_cache
        .entry(rel.to_owned())
        .or_insert_with(|| base_file_sha256(proj_path, rel, allowed_ro_roots))
        .clone()
}

fn add_module_artifacts_to_split(
    rel: &str,
    src_dirs: &[String],
    paths_to_split: &mut BTreeSet<String>,
) {
    if rel.ends_with(".lean")
        && !is_lake_config_file(rel)
        && let Some(m) = relpath_to_module(rel, src_dirs)
    {
        for art in artifact_relpaths_for_module(&m) {
            paths_to_split.insert(art);
        }
    }
}

struct SyncInlineOutcome {
    created: Vec<String>,
    updated: Vec<String>,
    unchanged: Vec<String>,
    deleted: Vec<String>,
    restored: Vec<String>,
    purged: Vec<String>,
    events: Vec<(RelPath, u32)>,
    new_trie: OverlayTrie,
    new_manifest: BTreeMap<String, Sha256Hex>,
    new_overlay: BTreeMap<String, Sha256Hex>,
    new_deleted_modules: BTreeSet<String>,
    new_built_modules: BTreeSet<String>,
    manifest_sha: Sha256Hex,
}

struct SyncManifestOutcome {
    written: Vec<String>,
    unchanged: Vec<String>,
    unchanged_count: usize,
    deleted: Vec<String>,
    purged: Vec<String>,
    events: Vec<(RelPath, u32)>,
    new_trie: OverlayTrie,
    new_manifest: BTreeMap<String, Sha256Hex>,
    new_overlay: BTreeMap<String, Sha256Hex>,
    new_deleted_modules: BTreeSet<String>,
    new_built_modules: BTreeSet<String>,
    manifest_sha: Sha256Hex,
}

impl WorkspaceManager {
    /// Inline UTF-8 `sync` (`files`, `full`, `deleted_files`, `restore_to_base`).
    ///
    /// Enforces `P0-3`: compares SHA-256 against the base project before recording in `overlay_files`
    /// so unchanged base files are NEVER falsely tracked as overlays.
    #[allow(clippy::too_many_arguments)]
    pub async fn sync_inline(
        &self,
        ws_id: &WorkspaceId,
        project: &ProjectSpec,
        files: &BTreeMap<String, String>,
        deleted_files: &[String],
        restore_to_base: &[String],
        full: bool,
        project_manager: &ProjectManager,
        lsp_pool: &LspPool,
    ) -> Result<Value, ApiError> {
        let mut norm_files = BTreeMap::new();
        for (raw_p, content) in files {
            norm_files.insert(RelPath::parse_writable(raw_p)?, content.as_bytes().to_vec());
        }
        let mut norm_deleted = BTreeSet::new();
        for raw_p in deleted_files {
            norm_deleted.insert(RelPath::parse_writable(raw_p)?);
        }
        let mut norm_restore = BTreeSet::new();
        for raw_p in restore_to_base {
            norm_restore.insert(RelPath::parse_writable(raw_p)?);
        }
        for rel in norm_files.keys() {
            if norm_deleted.contains(rel) || norm_restore.contains(rel) {
                return Err(ApiError::bad_request(
                    "conflicting_sync_paths",
                    format!(
                        "path {:?} cannot appear in multiple sync sets",
                        rel.as_str()
                    ),
                ));
            }
        }

        let rec = self
            .get_or_create_record(ws_id, project, Some(project_manager))
            .await?;
        let _fs = rec.fs_lock.lock().await;
        if rec.reclaimed.load(Ordering::Acquire) {
            return Err(ApiError::conflict(
                "workspace_reclaimed",
                format!("workspace was reclaimed: {}", ws_id.as_str()),
            ));
        }

        let cur_project = rec.project();
        let cached_base: Option<Arc<LayerManifest>> =
            project_manager.get_cached_manifest(&cur_project);
        let layer_paths = project_manager.layer_paths_map();
        let allowed_ro_roots = project_manager.allowed_ro_roots();
        let (prev_manifest, prev_overlay, mut trie, mut deleted_modules, mut built_modules) = {
            let meta = rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            (
                meta.manifest.clone(),
                meta.overlay_files.clone(),
                meta.trie.clone(),
                meta.deleted_local_modules.clone(),
                meta.built_local_modules.clone(),
            )
        };
        let ws_path = rec.path.clone();
        let proj_path = cur_project.path.clone();

        let outcome =
            tokio::task::spawn_blocking(move || -> Result<SyncInlineOutcome, ApiError> {
                let mut base_sha_cache: BTreeMap<String, Option<Sha256Hex>> = BTreeMap::new();

                // P0-4 & P0-1 pre-flight validation BEFORE mutating any file on disk.
                for (rel, data) in &norm_files {
                    let digest = sha256_hex(data);
                    let base_sha = lookup_base_sha_with_cache(
                        &proj_path,
                        cached_base.as_deref(),
                        &mut base_sha_cache,
                        &allowed_ro_roots,
                        rel.as_str(),
                    );
                    check_lake_config_write(rel, &digest, base_sha.as_ref())?;
                    validate_writable_or_tracked_symlink(&ws_path, rel, &trie, &allowed_ro_roots)?;
                }
                for rel in &norm_deleted {
                    let has_base = lookup_base_sha_with_cache(
                        &proj_path,
                        cached_base.as_deref(),
                        &mut base_sha_cache,
                        &allowed_ro_roots,
                        rel.as_str(),
                    )
                    .is_some();
                    check_lake_config_delete(rel, &ws_path, has_base)?;
                    validate_writable_or_tracked_symlink(&ws_path, rel, &trie, &allowed_ro_roots)?;
                }
                for rel in &norm_restore {
                    validate_writable_or_tracked_symlink(&ws_path, rel, &trie, &allowed_ro_roots)?;
                }

                let src_dirs = cached_base
                    .as_deref()
                    .map(|lm| lm.src_dirs.clone())
                    .unwrap_or_else(|| read_src_dirs(&ws_path));
                let (mut created, mut updated, mut unchanged, mut deleted, mut restored) =
                    (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
                let mut purged = BTreeSet::new();
                let mut events: Vec<(RelPath, u32)> = Vec::new();
                let (mut new_manifest, mut new_overlay) = (prev_manifest, prev_overlay);

                let mut to_delete = norm_deleted;
                if full {
                    let existing_keys: Vec<String> = new_overlay
                        .keys()
                        .chain(new_manifest.keys())
                        .filter(|k| k.ends_with(".lean") && !is_lake_config_file(k))
                        .cloned()
                        .collect();
                    for k in existing_keys {
                        if let Ok(rel) = RelPath::parse_writable(&k)
                            && !norm_files.contains_key(&rel)
                            && !norm_restore.contains(&rel)
                        {
                            to_delete.insert(rel);
                        }
                    }
                }

                // Determine which paths actually need disk mutation and record pre-split existence.
                let mut paths_to_split: BTreeSet<String> = BTreeSet::new();
                let mut prev_existed: BTreeSet<String> = BTreeSet::new();
                let mut disk_unchanged: BTreeSet<String> = BTreeSet::new();

                for (rel, data) in &norm_files {
                    let digest = sha256_hex(data);
                    let base_sha = lookup_base_sha_with_cache(
                        &proj_path,
                        cached_base.as_deref(),
                        &mut base_sha_cache,
                        &allowed_ro_roots,
                        rel.as_str(),
                    );
                    let p = ws_path.join(rel.as_str());
                    let exists_before = p.symlink_metadata().is_ok() || p.is_file();
                    if exists_before {
                        prev_existed.insert(rel.as_str().to_owned());
                    }
                    let same_on_disk = if trie.is_beneath_symlink(rel.as_str()) {
                        base_sha.as_ref() == Some(&digest) && p.is_file()
                    } else {
                        p.symlink_metadata().is_ok_and(|m| m.file_type().is_file())
                            && fs::read(&p).ok().map(|b| sha256_hex(&b)) == Some(digest.clone())
                    };
                    if same_on_disk {
                        disk_unchanged.insert(rel.as_str().to_owned());
                    } else {
                        // P0-3: Do NOT split `.lake/build` artifacts on ordinary source edits!
                        paths_to_split.insert(rel.as_str().to_owned());
                    }
                }
                for rel in &norm_restore {
                    paths_to_split.insert(rel.as_str().to_owned());
                    add_module_artifacts_to_split(rel.as_str(), &src_dirs, &mut paths_to_split);
                }
                for rel in &to_delete {
                    if !is_lake_config_file(rel.as_str()) {
                        if ws_path.join(rel.as_str()).symlink_metadata().is_ok()
                            || ws_path.join(rel.as_str()).is_file()
                        {
                            prev_existed.insert(rel.as_str().to_owned());
                        }
                        paths_to_split.insert(rel.as_str().to_owned());
                        add_module_artifacts_to_split(rel.as_str(), &src_dirs, &mut paths_to_split);
                    }
                }

                if !paths_to_split.is_empty() {
                    let split_ops = trie.split_for_writable_paths(&paths_to_split, |lid, dir| {
                        list_layer_dir_from_map(&layer_paths, lid, dir)
                    });
                    apply_fs_ops(&ws_path, &split_ops, &layer_paths).map_err(|e| {
                        ApiError::server_error(
                            500,
                            "sync_split_failed",
                            false,
                            format!("failed splitting OverlayTrie for sync: {e}"),
                        )
                    })?;
                }

                for (rel, data) in &norm_files {
                    let digest = sha256_hex(data);
                    let base_sha = lookup_base_sha_with_cache(
                        &proj_path,
                        cached_base.as_deref(),
                        &mut base_sha_cache,
                        &allowed_ro_roots,
                        rel.as_str(),
                    );

                    if disk_unchanged.contains(rel.as_str()) {
                        unchanged.push(rel.as_str().to_owned());
                    } else {
                        // P0-1: Strict no-symlink check AFTER OverlayTrie split proves zero leaks!
                        let target = resolve_within_root_no_symlinks(&ws_path, rel, true)?;
                        let existed = prev_existed.contains(rel.as_str());
                        write_file_atomic(&target, data).map_err(|e| {
                            ApiError::server_error(
                                500,
                                "sync_write_failed",
                                false,
                                format!("failed writing {}: {e}", rel.as_str()),
                            )
                        })?;
                        trie.set_writable_sha256(rel.as_str(), Some(digest.clone()));
                        if existed {
                            updated.push(rel.as_str().to_owned());
                            events.push((rel.clone(), WATCHED_FILE_CHANGED));
                        } else {
                            created.push(rel.as_str().to_owned());
                            events.push((rel.clone(), WATCHED_FILE_CREATED));
                        }
                    }

                    let was_overlay = new_overlay.contains_key(rel.as_str());
                    let mod_opt = if rel.as_str().ends_with(".lean") {
                        relpath_to_module(rel.as_str(), &src_dirs)
                    } else {
                        None
                    };
                    let was_deleted_or_built = mod_opt
                        .as_ref()
                        .is_some_and(|m| deleted_modules.contains(m) || built_modules.contains(m));
                    if let Some(ref m) = mod_opt {
                        deleted_modules.remove(m);
                    }
                    new_manifest.insert(rel.as_str().to_owned(), digest.clone());
                    if base_sha.as_ref() == Some(&digest) {
                        new_overlay.remove(rel.as_str());
                        if was_overlay || was_deleted_or_built {
                            // P0-3: Converged back to base content -> restore base `.lake/build`
                            // artifacts and clear `built_local_modules`!
                            restore_converged_module_artifacts(
                                &mut trie,
                                &ws_path,
                                &proj_path,
                                &layer_paths,
                                rel.as_str(),
                                &src_dirs,
                                &allowed_ro_roots,
                                &mut built_modules,
                            );
                        }
                    } else {
                        new_overlay.insert(rel.as_str().to_owned(), digest);
                    }
                }

                for rel in &norm_restore {
                    let base_resolved =
                        resolve_readable_within_roots(&proj_path, rel, &allowed_ro_roots).ok();
                    let target = resolve_within_root_no_symlinks(&ws_path, rel, true)?;
                    if let Some(base_src) = base_resolved.filter(|p| p.is_file()) {
                        let data = fs::read(&base_src).map_err(|e| {
                            ApiError::server_error(500, "restore_failed", false, format!("{e}"))
                        })?;
                        let digest = sha256_hex(&data);
                        write_file_atomic(&target, &data).map_err(|e| {
                            ApiError::server_error(500, "restore_failed", false, format!("{e}"))
                        })?;
                        trie.set_writable_sha256(rel.as_str(), Some(digest.clone()));
                        if rel.as_str().ends_with(".lean") {
                            purged.extend(purge_module_artifacts(
                                &ws_path,
                                rel.as_str(),
                                &src_dirs,
                            ));
                            restore_base_module_artifacts(
                                &proj_path,
                                &ws_path,
                                rel.as_str(),
                                &src_dirs,
                                &allowed_ro_roots,
                            );
                            if let Some(m) = relpath_to_module(rel.as_str(), &src_dirs) {
                                deleted_modules.remove(&m);
                                built_modules.remove(&m);
                            }
                        }
                        new_overlay.remove(rel.as_str());
                        new_manifest.insert(rel.as_str().to_owned(), digest);
                        restored.push(rel.as_str().to_owned());
                        events.push((rel.clone(), WATCHED_FILE_CHANGED));
                    } else if !is_lake_config_file(rel.as_str()) {
                        to_delete.insert(rel.clone());
                    }
                }

                for rel in &to_delete {
                    if is_lake_config_file(rel.as_str()) {
                        continue;
                    }
                    let removed =
                        remove_ws_file_and_purge(&ws_path, &mut trie, rel, &src_dirs, &mut purged)?;
                    let existed = prev_existed.contains(rel.as_str());
                    let a = new_overlay.remove(rel.as_str()).is_some();
                    let b = new_manifest.remove(rel.as_str()).is_some();
                    if rel.as_str().ends_with(".lean")
                        && let Some(m) = relpath_to_module(rel.as_str(), &src_dirs)
                    {
                        deleted_modules.insert(m.clone());
                        built_modules.remove(&m);
                    }
                    if removed || existed || a || b {
                        deleted.push(rel.as_str().to_owned());
                        events.push((rel.clone(), WATCHED_FILE_DELETED));
                    }
                }

                let manifest_sha = compute_manifest_sha256(&new_manifest);
                Ok(SyncInlineOutcome {
                    created,
                    updated,
                    unchanged,
                    deleted,
                    restored,
                    purged: purged.into_iter().collect(),
                    events,
                    new_trie: trie,
                    new_manifest,
                    new_overlay,
                    new_deleted_modules: deleted_modules,
                    new_built_modules: built_modules,
                    manifest_sha,
                })
            })
            .await
            .map_err(|e| {
                ApiError::server_error(500, "sync_join_failed", false, format!("{e}"))
            })??;

        let file_count = outcome.new_manifest.len();
        let overlay_files: Vec<String> = outcome.new_overlay.keys().cloned().collect();
        {
            let mut meta = rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            meta.trie = outcome.new_trie;
            meta.manifest = outcome.new_manifest;
            meta.overlay_files = outcome.new_overlay;
            meta.deleted_local_modules = outcome.new_deleted_modules;
            meta.built_local_modules = outcome.new_built_modules;
            meta.manifest_sha256 = Some(outcome.manifest_sha.clone());
        }
        rec.touch();

        let close_open = !outcome.purged.is_empty()
            || !outcome.restored.is_empty()
            || outcome.deleted.iter().any(|d| d.ends_with(".lean"));
        if !outcome.events.is_empty() || close_open {
            lsp_pool
                .notify_if_warm(ws_id.as_str(), &outcome.events, close_open)
                .await;
        }

        let written: Vec<String> = outcome
            .created
            .iter()
            .chain(outcome.updated.iter())
            .cloned()
            .collect();
        Ok(json!({
            "ok": true,
            "applied": true,
            "workspace_id": ws_id.as_str(),
            "project": cur_project.name.as_str(),
            "base_layer": cur_project.name.as_str(),
            "toolchain": cur_project.toolchain,
            "full": full,
            "overlay_files": overlay_files,
            "created": outcome.created,
            "updated": outcome.updated,
            "written": written,
            "unchanged": outcome.unchanged,
            "deleted": outcome.deleted,
            "restored": outcome.restored,
            "purged_artifacts": outcome.purged,
            "file_count": file_count,
            "manifest_sha256": outcome.manifest_sha.as_str(),
        }))
    }

    /// Content-addressed manifest / delta `sync` backed by [`BlobStore`].
    /// Returns `409 missing_blobs` with `details: {"need_blobs": [...]}` if any digest is absent.
    #[allow(clippy::too_many_arguments)]
    pub async fn sync_manifest(
        &self,
        ws_id: &WorkspaceId,
        project: &ProjectSpec,
        manifest: Option<&BTreeMap<String, String>>,
        base_manifest_sha256: Option<&str>,
        delta_manifest: Option<&BTreeMap<String, String>>,
        deleted_files: &[String],
        inline_blobs: Option<&BTreeMap<String, String>>,
        project_manager: &ProjectManager,
        blob_store: &BlobStore,
        lsp_pool: &LspPool,
    ) -> Result<Value, ApiError> {
        if let Some(blobs) = inline_blobs {
            let bs = blob_store.clone();
            let blobs_owned = blobs.clone();
            tokio::task::spawn_blocking(move || bs.store_base64_blobs(&blobs_owned))
                .await
                .map_err(|e| {
                    ApiError::server_error(500, "blob_store_join_failed", false, format!("{e}"))
                })??;
        }

        let rec = self
            .get_or_create_record(ws_id, project, Some(project_manager))
            .await?;
        let _fs = rec.fs_lock.lock().await;
        if rec.reclaimed.load(Ordering::Acquire) {
            return Err(ApiError::conflict(
                "workspace_reclaimed",
                format!("workspace was reclaimed: {}", ws_id.as_str()),
            ));
        }

        let cur_project = rec.project();
        let cached_base: Option<Arc<LayerManifest>> =
            project_manager.get_cached_manifest(&cur_project);
        let layer_paths = project_manager.layer_paths_map();
        let allowed_ro_roots = project_manager.allowed_ro_roots();
        let (
            prev_manifest,
            prev_overlay,
            prev_manifest_sha,
            mut trie,
            mut deleted_modules,
            mut built_modules,
        ) = {
            let meta = rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            (
                meta.manifest.clone(),
                meta.overlay_files.clone(),
                meta.manifest_sha256.clone(),
                meta.trie.clone(),
                meta.deleted_local_modules.clone(),
                meta.built_local_modules.clone(),
            )
        };

        let (delta_applied, parsed_full, parsed_delta, parsed_deleted) =
            if let Some(raw_manifest) = manifest {
                (
                    false,
                    parse_manifest_map(raw_manifest)?,
                    BTreeMap::new(),
                    Vec::new(),
                )
            } else if let Some(base_sha_raw) = base_manifest_sha256 {
                let expected_base = Sha256Hex::parse(&base_sha_raw.to_ascii_lowercase())?;
                if prev_manifest_sha.as_ref() != Some(&expected_base) {
                    return Err(ApiError::conflict(
                        "manifest_base_mismatch",
                        format!(
                            "base_manifest_sha256 mismatch: expected {}, workspace has {:?}",
                            expected_base.as_str(),
                            prev_manifest_sha.as_ref().map(Sha256Hex::as_str)
                        ),
                    ));
                }
                let dmap = match delta_manifest {
                    Some(delta) => parse_manifest_map(delta)?,
                    None => BTreeMap::new(),
                };
                let mut ddel = Vec::with_capacity(deleted_files.len());
                for raw_del in deleted_files {
                    ddel.push(RelPath::parse_writable(raw_del)?);
                }
                (true, BTreeMap::new(), dmap, ddel)
            } else {
                return Err(ApiError::bad_request(
                    "invalid_request",
                    "missing 'manifest' or 'base_manifest_sha256'",
                ));
            };

        let ws_path = rec.path.clone();
        let proj_path = cur_project.path.clone();
        let bs = blob_store.clone();

        let outcome =
            tokio::task::spawn_blocking(move || -> Result<SyncManifestOutcome, ApiError> {
                let mut base_sha_cache: BTreeMap<String, Option<Sha256Hex>> = BTreeMap::new();
                let allowed_for_sha = allowed_ro_roots.clone();
                let mut get_base_sha = |rel: &str| -> Option<Sha256Hex> {
                    lookup_base_sha_with_cache(
                        &proj_path,
                        cached_base.as_deref(),
                        &mut base_sha_cache,
                        &allowed_for_sha,
                        rel,
                    )
                };
                let src_dirs = cached_base
                    .as_deref()
                    .map(|lm| lm.src_dirs.clone())
                    .unwrap_or_else(|| read_src_dirs(&ws_path));

                if delta_applied {
                    for rel in &parsed_deleted {
                        check_lake_config_delete(
                            rel,
                            &ws_path,
                            get_base_sha(rel.as_str()).is_some(),
                        )?;
                        validate_writable_or_tracked_symlink(
                            &ws_path,
                            rel,
                            &trie,
                            &allowed_ro_roots,
                        )?;
                    }
                    for (rel, sha) in &parsed_delta {
                        check_lake_config_write(rel, sha, get_base_sha(rel.as_str()).as_ref())?;
                        validate_writable_or_tracked_symlink(
                            &ws_path,
                            rel,
                            &trie,
                            &allowed_ro_roots,
                        )?;
                    }

                    let _pin = bs.pin_blobs(parsed_delta.values());
                    let mut missing = BTreeSet::new();
                    let mut paths_to_split = BTreeSet::new();
                    let mut prev_existed = BTreeSet::new();
                    let mut delta_unchanged = BTreeSet::new();

                    for rel in &parsed_deleted {
                        let p = ws_path.join(rel.as_str());
                        if p.symlink_metadata().is_ok() || p.is_file() {
                            prev_existed.insert(rel.as_str().to_owned());
                        }
                        paths_to_split.insert(rel.as_str().to_owned());
                        add_module_artifacts_to_split(rel.as_str(), &src_dirs, &mut paths_to_split);
                    }
                    for (rel, sha) in &parsed_delta {
                        let p = ws_path.join(rel.as_str());
                        if p.symlink_metadata().is_ok() || p.is_file() {
                            prev_existed.insert(rel.as_str().to_owned());
                        }
                        let matches = prev_manifest.get(rel.as_str()) == Some(sha) && p.is_file();
                        if matches {
                            delta_unchanged.insert(rel.as_str().to_owned());
                        } else if get_base_sha(rel.as_str()).as_ref() != Some(sha)
                            && !bs.has_blob(sha)
                        {
                            missing.insert(sha.as_str().to_owned());
                        } else {
                            // P0-3: Do NOT split `.lake/build` artifacts on ordinary source edits!
                            paths_to_split.insert(rel.as_str().to_owned());
                        }
                    }
                    if !missing.is_empty() {
                        return Err(missing_blobs_error(missing));
                    }

                    if !paths_to_split.is_empty() {
                        let split_ops = trie
                            .split_for_writable_paths(&paths_to_split, |lid, dir| {
                                list_layer_dir_from_map(&layer_paths, lid, dir)
                            });
                        apply_fs_ops(&ws_path, &split_ops, &layer_paths).map_err(|e| {
                            ApiError::server_error(
                                500,
                                "sync_split_failed",
                                false,
                                format!("failed splitting OverlayTrie for delta sync: {e}"),
                            )
                        })?;
                    }

                    let (mut written, mut unchanged, mut deleted, mut events) =
                        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
                    let mut purged = BTreeSet::new();
                    let (mut new_manifest, mut new_overlay) = (prev_manifest, prev_overlay);

                    for rel in &parsed_deleted {
                        if new_manifest.remove(rel.as_str()).is_some()
                            || prev_existed.contains(rel.as_str())
                        {
                            remove_ws_file_and_purge(
                                &ws_path,
                                &mut trie,
                                rel,
                                &src_dirs,
                                &mut purged,
                            )?;
                            new_overlay.remove(rel.as_str());
                            if rel.as_str().ends_with(".lean")
                                && let Some(m) = relpath_to_module(rel.as_str(), &src_dirs)
                            {
                                deleted_modules.insert(m.clone());
                                built_modules.remove(&m);
                            }
                            deleted.push(rel.as_str().to_owned());
                            events.push((rel.clone(), WATCHED_FILE_DELETED));
                        }
                    }

                    for (rel, sha) in &parsed_delta {
                        let base_sha = get_base_sha(rel.as_str());
                        if delta_unchanged.contains(rel.as_str()) {
                            unchanged.push(rel.as_str().to_owned());
                        } else {
                            let target = resolve_within_root_no_symlinks(&ws_path, rel, true)?;
                            let existed = prev_existed.contains(rel.as_str());
                            let data = read_base_or_blob(
                                &proj_path,
                                rel,
                                sha,
                                base_sha.as_ref(),
                                &bs,
                                &allowed_ro_roots,
                            )?;
                            write_file_atomic(&target, &data).map_err(|e| {
                                ApiError::server_error(
                                    500,
                                    "sync_write_failed",
                                    false,
                                    format!("{e}"),
                                )
                            })?;
                            trie.set_writable_sha256(rel.as_str(), Some(sha.clone()));
                            written.push(rel.as_str().to_owned());
                            events.push((
                                rel.clone(),
                                if existed {
                                    WATCHED_FILE_CHANGED
                                } else {
                                    WATCHED_FILE_CREATED
                                },
                            ));
                        }
                        let was_overlay = new_overlay.contains_key(rel.as_str());
                        let mod_opt = if rel.as_str().ends_with(".lean") {
                            relpath_to_module(rel.as_str(), &src_dirs)
                        } else {
                            None
                        };
                        let was_deleted_or_built = mod_opt.as_ref().is_some_and(|m| {
                            deleted_modules.contains(m) || built_modules.contains(m)
                        });
                        if let Some(ref m) = mod_opt {
                            deleted_modules.remove(m);
                        }
                        new_manifest.insert(rel.as_str().to_owned(), sha.clone());
                        if base_sha.as_ref() == Some(sha) {
                            new_overlay.remove(rel.as_str());
                            if was_overlay || was_deleted_or_built {
                                restore_converged_module_artifacts(
                                    &mut trie,
                                    &ws_path,
                                    &proj_path,
                                    &layer_paths,
                                    rel.as_str(),
                                    &src_dirs,
                                    &allowed_ro_roots,
                                    &mut built_modules,
                                );
                            }
                        } else {
                            new_overlay.insert(rel.as_str().to_owned(), sha.clone());
                        }
                    }

                    let unchanged_count = new_manifest.len().saturating_sub(written.len());
                    let manifest_sha = compute_manifest_sha256(&new_manifest);
                    return Ok(SyncManifestOutcome {
                        written,
                        unchanged,
                        unchanged_count,
                        deleted,
                        purged: purged.into_iter().collect(),
                        events,
                        new_trie: trie,
                        new_manifest,
                        new_overlay,
                        new_deleted_modules: deleted_modules,
                        new_built_modules: built_modules,
                        manifest_sha,
                    });
                }

                // Full manifest sync path.
                for (rel, sha) in &parsed_full {
                    check_lake_config_write(rel, sha, get_base_sha(rel.as_str()).as_ref())?;
                    validate_writable_or_tracked_symlink(&ws_path, rel, &trie, &allowed_ro_roots)?;
                }

                let _pin = bs.pin_blobs(parsed_full.values());
                let mut missing = BTreeSet::new();
                let mut needs_write: Vec<(RelPath, Sha256Hex, bool)> = Vec::new();
                let mut unchanged = Vec::new();
                let mut unchanged_count = 0usize;
                let mut paths_to_split = BTreeSet::new();

                for (rel, sha) in &parsed_full {
                    let p = ws_path.join(rel.as_str());
                    let existed = p.symlink_metadata().is_ok() || p.is_file();
                    let matches = (prev_manifest.get(rel.as_str()) == Some(sha) && p.is_file())
                        || (p.symlink_metadata().is_ok_and(|m| m.file_type().is_file())
                            && fs::read(&p).ok().map(|b| sha256_hex(&b)) == Some(sha.clone()));
                    if matches {
                        unchanged_count += 1;
                        if unchanged_count <= 512 {
                            unchanged.push(rel.as_str().to_owned());
                        }
                    } else if get_base_sha(rel.as_str()).as_ref() != Some(sha) && !bs.has_blob(sha)
                    {
                        missing.insert(sha.as_str().to_owned());
                    } else {
                        // P0-3: Do NOT split `.lake/build` artifacts on ordinary source edits!
                        paths_to_split.insert(rel.as_str().to_owned());
                        needs_write.push((rel.clone(), sha.clone(), existed));
                    }
                }
                if !missing.is_empty() {
                    return Err(missing_blobs_error(missing));
                }
                if unchanged_count > 512 {
                    unchanged.clear();
                }

                let target_keys: BTreeSet<&str> = parsed_full.keys().map(RelPath::as_str).collect();
                let mut to_remove_full: Vec<RelPath> = Vec::new();
                let mut new_manifest = BTreeMap::new();
                for (old_k, old_sha) in &prev_manifest {
                    if !target_keys.contains(old_k.as_str()) {
                        if is_lake_config_file(old_k) {
                            new_manifest.insert(old_k.clone(), old_sha.clone());
                        } else if let Ok(rel) = RelPath::parse_writable(old_k) {
                            validate_writable_or_tracked_symlink(
                                &ws_path,
                                &rel,
                                &trie,
                                &allowed_ro_roots,
                            )?;
                            paths_to_split.insert(rel.as_str().to_owned());
                            add_module_artifacts_to_split(
                                rel.as_str(),
                                &src_dirs,
                                &mut paths_to_split,
                            );
                            to_remove_full.push(rel);
                        }
                    }
                }

                if !paths_to_split.is_empty() {
                    let split_ops = trie.split_for_writable_paths(&paths_to_split, |lid, dir| {
                        list_layer_dir_from_map(&layer_paths, lid, dir)
                    });
                    apply_fs_ops(&ws_path, &split_ops, &layer_paths).map_err(|e| {
                        ApiError::server_error(
                            500,
                            "sync_split_failed",
                            false,
                            format!("failed splitting OverlayTrie for full manifest sync: {e}"),
                        )
                    })?;
                }

                let mut written = Vec::with_capacity(needs_write.len());
                let (mut deleted, mut events) = (Vec::new(), Vec::new());
                let mut purged = BTreeSet::new();

                for rel in to_remove_full {
                    remove_ws_file_and_purge(&ws_path, &mut trie, &rel, &src_dirs, &mut purged)?;
                    if rel.as_str().ends_with(".lean")
                        && let Some(m) = relpath_to_module(rel.as_str(), &src_dirs)
                    {
                        deleted_modules.insert(m.clone());
                        built_modules.remove(&m);
                    }
                    deleted.push(rel.as_str().to_owned());
                    events.push((rel, WATCHED_FILE_DELETED));
                }

                let mut new_overlay = BTreeMap::new();
                let mut converged_relpaths: Vec<String> = Vec::new();
                for (rel, sha) in &parsed_full {
                    new_manifest.insert(rel.as_str().to_owned(), sha.clone());
                    let mod_opt = if rel.as_str().ends_with(".lean") {
                        relpath_to_module(rel.as_str(), &src_dirs)
                    } else {
                        None
                    };
                    let was_deleted_or_built = mod_opt
                        .as_ref()
                        .is_some_and(|m| deleted_modules.contains(m) || built_modules.contains(m));
                    if let Some(ref m) = mod_opt {
                        deleted_modules.remove(m);
                    }
                    let base_sha = get_base_sha(rel.as_str());
                    if base_sha.as_ref() == Some(sha) {
                        if prev_overlay.contains_key(rel.as_str()) || was_deleted_or_built {
                            converged_relpaths.push(rel.as_str().to_owned());
                        }
                    } else if prev_manifest.get(rel.as_str()) == Some(sha) {
                        if let Some(ov) = prev_overlay.get(rel.as_str()) {
                            new_overlay.insert(rel.as_str().to_owned(), ov.clone());
                        }
                    } else {
                        new_overlay.insert(rel.as_str().to_owned(), sha.clone());
                    }
                }

                for (rel, sha, existed) in needs_write {
                    let target = resolve_within_root_no_symlinks(&ws_path, &rel, true)?;
                    let base_sha = get_base_sha(rel.as_str());
                    let data = read_base_or_blob(
                        &proj_path,
                        &rel,
                        &sha,
                        base_sha.as_ref(),
                        &bs,
                        &allowed_ro_roots,
                    )?;
                    write_file_atomic(&target, &data).map_err(|e| {
                        ApiError::server_error(500, "sync_write_failed", false, format!("{e}"))
                    })?;
                    trie.set_writable_sha256(rel.as_str(), Some(sha.clone()));
                    written.push(rel.as_str().to_owned());
                    events.push((
                        rel,
                        if existed {
                            WATCHED_FILE_CHANGED
                        } else {
                            WATCHED_FILE_CREATED
                        },
                    ));
                }

                for rel in converged_relpaths {
                    restore_converged_module_artifacts(
                        &mut trie,
                        &ws_path,
                        &proj_path,
                        &layer_paths,
                        &rel,
                        &src_dirs,
                        &allowed_ro_roots,
                        &mut built_modules,
                    );
                }

                let manifest_sha = compute_manifest_sha256(&new_manifest);
                Ok(SyncManifestOutcome {
                    written,
                    unchanged,
                    unchanged_count,
                    deleted,
                    purged: purged.into_iter().collect(),
                    events,
                    new_trie: trie,
                    new_manifest,
                    new_overlay,
                    new_deleted_modules: deleted_modules,
                    new_built_modules: built_modules,
                    manifest_sha,
                })
            })
            .await
            .map_err(|e| {
                ApiError::server_error(500, "sync_join_failed", false, format!("{e}"))
            })??;

        let file_count = outcome.new_manifest.len();
        {
            let mut meta = rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            meta.trie = outcome.new_trie;
            meta.manifest = outcome.new_manifest;
            meta.overlay_files = outcome.new_overlay;
            meta.deleted_local_modules = outcome.new_deleted_modules;
            meta.built_local_modules = outcome.new_built_modules;
            meta.manifest_sha256 = Some(outcome.manifest_sha.clone());
        }
        rec.touch();

        let close_open =
            !outcome.purged.is_empty() || outcome.deleted.iter().any(|d| d.ends_with(".lean"));
        if !outcome.events.is_empty() || close_open {
            lsp_pool
                .notify_if_warm(ws_id.as_str(), &outcome.events, close_open)
                .await;
        }

        Ok(json!({
            "ok": true,
            "applied": true,
            "delta_applied": delta_applied,
            "workspace_id": ws_id.as_str(),
            "project": cur_project.name.as_str(),
            "base_layer": cur_project.name.as_str(),
            "toolchain": cur_project.toolchain,
            "written": outcome.written,
            "unchanged": outcome.unchanged,
            "unchanged_count": outcome.unchanged_count,
            "deleted": outcome.deleted,
            "purged_artifacts": outcome.purged,
            "file_count": file_count,
            "manifest_sha256": outcome.manifest_sha.as_str(),
        }))
    }
}
