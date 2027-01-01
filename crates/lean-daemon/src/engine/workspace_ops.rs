//! Workspace sync, rebase, LSP query (with Phase 2B `SharedHeaderSlot` multiplexing),
//! build, axioms, promotion, and deletion operations on [`LeanEngine`].

use super::LeanEngine;
use crate::builds::BuildRequest;
use crate::config::ProjectSpec;
use crate::lsp_proc::{LeanLspSession, LspCheckResult, summarize_check_results};
use crate::projects::{LayerManifest, LayerPin};
use crate::sandbox::resolve_readable_within_roots;
use crate::workspaces::WorkspaceRecord;
use lean_kernel::imports::{
    extract_lean_imports, find_shared_slot_lib_root, module_to_rel_stem, parse_lean_header,
    relpath_to_module,
};
use lean_kernel::pool_state::HEAVY_BODY_PREFIX_MIN_LINES;
use lean_kernel::routing::{
    WorkerRoute, is_lakefile_or_toolchain_path, route_check_guarded, shared_slot_relpath,
};
use lean_kernel::types::{
    ApiError, OneBasedCol, OneBasedLine, RelPath, Sha256Hex, WorkspaceId, sha256_hex,
};
use std::os::unix::fs::MetadataExt;
use std::path::Path;

const LAYER_ENV_CONFIG_FILES: &[&str] = &[
    "lean-toolchain",
    "lakefile.toml",
    "lakefile.lean",
    "lake-manifest.json",
];

fn heavy_workspace_file_affinity(ws_id: &str, rel: &RelPath, content: &str) -> Option<Sha256Hex> {
    if content.lines().count() < HEAVY_BODY_PREFIX_MIN_LINES {
        return None;
    }
    Some(sha256_hex(
        format!("ws:{ws_id}:{}", rel.as_str()).as_bytes(),
    ))
}

fn resolve_module_olean(layer_root: &Path, module: &str) -> Option<std::path::PathBuf> {
    let stem = module_to_rel_stem(module);
    let p1 = layer_root.join(format!(".lake/build/lib/lean/{stem}.olean"));
    if p1.is_file() {
        return Some(p1);
    }
    let p2 = layer_root.join(format!(".lake/build/lib/{stem}.olean"));
    if p2.is_file() {
        return Some(p2);
    }
    None
}

fn oleans_identical(pa: &Path, pb: &Path) -> bool {
    let (Ok(ma), Ok(mb)) = (fs::metadata(pa), fs::metadata(pb)) else {
        return false;
    };
    if ma.dev() == mb.dev() && ma.ino() == mb.ino() {
        return true;
    }
    if ma.len() != mb.len() {
        return false;
    }
    match (fs::read(pa), fs::read(pb)) {
        (Ok(ba), Ok(bb)) => ba == bb,
        _ => false,
    }
}

/// Returns `true` iff layers `a` and `b` provide a bit-for-bit identical Lean import environment
/// for a file whose transitive import closure is `transitive_imports` (same toolchain, same
/// lakefile/manifest config hashes, and identical source + `.olean` for every local imported module).
fn layers_have_identical_import_env(
    a: &ProjectSpec,
    a_manifest: &LayerManifest,
    b: &ProjectSpec,
    b_manifest: &LayerManifest,
    transitive_imports: &BTreeSet<String>,
) -> bool {
    if a.toolchain != b.toolchain {
        return false;
    }
    for cfg in LAYER_ENV_CONFIG_FILES {
        if a_manifest.files.get(*cfg) != b_manifest.files.get(*cfg) {
            return false;
        }
    }
    for m in transitive_imports {
        match (a_manifest.mod_to_file.get(m), b_manifest.mod_to_file.get(m)) {
            (None, None) => {}
            (Some(ra), Some(rb)) if ra == rb => {
                if a_manifest.files.get(ra) != b_manifest.files.get(rb) {
                    return false;
                }
                match (
                    resolve_module_olean(&a.path, m),
                    resolve_module_olean(&b.path, m),
                ) {
                    (Some(oa), Some(ob)) => {
                        if !oleans_identical(&oa, &ob) {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    true
}
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::fs;
use std::sync::Arc;
use std::sync::atomic::Ordering;
use std::time::{Duration, Instant};

impl LeanEngine {
    pub async fn sync_workspace_inline(
        &self,
        ws_id: &WorkspaceId,
        project_name: Option<&str>,
        files: &BTreeMap<String, String>,
        deleted_files: &[String],
        restore_to_base: &[String],
        full: bool,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let (project, _pin) = match project_name {
            Some(name) => {
                let (p, pin) = self.project_manager.get_project_pinned(name)?;
                (p, Some(pin))
            }
            None => (self.workspace_manager.get(ws_id.as_str())?.project(), None),
        };
        self.workspace_manager
            .sync_inline(
                ws_id,
                &project,
                files,
                deleted_files,
                restore_to_base,
                full,
                &self.project_manager,
                &self.lsp_pool,
            )
            .await
    }

    #[allow(clippy::too_many_arguments)]
    pub async fn sync_workspace_manifest(
        &self,
        ws_id: &WorkspaceId,
        project_name: &str,
        manifest: Option<&BTreeMap<String, String>>,
        base_manifest_sha256: Option<&str>,
        delta_manifest: Option<&BTreeMap<String, String>>,
        deleted_files: &[String],
        inline_blobs: Option<&BTreeMap<String, String>>,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let (project, _pin) = self.project_manager.get_project_pinned(project_name)?;
        self.workspace_manager
            .sync_manifest(
                ws_id,
                &project,
                manifest,
                base_manifest_sha256,
                delta_manifest,
                deleted_files,
                inline_blobs,
                &self.project_manager,
                &self.blob_store,
                &self.lsp_pool,
            )
            .await
    }

    pub async fn rebase_workspace(
        &self,
        ws_id: &str,
        target_layer_name: &str,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let _mb = self
            .mailbox
            .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
        let (target, target_pin) = self.project_manager.get_project_pinned(target_layer_name)?;
        let mut res = self
            .workspace_manager
            .rebase(
                ws_id,
                &target,
                Some(target_pin),
                &self.project_manager,
                &self.sandbox,
                &self.lsp_pool,
            )
            .await?;

        let prev_layer = res
            .get("previous_layer")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_owned();
        let mut evicted_ephemeral_slots = 0usize;

        if !prev_layer.is_empty() && prev_layer != target.name.as_str() {
            let mut candidate_orphan_layers = BTreeSet::new();
            candidate_orphan_layers.insert(prev_layer.clone());
            let sticky_entries = self.ephemeral_manager.ws_sticky_entries(ws_id);
            if !sticky_entries.is_empty()
                && let Ok(rec) = self.workspace_manager.get(ws_id)
                && let Ok(target_manifest) =
                    self.project_manager.get_or_scan_manifest(&target).await
            {
                let allowed_ro = self.project_manager.allowed_ro_roots();
                for (rel_str, warm_layer, sticky) in sticky_entries {
                    if warm_layer == target.name.as_str() {
                        continue;
                    }
                    let mut still_valid = false;
                    if let Ok(rel) = RelPath::parse_writable(&rel_str)
                        && let Ok((warm_proj, _wpin)) =
                            self.project_manager.get_project_pinned(&warm_layer)
                        && let Ok(warm_manifest) =
                            self.project_manager.get_or_scan_manifest(&warm_proj).await
                        && let Ok(resolved) =
                            resolve_readable_within_roots(&rec.path, &rel, &allowed_ro)
                        && let Ok(content) = fs::read_to_string(&resolved)
                    {
                        let own_mod = relpath_to_module(rel.as_str(), &target_manifest.src_dirs);
                        let mut trans = BTreeSet::new();
                        let mut queue = VecDeque::new();
                        for imp in extract_lean_imports(&content) {
                            if own_mod.as_deref() != Some(imp.as_str()) && trans.insert(imp.clone())
                            {
                                queue.push_back(imp);
                            }
                        }
                        while let Some(cur) = queue.pop_front() {
                            if let Some(deps) = target_manifest.mod_imports.get(&cur) {
                                for dep in deps {
                                    if own_mod.as_deref() != Some(dep.as_str())
                                        && trans.insert(dep.clone())
                                    {
                                        queue.push_back(dep.clone());
                                    }
                                }
                            }
                        }
                        still_valid = layers_have_identical_import_env(
                            &warm_proj,
                            &warm_manifest,
                            &target,
                            &target_manifest,
                            &trans,
                        );
                    }
                    if !still_valid {
                        evicted_ephemeral_slots += self
                            .ephemeral_manager
                            .evict_stale_layer_slots(
                                &warm_layer,
                                std::slice::from_ref(&sticky),
                                false,
                                &self.lsp_pool,
                            )
                            .await;
                        self.ephemeral_manager.remove_ws_sticky_rel(ws_id, &rel_str);
                        candidate_orphan_layers.insert(warm_layer);
                    }
                }
            }

            // If no workspace remains on `prev_layer` (or any invalidated multi-hop warm layer)
            // and no warm sticky pin still points to it, evict any orphaned short-file slots
            // or 0-doc watchdogs left on that layer.
            let active_ws_layers: BTreeSet<String> = self
                .workspace_manager
                .list_active()
                .iter()
                .map(|r| r.project().name.as_str().to_owned())
                .collect();
            let active_sticky_layers: BTreeSet<String> = self
                .ephemeral_manager
                .active_warm_layer_names()
                .into_iter()
                .collect();
            for stale_layer in candidate_orphan_layers {
                if !active_ws_layers.contains(&stale_layer)
                    && !active_sticky_layers.contains(&stale_layer)
                {
                    evicted_ephemeral_slots += self
                        .ephemeral_manager
                        .evict_stale_layer_slots(&stale_layer, &[], true, &self.lsp_pool)
                        .await;
                }
            }
        }

        if let Some(map) = res.as_object_mut() {
            map.insert(
                "evicted_ephemeral_slots".to_owned(),
                json!(evicted_ephemeral_slots),
            );
        }
        Ok(res)
    }

    /// Compute the pure Phase 2B [`WorkerRoute`] (`SharedHeaderSlot` vs `WorkspaceDedicated`)
    /// for a single-file workspace query in $O(|\text{overlays}| + |\text{transitive\_imports}|)$
    /// with zero full-repo manifest cloning, enforcing all `[P0-1]` safety guards and pinning
    /// the resolved layer (`P0-5`).
    ///
    /// Returns `(ws_project, slot_project, slot_layer_pin, content, route)`. For heavy files
    /// routed to `SharedHeaderSlot` after an unrelated `work rebase`, `slot_project` reuses an
    /// already-warm compatible layer whose local transitive import `.olean`s are bit-for-bit
    /// identical to `ws_project` (or immediately evicts the stale old-layer slot if any import
    /// changed).
    async fn decide_single_file_route(
        &self,
        rec: &Arc<WorkspaceRecord>,
        rel: &RelPath,
    ) -> Result<
        (
            ProjectSpec,
            ProjectSpec,
            Option<LayerPin>,
            String,
            WorkerRoute,
        ),
        ApiError,
    > {
        let allowed_ro = self.project_manager.allowed_ro_roots();
        let (project, content, overlay_keys, built_local_modules, deleted_local_modules) = {
            let _fs = rec.fs_lock.lock().await;
            if rec.reclaimed.load(Ordering::Acquire) {
                return Err(ApiError::conflict(
                    "workspace_reclaimed",
                    format!("workspace was reclaimed: {}", rec.workspace_id.as_str()),
                ));
            }
            let resolved = resolve_readable_within_roots(&rec.path, rel, &allowed_ro)?;
            if !resolved.is_file() {
                return Err(ApiError::not_found(
                    "file_not_found",
                    format!("file not found in workspace: {}", rel.as_str()),
                ));
            }
            let bytes = fs::read(&resolved).map_err(|e| {
                ApiError::not_found(
                    "file_not_found",
                    format!("cannot read {}: {e}", rel.as_str()),
                )
            })?;
            let content = String::from_utf8_lossy(&bytes).into_owned();
            let meta = rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            (
                meta.project.clone(),
                content,
                meta.overlay_files.keys().cloned().collect::<Vec<String>>(),
                meta.built_local_modules.clone(),
                meta.deleted_local_modules.clone(),
            )
        };

        // P0-5: Pin `project` across `decide_single_file_route` and any subsequent SharedHeaderSlot op.
        let layer_pin = self
            .project_manager
            .get_project_pinned(project.name.as_str())
            .ok()
            .map(|(_, pin)| pin);

        let base_manifest = self.project_manager.get_or_scan_manifest(&project).await?;
        let src_dirs = &base_manifest.src_dirs;

        let has_lakefile_override = overlay_keys
            .iter()
            .any(|k| is_lakefile_or_toolchain_path(k));
        let parsed_header = parse_lean_header(&content);
        let header_sha256 = sha256_hex(parsed_header.normalized_lines.join("\n").as_bytes());
        let own_module = relpath_to_module(rel.as_str(), src_dirs);

        // Parse direct imports of ONLY workspace overlay files (excluding `rel`, which we already read).
        let mut overlay_mod_imports: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut ws_local_modules: BTreeSet<String> = BTreeSet::new();
        for ov_rel in &overlay_keys {
            if ov_rel == rel.as_str() || !ov_rel.ends_with(".lean") || ov_rel == "lakefile.lean" {
                continue;
            }
            if let Some(m) = relpath_to_module(ov_rel, src_dirs) {
                ws_local_modules.insert(m.clone());
                let p = rec.path.join(ov_rel);
                if p.symlink_metadata()
                    .is_ok_and(|md| md.file_type().is_file())
                    && let Ok(text) = fs::read_to_string(&p)
                {
                    overlay_mod_imports.insert(m, extract_lean_imports(&text));
                }
            }
        }
        for m in built_local_modules
            .iter()
            .chain(deleted_local_modules.iter())
        {
            if own_module.as_deref() != Some(m.as_str()) {
                ws_local_modules.insert(m.clone());
            }
        }

        // BFS transitive imports of `rel` using `overlay_mod_imports` overlaid on cached `base_manifest`.
        let mut transitive_imports = BTreeSet::new();
        let mut queue = VecDeque::new();
        for imp in parsed_header.imports {
            if own_module.as_deref() != Some(imp.as_str()) && transitive_imports.insert(imp.clone())
            {
                queue.push_back(imp);
            }
        }
        while let Some(cur) = queue.pop_front() {
            let deps_opt = overlay_mod_imports
                .get(&cur)
                .or_else(|| base_manifest.mod_imports.get(&cur));
            if let Some(deps) = deps_opt {
                for dep in deps {
                    if own_module.as_deref() != Some(dep.as_str())
                        && transitive_imports.insert(dep.clone())
                    {
                        queue.push_back(dep.clone());
                    }
                }
            }
        }

        // P0-1: Exact `lakefile` glob/root match -> only `Glob.submodules` / `Glob.andSubmodules`
        // (or default `lean_lib`) where `<prefix>/__ls_slot_<k>.lean` inherits the exact same lib.
        let shared_slot_lib_root = find_shared_slot_lib_root(rel.as_str(), &base_manifest.libs)
            .filter(|pfx| shared_slot_relpath(pfx, 0).is_ok());

        // P0-1: Every local project module in `transitive_imports` MUST already have a compiled
        // `.olean` in `project.path` (otherwise SharedHeaderSlot with `dependencyBuildMode=never`
        // cannot elaborate it).
        let all_local_deps_have_base_olean = transitive_imports.iter().all(|m| {
            if !base_manifest.mod_to_file.contains_key(m) {
                return true;
            }
            let stem = module_to_rel_stem(m);
            project
                .path
                .join(format!(".lake/build/lib/lean/{stem}.olean"))
                .is_file()
                || project
                    .path
                    .join(format!(".lake/build/lib/{stem}.olean"))
                    .is_file()
        });

        let route = route_check_guarded(
            rec.workspace_id.as_str(),
            project.name.as_str(),
            shared_slot_lib_root.as_deref(),
            header_sha256,
            &transitive_imports,
            &ws_local_modules,
            has_lakefile_override,
            &self.ws_dependency_build_mode,
            parsed_header.has_malformed_import,
            all_local_deps_have_base_olean,
        );

        let mut slot_project = project.clone();
        let mut slot_pin = layer_pin;
        if matches!(route, WorkerRoute::SharedHeaderSlot { .. })
            && let Some(sticky) =
                heavy_workspace_file_affinity(rec.workspace_id.as_str(), rel, &content)
        {
            if let Some((warm_layer_name, warm_slot_key)) =
                self.ephemeral_manager.find_warm_layer_for_sticky(&sticky)
                && warm_layer_name != project.name.as_str()
            {
                let mut reused = false;
                if self.lsp_pool.has_session(&warm_slot_key).await
                    && let Ok((warm_proj, wpin)) =
                        self.project_manager.get_project_pinned(&warm_layer_name)
                    && let Ok(warm_manifest) =
                        self.project_manager.get_or_scan_manifest(&warm_proj).await
                    && layers_have_identical_import_env(
                        &warm_proj,
                        &warm_manifest,
                        &project,
                        &base_manifest,
                        &transitive_imports,
                    )
                {
                    slot_project = warm_proj;
                    slot_pin = Some(wpin);
                    reused = true;
                }
                if !reused {
                    self.ephemeral_manager
                        .evict_stale_layer_slots(
                            &warm_layer_name,
                            std::slice::from_ref(&sticky),
                            false,
                            &self.lsp_pool,
                        )
                        .await;
                }
            }
            self.ephemeral_manager.record_ws_sticky(
                rec.workspace_id.as_str(),
                rel.as_str(),
                slot_project.name.as_str(),
                &sticky,
            );
        }

        Ok((project, slot_project, slot_pin, content, route))
    }

    async fn run_in_workspace<T, F, Fut>(
        &self,
        ws_id: &str,
        rel_files: &[RelPath],
        exec_timeout: Duration,
        use_check_gate: bool,
        op: F,
    ) -> Result<(Arc<WorkspaceRecord>, T), ApiError>
    where
        F: FnOnce(Arc<WorkspaceRecord>, Arc<LeanLspSession>, Instant) -> Fut,
        Fut: std::future::Future<Output = Result<T, ApiError>>,
    {
        self.ensure_ready()?;
        let rec = self.workspace_manager.get(ws_id)?;
        let _mb = self
            .mailbox
            .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
        let _permit = if use_check_gate {
            let queue_deadline = Instant::now() + crate::pool::check_queue_budget(exec_timeout);
            Some(self.check_gate.acquire(queue_deadline).await?)
        } else {
            None
        };
        let exec_deadline = Instant::now() + exec_timeout;
        let allowed_ro = self.project_manager.allowed_ro_roots();

        {
            let _fs = rec.fs_lock.lock().await;
            if rec.reclaimed.load(Ordering::Acquire) {
                return Err(ApiError::conflict(
                    "workspace_reclaimed",
                    format!("workspace was reclaimed: {ws_id}"),
                ));
            }
            for rel in rel_files {
                let resolved = resolve_readable_within_roots(&rec.path, rel, &allowed_ro)?;
                if !resolved.is_file() {
                    return Err(ApiError::not_found(
                        "file_not_found",
                        format!("file not found in workspace: {}", rel.as_str()),
                    ));
                }
            }
        }

        let rem = exec_deadline
            .checked_duration_since(Instant::now())
            .unwrap_or(Duration::from_millis(50));
        let proj_name = rec.project().name.as_str().to_owned();
        // P0-4: Inspect ALL `rel_files` so any un-opened cold file triggers ResourceScheduler
        // memory admission instead of only checking `rel_files.first()`!
        let open_docs = self.lsp_pool.open_doc_relpaths(ws_id).await;
        let target_rel = rel_files
            .iter()
            .map(RelPath::as_str)
            .find(|r| !open_docs.iter().any(|o| o == r))
            .or_else(|| rel_files.first().map(RelPath::as_str));
        let lease = self
            .lsp_pool
            .acquire_for_target(ws_id, Some(&proj_name), target_rel, rem)
            .await?;
        let sess = Arc::clone(lease.session());
        let out = op(Arc::clone(&rec), sess, exec_deadline).await;
        lease.release().await;
        rec.touch();
        Ok((rec, out?))
    }

    pub async fn check_workspace(
        &self,
        ws_id: &str,
        files: &[String],
        timeout_s: f64,
        include_error_goals: bool,
        max_error_goals: usize,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        if files.is_empty() {
            return Err(ApiError::bad_request(
                "invalid_request",
                "files must be non-empty",
            ));
        }
        let mut rel_files = Vec::with_capacity(files.len());
        for f in files {
            rel_files.push(RelPath::parse_writable(f)?);
        }
        let t0 = Instant::now();
        let exec_timeout = Duration::from_secs_f64(timeout_s.max(0.1));

        // Phase 2B: Route single-file checks through `lean_kernel::routing::route_check`!
        if rel_files.len() == 1 {
            let rel = &rel_files[0];
            let rec = self.workspace_manager.get(ws_id)?;
            let _mb = self
                .mailbox
                .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
            let (project, slot_project, _layer_pin, content, route) =
                self.decide_single_file_route(&rec, rel).await?;
            if let WorkerRoute::SharedHeaderSlot { lib_root, .. } = route {
                self.shared_header_slot_checks
                    .fetch_add(1, Ordering::Relaxed);
                let sticky = heavy_workspace_file_affinity(ws_id, rel, &content);
                let lsp_res = self
                    .ephemeral_manager
                    .check_shared_slot(
                        &slot_project,
                        &lib_root,
                        rel,
                        &content,
                        sticky,
                        exec_timeout,
                        include_error_goals,
                        max_error_goals,
                        &self.check_gate,
                        &self.lsp_pool,
                    )
                    .await?;
                rec.touch();
                let mut summary = summarize_check_results(&[lsp_res], t0.elapsed().as_secs_f64());
                if let Some(map) = summary.as_object_mut() {
                    map.insert("workspace_id".to_owned(), json!(ws_id));
                    map.insert("project".to_owned(), json!(project.name.as_str()));
                    map.insert("base_layer".to_owned(), json!(project.name.as_str()));
                    map.insert("toolchain".to_owned(), json!(project.toolchain));
                    map.insert("route".to_owned(), json!("shared_header_slot"));
                }
                return Ok(summary);
            }
            // Drop mailbox before `run_in_workspace` acquires it cleanly.
        }

        self.workspace_dedicated_checks
            .fetch_add(1, Ordering::Relaxed);
        let rel_clone = rel_files.clone();
        let (rec, results): (Arc<WorkspaceRecord>, Vec<LspCheckResult>) = self
            .run_in_workspace(
                ws_id,
                &rel_files,
                exec_timeout,
                true,
                move |_rec, sess, exec_deadline| async move {
                    let mut out = Vec::with_capacity(rel_clone.len());
                    for rel in &rel_clone {
                        let rem = exec_deadline
                            .checked_duration_since(Instant::now())
                            .unwrap_or(Duration::from_millis(50));
                        out.push(
                            sess.check(rel, rem, include_error_goals, max_error_goals)
                                .await?,
                        );
                    }
                    Ok(out)
                },
            )
            .await?;

        let project = rec.project();
        let mut summary = summarize_check_results(&results, t0.elapsed().as_secs_f64());
        if let Some(map) = summary.as_object_mut() {
            map.insert("workspace_id".to_owned(), json!(ws_id));
            map.insert("project".to_owned(), json!(project.name.as_str()));
            map.insert("base_layer".to_owned(), json!(project.name.as_str()));
            map.insert("toolchain".to_owned(), json!(project.toolchain));
            map.insert("route".to_owned(), json!("workspace_dedicated"));
        }
        Ok(summary)
    }

    pub async fn goal_workspace(
        &self,
        ws_id: &str,
        file_path: &str,
        line: OneBasedLine,
        col: Option<OneBasedCol>,
        timeout_s: f64,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let rel = RelPath::parse_writable(file_path)?;
        let t0 = Instant::now();
        let deadline = t0 + Duration::from_secs_f64(timeout_s.max(0.1));

        {
            let rec = self.workspace_manager.get(ws_id)?;
            let _mb = self
                .mailbox
                .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
            let (project, slot_project, _layer_pin, content, route) =
                self.decide_single_file_route(&rec, &rel).await?;
            if let WorkerRoute::SharedHeaderSlot { lib_root, .. } = route {
                self.shared_header_slot_checks
                    .fetch_add(1, Ordering::Relaxed);
                let sticky = heavy_workspace_file_affinity(ws_id, &rel, &content);
                let goal_fields = self
                    .ephemeral_manager
                    .goal_shared_slot(
                        &slot_project,
                        &lib_root,
                        &content,
                        sticky,
                        line,
                        col,
                        deadline,
                        &self.check_gate,
                        &self.lsp_pool,
                    )
                    .await?;
                rec.touch();
                let mut resp = json!({
                    "ok": true,
                    "workspace_id": ws_id,
                    "project": project.name.as_str(),
                    "base_layer": project.name.as_str(),
                    "toolchain": project.toolchain,
                    "file": rel.as_str(),
                    "line": line.get(),
                    "route": "shared_header_slot",
                    "elapsed_ms": (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0,
                });
                if let (Some(dst), Some(src)) = (resp.as_object_mut(), goal_fields.as_object()) {
                    for (k, v) in src {
                        dst.insert(k.clone(), v.clone());
                    }
                }
                return Ok(resp);
            }
        }

        self.workspace_dedicated_checks
            .fetch_add(1, Ordering::Relaxed);
        let rel_clone = rel.clone();
        let (rec, goal_fields) = self
            .run_in_workspace(
                ws_id,
                std::slice::from_ref(&rel),
                deadline
                    .checked_duration_since(Instant::now())
                    .unwrap_or(Duration::from_millis(50)),
                false,
                move |_rec, sess, exec_deadline| async move {
                    let rem = exec_deadline
                        .checked_duration_since(Instant::now())
                        .unwrap_or(Duration::from_millis(50));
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

        let project = rec.project();
        let mut resp = json!({
            "ok": true,
            "workspace_id": ws_id,
            "project": project.name.as_str(),
            "base_layer": project.name.as_str(),
            "toolchain": project.toolchain,
            "file": rel.as_str(),
            "line": line.get(),
            "route": "workspace_dedicated",
            "elapsed_ms": (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0,
        });
        if let (Some(dst), Some(src)) = (resp.as_object_mut(), goal_fields.as_object()) {
            for (k, v) in src {
                dst.insert(k.clone(), v.clone());
            }
        }
        Ok(resp)
    }

    pub async fn hover_workspace(
        &self,
        ws_id: &str,
        file_path: &str,
        line: OneBasedLine,
        col: OneBasedCol,
        timeout_s: f64,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let rel = RelPath::parse_writable(file_path)?;
        let t0 = Instant::now();
        let deadline = t0 + Duration::from_secs_f64(timeout_s.max(0.1));

        {
            let rec = self.workspace_manager.get(ws_id)?;
            let _mb = self
                .mailbox
                .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
            let (project, slot_project, _layer_pin, content, route) =
                self.decide_single_file_route(&rec, &rel).await?;
            if let WorkerRoute::SharedHeaderSlot { lib_root, .. } = route {
                self.shared_header_slot_checks
                    .fetch_add(1, Ordering::Relaxed);
                let sticky = heavy_workspace_file_affinity(ws_id, &rel, &content);
                let res = self
                    .ephemeral_manager
                    .hover_shared_slot(
                        &slot_project,
                        &lib_root,
                        &content,
                        sticky,
                        line,
                        col,
                        deadline,
                        &self.check_gate,
                        &self.lsp_pool,
                    )
                    .await?;
                rec.touch();
                return Ok(json!({
                    "ok": true,
                    "workspace_id": ws_id,
                    "project": project.name.as_str(),
                    "toolchain": project.toolchain,
                    "file": rel.as_str(),
                    "line": line.get(),
                    "col": col.get(),
                    "found": res.found,
                    "contents": res.contents,
                    "range": res.range,
                    "route": "shared_header_slot",
                    "elapsed_ms": (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0,
                }));
            }
        }

        self.workspace_dedicated_checks
            .fetch_add(1, Ordering::Relaxed);
        let rel_clone = rel.clone();
        let (rec, res) = self
            .run_in_workspace(
                ws_id,
                std::slice::from_ref(&rel),
                deadline
                    .checked_duration_since(Instant::now())
                    .unwrap_or(Duration::from_millis(50)),
                false,
                move |_rec, sess, exec_deadline| async move {
                    let rem = exec_deadline
                        .checked_duration_since(Instant::now())
                        .unwrap_or(Duration::from_millis(50));
                    sess.hover(&rel_clone, line, col, rem).await
                },
            )
            .await?;
        let project = rec.project();
        Ok(json!({
            "ok": true,
            "workspace_id": ws_id,
            "project": project.name.as_str(),
            "toolchain": project.toolchain,
            "file": rel.as_str(),
            "line": line.get(),
            "col": col.get(),
            "found": res.found,
            "contents": res.contents,
            "range": res.range,
            "route": "workspace_dedicated",
            "elapsed_ms": (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0,
        }))
    }

    pub async fn definition_workspace(
        &self,
        ws_id: &str,
        file_path: &str,
        line: OneBasedLine,
        col: OneBasedCol,
        preview_lines: usize,
        timeout_s: f64,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let rel = RelPath::parse_writable(file_path)?;
        let t0 = Instant::now();
        let deadline = t0 + Duration::from_secs_f64(timeout_s.max(0.1));

        {
            let rec = self.workspace_manager.get(ws_id)?;
            let _mb = self
                .mailbox
                .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
            let (project, slot_project, _layer_pin, content, route) =
                self.decide_single_file_route(&rec, &rel).await?;
            if let WorkerRoute::SharedHeaderSlot { lib_root, .. } = route {
                self.shared_header_slot_checks
                    .fetch_add(1, Ordering::Relaxed);
                let sticky = heavy_workspace_file_affinity(ws_id, &rel, &content);
                let res = self
                    .ephemeral_manager
                    .definition_shared_slot(
                        &slot_project,
                        &lib_root,
                        &rel,
                        &content,
                        sticky,
                        line,
                        col,
                        preview_lines,
                        deadline,
                        &self.check_gate,
                        &self.lsp_pool,
                    )
                    .await?;
                rec.touch();
                return Ok(json!({
                    "ok": true,
                    "workspace_id": ws_id,
                    "project": project.name.as_str(),
                    "toolchain": project.toolchain,
                    "file": rel.as_str(),
                    "line": line.get(),
                    "col": col.get(),
                    "found": res.found,
                    "locations": res.locations,
                    "route": "shared_header_slot",
                    "elapsed_ms": (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0,
                }));
            }
        }

        self.workspace_dedicated_checks
            .fetch_add(1, Ordering::Relaxed);
        let rel_clone = rel.clone();
        let allowed_ro_extra = self.project_manager.allowed_ro_roots();
        let (rec, res) = self
            .run_in_workspace(
                ws_id,
                std::slice::from_ref(&rel),
                deadline
                    .checked_duration_since(Instant::now())
                    .unwrap_or(Duration::from_millis(50)),
                false,
                move |rec, sess, exec_deadline| async move {
                    let rem = exec_deadline
                        .checked_duration_since(Instant::now())
                        .unwrap_or(Duration::from_millis(50));
                    let project = rec.project();
                    let mut allowed = vec![
                        rec.path.clone(),
                        project.path.clone(),
                        project.toolchain_dir.clone(),
                    ];
                    for r in allowed_ro_extra {
                        if !allowed.contains(&r) {
                            allowed.push(r);
                        }
                    }
                    for link in [
                        rec.path.join(".lake/packages"),
                        project.path.join(".lake/packages"),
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
                        &rec.path,
                        Some(&project.toolchain_dir),
                        Some(&project.path),
                        preview_lines,
                        rem,
                    )
                    .await
                },
            )
            .await?;
        let project = rec.project();
        Ok(json!({
            "ok": true,
            "workspace_id": ws_id,
            "project": project.name.as_str(),
            "toolchain": project.toolchain,
            "file": rel.as_str(),
            "line": line.get(),
            "col": col.get(),
            "found": res.found,
            "locations": res.locations,
            "route": "workspace_dedicated",
            "elapsed_ms": (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0,
        }))
    }

    pub async fn analyze_workspace(
        &self,
        ws_id: &str,
        files: Option<&[String]>,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        self.workspace_manager
            .analyze(ws_id, files, Some(&self.project_manager))
            .await
    }

    pub async fn build_workspace_blocking(
        &self,
        ws_id: &str,
        targets: Vec<String>,
        old: bool,
        timeout_s: Option<f64>,
        invalidate_dependents_of: Option<Vec<String>>,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let rec = self.workspace_manager.get(ws_id)?;
        let _mb = self
            .mailbox
            .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
        self.build_manager
            .run_blocking(
                rec,
                BuildRequest {
                    targets,
                    old,
                    timeout_s: timeout_s.unwrap_or(self.config.default_build_timeout_s),
                    invalidate_dependents_of,
                    lean_threads: None,
                },
            )
            .await
    }

    pub async fn submit_workspace_build(
        &self,
        ws_id: &str,
        targets: Vec<String>,
        old: bool,
        timeout_s: Option<f64>,
        invalidate_dependents_of: Option<Vec<String>>,
        wait: bool,
    ) -> Result<(u16, Value), ApiError> {
        self.ensure_ready()?;
        if wait {
            let res = self
                .build_workspace_blocking(ws_id, targets, old, timeout_s, invalidate_dependents_of)
                .await?;
            return Ok((200, res));
        }
        let rec = self.workspace_manager.get(ws_id)?;
        let job = self.build_manager.submit(
            rec,
            BuildRequest {
                targets,
                old,
                timeout_s: timeout_s.unwrap_or(self.config.default_build_timeout_s),
                invalidate_dependents_of,
                lean_threads: None,
            },
        )?;
        Ok((202, job.snapshot_json()))
    }

    pub fn get_build(
        &self,
        build_id: &str,
        log_offset: u64,
        max_log_bytes: usize,
    ) -> Result<Value, ApiError> {
        self.build_manager
            .get_build_json(build_id, log_offset, max_log_bytes)
    }

    pub fn cancel_build(&self, build_id: &str) -> Result<Value, ApiError> {
        self.build_manager.cancel(build_id, "cancelled")
    }

    pub async fn axioms_workspace(
        &self,
        ws_id: &str,
        module: &str,
        declarations: &[String],
        timeout_s: f64,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let _mb = self
            .mailbox
            .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
        let base_roots = self.project_manager.base_project_roots();
        self.workspace_manager
            .inspect_axioms(
                ws_id,
                module,
                declarations,
                Duration::from_secs_f64(timeout_s.max(0.1)),
                &self.sandbox,
                Some(self.project_manager.promoted_root()),
                &base_roots,
                self.axioms_runner.as_ref(),
            )
            .await
    }

    pub async fn promote_workspace(
        &self,
        ws_id: &str,
        name: Option<&str>,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let rec = self.workspace_manager.get(ws_id)?;
        let _mb = self
            .mailbox
            .acquire(ws_id, self.config.max_pending_checks_per_workspace)?;
        rec.touch();
        let _fs = rec.fs_lock.lock().await;
        if rec.reclaimed.load(Ordering::Acquire) {
            return Err(ApiError::conflict(
                "workspace_reclaimed",
                format!("workspace was reclaimed: {ws_id}"),
            ));
        }
        let mut active_names: HashSet<String> = self
            .workspace_manager
            .list_active()
            .into_iter()
            .map(|r| r.project().name.as_str().to_owned())
            .collect();
        for l in self.ephemeral_manager.active_warm_layer_names() {
            active_names.insert(l);
        }
        let (parent, ws_manifest) = {
            let meta = rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            (meta.project.clone(), meta.manifest.clone())
        };
        let pm = Arc::clone(&self.project_manager);
        let ws_id_owned = ws_id.to_owned();
        let ws_path = rec.path.clone();
        let name_owned = name.map(ToOwned::to_owned);
        let (spec, evicted) = tokio::task::spawn_blocking(move || {
            pm.promote_workspace_dir(
                &ws_id_owned,
                &ws_path,
                &parent,
                name_owned.as_deref(),
                &active_names,
                Some(&ws_manifest),
            )
        })
        .await
        .map_err(|e| {
            ApiError::server_error(
                500,
                "promote_failed",
                false,
                format!("workspace promote task failed: {e}"),
            )
        })??;
        rec.touch();
        drop(_fs);

        for old_spec in evicted {
            self.ephemeral_manager
                .on_layer_removed(old_spec.name.as_str(), &self.lsp_pool)
                .await;
            let old_path = old_spec.path;
            let _ = tokio::task::spawn_blocking(move || fs::remove_dir_all(&old_path)).await;
        }

        Ok(json!({
            "ok": true,
            "layer": spec.to_wire_json(),
        }))
    }

    pub async fn delete_workspace(&self, ws_id: &str) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let _ = self.workspace_manager.get(ws_id)?;
        // P1-1: Cancel any active builds for `ws_id` BEFORE awaiting `rec.fs_lock`!
        self.build_manager
            .cancel_for_workspace(ws_id, "workspace_deleted");
        self.lsp_pool.evict(ws_id, false, true).await;
        self.ephemeral_manager
            .evict_workspace_sticky_slots(ws_id, &self.lsp_pool)
            .await;
        self.workspace_manager.delete(ws_id).await?;
        Ok(json!({ "ok": true, "deleted": ws_id }))
    }

    pub async fn delete_layer(&self, name: &str) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let mut refs: Vec<String> = self
            .workspace_manager
            .list_active()
            .into_iter()
            .filter(|r| r.project().name.as_str() == name)
            .map(|r| r.workspace_id.as_str().to_owned())
            .collect();
        refs.sort();
        let removed = self.project_manager.delete_layer(name, &refs)?;
        self.ephemeral_manager
            .on_layer_removed(name, &self.lsp_pool)
            .await;
        let removed_path = removed.path;
        let _ = tokio::task::spawn_blocking(move || fs::remove_dir_all(&removed_path)).await;
        Ok(json!({ "ok": true, "deleted": name }))
    }
}
