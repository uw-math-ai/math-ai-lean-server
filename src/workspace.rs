//! Persistent CoW workspaces: inline UTF-8 `sync`, sub-10ms `OverlayTrie` `rebase`,
//! read-only `--stdin` `axioms`, and workspace scanning/artifact helpers.

use crate::ProjectSpec;
use crate::imports::{
    artifact_relpaths_for_module, compute_reverse_import_closure, extract_lean_imports,
    module_to_rel_stem, parse_lakefile_src_dirs, relpath_to_module,
    select_invalidated_open_docs_with_own_module,
};
use crate::lean::{
    ApiError, Blame, LeanDeclName, LeanModuleName, RelPath, Sha256Hex, WorkspaceId,
    parse_axioms_output, render_axioms_driver, sha256_hex,
};
use crate::lsp::{WATCHED_FILE_CHANGED, WATCHED_FILE_CREATED, WATCHED_FILE_DELETED};
use crate::overlay::{
    OverlayTrie, apply_fs_ops, list_layer_dir_from_map, materialize_cow_dir_with_trie,
    prune_empty_parents, resolve_readable_within_roots, resolve_within_root_no_symlinks,
    validate_writable_or_tracked_symlink, write_file_atomic,
};
use crate::pool::LspPool;
use crate::projects::{
    LayerManifest, LayerPin, ProjectManager, build_mount_plan_with_promoted_root,
    overlay_import_graph,
};
use crate::sandbox::{DirRole, Sandbox, monotonic_ms};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex as StdMutex};
use std::time::{Duration, Instant};
use tokio::sync::Mutex as TokioMutex;

pub const LAKE_CONFIG_FILES: &[&str] = &[
    "lean-toolchain",
    "lakefile.toml",
    "lakefile.lean",
    "lake-manifest.json",
];

fn is_lake_config_file(rel: &str) -> bool {
    LAKE_CONFIG_FILES.contains(&rel)
}

pub fn read_src_dirs(root: &Path) -> Vec<String> {
    let toml = fs::read_to_string(root.join("lakefile.toml")).ok();
    let lean = fs::read_to_string(root.join("lakefile.lean")).ok();
    parse_lakefile_src_dirs(toml.as_deref(), lean.as_deref())
}

fn walk_workspace_files_rec(
    cur_dir: &Path,
    rel_prefix: &str,
    depth: usize,
    skip_lake_config: bool,
    skip_tmp: bool,
    visited: &mut HashSet<PathBuf>,
    out: &mut Vec<(String, PathBuf)>,
) {
    let Ok(rd) = fs::read_dir(cur_dir) else {
        return;
    };
    let mut entries: Vec<_> = rd.flatten().collect();
    entries.sort_by_key(|e| e.file_name());
    for entry in entries {
        let name_os = entry.file_name();
        let Some(name) = name_os.to_str() else {
            continue;
        };
        let skip = (depth == 1
            && (matches!(name, ".lake" | ".git")
                || (skip_lake_config && is_lake_config_file(name))))
            || (depth > 1 && name == ".git")
            || (skip_tmp && (name.starts_with(".tmp-") || name.starts_with(".staging-")));
        if skip {
            continue;
        }
        let path = entry.path();
        let rel = if rel_prefix.is_empty() {
            name.to_owned()
        } else {
            format!("{rel_prefix}/{name}")
        };
        let Ok(meta) = fs::metadata(&path) else {
            continue;
        };
        if meta.is_dir() {
            let canon = fs::canonicalize(&path).unwrap_or_else(|_| path.clone());
            if visited.insert(canon) {
                walk_workspace_files_rec(
                    &path,
                    &rel,
                    depth + 1,
                    skip_lake_config,
                    skip_tmp,
                    visited,
                    out,
                );
            }
        } else if meta.is_file() {
            out.push((rel, path));
        }
    }
}

fn walk_workspace_files(root: &Path, skip_cfg: bool, skip_tmp: bool) -> Vec<(String, PathBuf)> {
    let mut out = Vec::new();
    let mut visited =
        HashSet::from([fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf())]);
    walk_workspace_files_rec(root, "", 1, skip_cfg, skip_tmp, &mut visited, &mut out);
    out
}

pub type WorkspaceManifestScan = (
    BTreeMap<String, Sha256Hex>,
    Vec<String>,
    BTreeMap<String, Vec<String>>,
    BTreeMap<String, String>,
);

pub fn scan_workspace_manifest_and_imports(root: &Path) -> WorkspaceManifestScan {
    let src_dirs = read_src_dirs(root);
    let (mut manifest, mut mod_imports, mut mod_to_file) =
        (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    for (rel, path) in walk_workspace_files(root, false, true) {
        if let Ok(bytes) = fs::read(&path) {
            let sha = sha256_hex(&bytes);
            if rel.ends_with(".lean")
                && !is_lake_config_file(&rel)
                && let Some(m) = relpath_to_module(&rel, &src_dirs)
            {
                mod_to_file.insert(m.clone(), rel.clone());
                mod_imports.insert(m, extract_lean_imports(&String::from_utf8_lossy(&bytes)));
            }
            manifest.insert(rel, sha);
        }
    }
    (manifest, src_dirs, mod_imports, mod_to_file)
}

pub fn scan_workspace_import_graph(root: &Path) -> crate::projects::OverlayImportGraph {
    let (_, src_dirs, mod_imports, mod_to_file) = scan_workspace_manifest_and_imports(root);
    (mod_imports, mod_to_file, src_dirs)
}

/// Returns `true` when `.lake` or `.lake/build` is still an unsplit symlink into an
/// immutable base layer.
/// Invariant: callers must never delete or overwrite `.olean` files while this is `true`,
/// because doing so would mutate the shared layer underneath other workspaces.
fn is_lake_build_symlinked(ws_dir: &Path) -> bool {
    ws_dir
        .join(".lake")
        .symlink_metadata()
        .is_ok_and(|meta| meta.file_type().is_symlink())
        || ws_dir
            .join(".lake/build")
            .symlink_metadata()
            .is_ok_and(|meta| meta.file_type().is_symlink())
}

pub fn purge_module_artifacts(ws_dir: &Path, rel_or_mod: &str, src_dirs: &[String]) -> Vec<String> {
    if is_lake_build_symlinked(ws_dir) {
        return Vec::new();
    }
    let module = if rel_or_mod.ends_with(".lean") {
        relpath_to_module(rel_or_mod, src_dirs)
            .unwrap_or_else(|| rel_or_mod.trim_end_matches(".lean").replace('/', "."))
    } else {
        rel_or_mod.to_owned()
    };
    let mut purged = Vec::new();
    for rel in artifact_relpaths_for_module(&module) {
        if let Ok(rel_path) = RelPath::parse(&rel)
            && let Ok(abs_path) = resolve_within_root_no_symlinks(ws_dir, &rel_path, true)
            && abs_path.symlink_metadata().is_ok()
            && fs::remove_file(&abs_path).is_ok()
        {
            purged.push(rel);
        }
    }
    purged
}

fn restore_base_module_artifacts(
    base_dir: &Path,
    ws_dir: &Path,
    rel_file: &str,
    src_dirs: &[String],
    allowed_ro: &[PathBuf],
) {
    if is_lake_build_symlinked(ws_dir) {
        return;
    }
    let Some(module) = relpath_to_module(rel_file, src_dirs) else {
        return;
    };
    for art_rel in artifact_relpaths_for_module(&module) {
        if let Ok(rel_path) = RelPath::parse(&art_rel)
            && let Ok(src) = resolve_readable_within_roots(base_dir, &rel_path, allowed_ro)
            && src.is_file()
            && let Ok(dst) = resolve_within_root_no_symlinks(ws_dir, &rel_path, true)
            && let Ok(bytes) = fs::read(&src)
        {
            let _ = write_file_atomic(&dst, &bytes);
        }
    }
}

/// Output of applying an inline workspace sync batch on the blocking I/O pool.
struct SyncApplyOutcome {
    created: Vec<String>,
    updated: Vec<String>,
    unchanged: Vec<String>,
    deleted: Vec<String>,
    restored: Vec<String>,
    purged: Vec<String>,
    events: Vec<(RelPath, u32)>,
    trie: OverlayTrie,
    manifest: BTreeMap<String, Sha256Hex>,
    overlay_files: BTreeMap<String, Sha256Hex>,
    deleted_local_modules: BTreeSet<String>,
    built_local_modules: BTreeSet<String>,
    manifest_sha256: Sha256Hex,
}

fn compute_manifest_sha256(manifest: &BTreeMap<String, Sha256Hex>) -> Sha256Hex {
    let mut buf = String::new();
    for (k, v) in manifest {
        buf.push_str(k);
        buf.push('\0');
        buf.push_str(v.as_str());
        buf.push('\n');
    }
    sha256_hex(buf.as_bytes())
}

// ── WorkspaceRecord & WorkspaceManager ──────────────────────────────────────

pub struct WorkspaceRecord {
    pub workspace_id: WorkspaceId,
    pub path: PathBuf,
    pub fs_lock: Arc<TokioMutex<()>>,
    pub inner: StdMutex<WorkspaceMeta>,
    pub last_used_ms: AtomicU64,
    pub reclaimed: AtomicBool,
    pub dirty: AtomicBool,
}

#[derive(Debug)]
pub struct WorkspaceMeta {
    pub project: ProjectSpec,
    pub layer_pin: Option<LayerPin>,
    pub trie: OverlayTrie,
    pub overlay_files: BTreeMap<String, Sha256Hex>,
    pub built_local_modules: BTreeSet<String>,
    pub deleted_local_modules: BTreeSet<String>,
    pub manifest: BTreeMap<String, Sha256Hex>,
    pub manifest_sha256: Option<Sha256Hex>,
}

impl WorkspaceRecord {
    pub fn project(&self) -> ProjectSpec {
        self.inner
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .project
            .clone()
    }

    pub fn touch(&self) {
        self.last_used_ms.store(monotonic_ms(), Ordering::Release);
    }
}

#[derive(Default)]
struct WorkspaceRegistry {
    records: HashMap<String, Arc<WorkspaceRecord>>,
    in_flight: HashSet<String>,
}

struct InFlightGuard {
    registry: Arc<StdMutex<WorkspaceRegistry>>,
    ws_id: String,
}

impl Drop for InFlightGuard {
    fn drop(&mut self) {
        if let Ok(mut reg) = self.registry.lock() {
            reg.in_flight.remove(&self.ws_id);
        }
    }
}

pub struct WorkspaceManager {
    root: PathBuf,
    registry: Arc<StdMutex<WorkspaceRegistry>>,
}

fn workspace_busy_err(ws_id: &str) -> ApiError {
    ApiError::new(
        409,
        "workspace_busy",
        Blame::Server,
        true,
        format!("workspace {ws_id:?} is currently being created or deleted"),
    )
}

impl WorkspaceManager {
    pub fn new(work_root: &Path) -> Result<Self, ApiError> {
        let root = work_root.join("workspaces");
        fs::create_dir_all(&root).map_err(|e| {
            ApiError::server_error(
                500,
                "workspace_root_init_failed",
                false,
                format!("failed creating {}: {e}", root.display()),
            )
        })?;
        Ok(Self {
            root,
            registry: Arc::new(StdMutex::new(WorkspaceRegistry::default())),
        })
    }

    pub fn get(&self, ws_id: &str) -> Result<Arc<WorkspaceRecord>, ApiError> {
        let g = self.registry.lock().unwrap_or_else(|e| e.into_inner());
        if g.in_flight.contains(ws_id) {
            return Err(workspace_busy_err(ws_id));
        }
        match g.records.get(ws_id) {
            Some(r) if !r.reclaimed.load(Ordering::Acquire) => Ok(Arc::clone(r)),
            _ => Err(ApiError::not_found(
                "unknown_workspace",
                format!("unknown workspace: {ws_id}"),
            )),
        }
    }

    pub fn list_active(&self) -> Vec<Arc<WorkspaceRecord>> {
        self.registry
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .records
            .values()
            .filter(|r| !r.reclaimed.load(Ordering::Acquire))
            .cloned()
            .collect()
    }

    pub fn count(&self) -> usize {
        self.list_active().len()
    }

    pub async fn delete(&self, ws_id: &str) -> Result<Option<Arc<WorkspaceRecord>>, ApiError> {
        let (rec, _flight) = {
            let mut g = self.registry.lock().unwrap_or_else(|e| e.into_inner());
            if g.in_flight.contains(ws_id) {
                return Err(workspace_busy_err(ws_id));
            }
            let Some(r) = g.records.remove(ws_id) else {
                return Ok(None);
            };
            r.reclaimed.store(true, Ordering::Release);
            g.in_flight.insert(ws_id.to_owned());
            (
                r,
                InFlightGuard {
                    registry: Arc::clone(&self.registry),
                    ws_id: ws_id.to_owned(),
                },
            )
        };
        {
            let _fs = rec.fs_lock.lock().await;
            let path = rec.path.clone();
            let _ = tokio::task::spawn_blocking(move || fs::remove_dir_all(&path)).await;
        }
        Ok(Some(rec))
    }

    pub async fn reap_if_expired<F>(&self, ws_id: &str, ttl_ms: u64, is_idle: F) -> bool
    where
        F: FnOnce() -> bool,
    {
        let (rec, _flight) = {
            let mut g = self.registry.lock().unwrap_or_else(|e| e.into_inner());
            if g.in_flight.contains(ws_id) {
                return false;
            }
            let Some(ex) = g.records.get(ws_id) else {
                return false;
            };
            if monotonic_ms().saturating_sub(ex.last_used_ms.load(Ordering::Acquire)) <= ttl_ms
                || !is_idle()
            {
                return false;
            }
            let r = g.records.remove(ws_id).expect("present");
            r.reclaimed.store(true, Ordering::Release);
            g.in_flight.insert(ws_id.to_owned());
            (
                r,
                InFlightGuard {
                    registry: Arc::clone(&self.registry),
                    ws_id: ws_id.to_owned(),
                },
            )
        };
        let _fs = rec.fs_lock.lock().await;
        let path = rec.path.clone();
        let _ = tokio::task::spawn_blocking(move || fs::remove_dir_all(&path)).await;
        true
    }

    pub fn collect_expired(&self, ttl_ms: u64) -> Vec<String> {
        let now = monotonic_ms();
        self.list_active()
            .into_iter()
            .filter(|r| now.saturating_sub(r.last_used_ms.load(Ordering::Acquire)) > ttl_ms)
            .map(|r| r.workspace_id.as_str().to_owned())
            .collect()
    }

    async fn get_or_create_record(
        &self,
        ws_id: &WorkspaceId,
        project: &ProjectSpec,
        pm: &ProjectManager,
    ) -> Result<Arc<WorkspaceRecord>, ApiError> {
        let _flight = {
            let mut g = self.registry.lock().unwrap_or_else(|e| e.into_inner());
            if g.in_flight.contains(ws_id.as_str()) {
                return Err(workspace_busy_err(ws_id.as_str()));
            }
            if let Some(ex) = g.records.get(ws_id.as_str())
                && !ex.reclaimed.load(Ordering::Acquire)
            {
                let cur = ex.project();
                if cur.name != project.name {
                    return Err(ApiError::conflict(
                        "workspace_project_mismatch",
                        format!(
                            "workspace {:?} belongs to project {:?}, not {:?}",
                            ws_id.as_str(),
                            cur.name.as_str(),
                            project.name.as_str()
                        ),
                    ));
                }
                return Ok(Arc::clone(ex));
            }
            g.in_flight.insert(ws_id.as_str().to_owned());
            InFlightGuard {
                registry: Arc::clone(&self.registry),
                ws_id: ws_id.as_str().to_owned(),
            }
        };

        let (_, layer_pin) = pm.get_project_pinned(project.name.as_str())?;
        let cached_layer = pm.get_or_scan_manifest(project).await?;

        let (root, ws_name, proj_clone) = (
            self.root.clone(),
            ws_id.as_str().to_owned(),
            project.clone(),
        );
        let (ws_dir, trie, manifest, sha) = tokio::task::spawn_blocking(move || {
            let staging = root.join(format!(
                ".staging-{ws_name}-{}",
                &uuid::Uuid::new_v4().simple().to_string()[..10]
            ));
            let ws_dir = root.join(&ws_name);
            let res = (|| -> Result<_, ApiError> {
                let trie = materialize_cow_dir_with_trie(&proj_clone, &staging, true)?;
                let mut m: BTreeMap<String, Sha256Hex> = cached_layer
                    .files
                    .iter()
                    .filter(|(k, _)| *k != "Scratch.lean" && !k.split('/').any(|c| c == ".git"))
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect();
                for cfg in LAKE_CONFIG_FILES {
                    if !m.contains_key(*cfg)
                        && let Ok(b) = fs::read(staging.join(cfg))
                    {
                        m.insert((*cfg).to_owned(), sha256_hex(&b));
                    }
                }
                let sha = compute_manifest_sha256(&m);
                if ws_dir.symlink_metadata().is_ok() {
                    let _ = fs::remove_dir_all(&ws_dir);
                }
                fs::rename(&staging, &ws_dir).map_err(|e| {
                    ApiError::server_error(
                        500,
                        "materialize_failed",
                        false,
                        format!("failed committing workspace {ws_name}: {e}"),
                    )
                })?;
                Ok((ws_dir, trie, m, sha))
            })();
            if res.is_err() {
                let _ = fs::remove_dir_all(&staging);
            }
            res
        })
        .await
        .map_err(|e| ApiError::server_error(500, "materialize_failed", false, format!("{e}")))??;

        let rec = Arc::new(WorkspaceRecord {
            workspace_id: ws_id.clone(),
            path: ws_dir,
            fs_lock: Arc::new(TokioMutex::new(())),
            inner: StdMutex::new(WorkspaceMeta {
                project: project.clone(),
                layer_pin: Some(layer_pin),
                trie,
                overlay_files: BTreeMap::new(),
                built_local_modules: BTreeSet::new(),
                deleted_local_modules: BTreeSet::new(),
                manifest,
                manifest_sha256: Some(sha),
            }),
            last_used_ms: AtomicU64::new(monotonic_ms()),
            reclaimed: AtomicBool::new(false),
            dirty: AtomicBool::new(false),
        });
        self.registry
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .records
            .insert(ws_id.as_str().to_owned(), Arc::clone(&rec));
        Ok(rec)
    }

    // ── Inline UTF-8 sync ───────────────────────────────────────────────────

    #[allow(clippy::too_many_arguments)]
    pub async fn sync_inline(
        &self,
        ws_id: &WorkspaceId,
        project: &ProjectSpec,
        files: &BTreeMap<String, String>,
        deleted_files: &[String],
        restore_to_base: &[String],
        full: bool,
        pm: &ProjectManager,
        lsp_pool: &LspPool,
    ) -> Result<Value, ApiError> {
        let mut norm_files = BTreeMap::new();
        for (p, c) in files {
            norm_files.insert(RelPath::parse_writable(p)?, c.as_bytes().to_vec());
        }
        let mut norm_del = BTreeSet::new();
        for p in deleted_files {
            norm_del.insert(RelPath::parse_writable(p)?);
        }
        let mut norm_res = BTreeSet::new();
        for p in restore_to_base {
            norm_res.insert(RelPath::parse_writable(p)?);
        }
        for rel in norm_files.keys() {
            if norm_del.contains(rel) || norm_res.contains(rel) {
                return Err(ApiError::bad_request(
                    "conflicting_sync_paths",
                    format!(
                        "path {:?} cannot appear in multiple sync sets",
                        rel.as_str()
                    ),
                ));
            }
        }

        let rec = self.get_or_create_record(ws_id, project, pm).await?;
        let _fs = rec.fs_lock.lock().await;
        if rec.reclaimed.load(Ordering::Acquire) {
            return Err(ApiError::conflict(
                "workspace_reclaimed",
                format!("workspace was reclaimed: {}", ws_id.as_str()),
            ));
        }
        let cur_proj = rec.project();
        let cached_base = pm.get_cached_manifest(&cur_proj);
        let layer_paths = pm.layer_paths_map();
        let allowed_ro = pm.allowed_ro_roots();
        let (prev_manifest, prev_overlay, mut trie, mut del_mods, mut built_mods) = {
            let m = rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            (
                m.manifest.clone(),
                m.overlay_files.clone(),
                m.trie.clone(),
                m.deleted_local_modules.clone(),
                m.built_local_modules.clone(),
            )
        };
        let (ws_path, proj_path) = (rec.path.clone(), cur_proj.path.clone());

        let out = tokio::task::spawn_blocking(move || -> Result<_, ApiError> {
            let mut base_cache: BTreeMap<String, Option<Sha256Hex>> = BTreeMap::new();
            let mut get_base_sha = |rel: &str| -> Option<Sha256Hex> {
                if let Some(lm) = cached_base.as_deref() {
                    return lm.files.get(rel).cloned();
                }
                base_cache
                    .entry(rel.to_owned())
                    .or_insert_with(|| {
                        let rp = RelPath::parse(rel).ok()?;
                        let p = resolve_readable_within_roots(&proj_path, &rp, &allowed_ro).ok()?;
                        p.is_file()
                            .then(|| fs::read(&p).ok().map(|b| sha256_hex(&b)))
                            .flatten()
                    })
                    .clone()
            };

            for (rel, data) in &norm_files {
                let d = sha256_hex(data);
                if is_lake_config_file(rel.as_str())
                    && get_base_sha(rel.as_str()).as_ref() != Some(&d)
                {
                    return Err(ApiError::conflict(
                        "metadata_change_requires_layer_rebuild",
                        format!("modifying {} requires a layer rebuild", rel.as_str()),
                    ));
                }
                validate_writable_or_tracked_symlink(&ws_path, rel, &trie, &allowed_ro)?;
            }
            for rel in &norm_del {
                if is_lake_config_file(rel.as_str())
                    && (get_base_sha(rel.as_str()).is_some()
                        || ws_path.join(rel.as_str()).symlink_metadata().is_ok())
                {
                    return Err(ApiError::conflict(
                        "metadata_change_requires_layer_rebuild",
                        format!("deleting {} requires a layer rebuild", rel.as_str()),
                    ));
                }
                validate_writable_or_tracked_symlink(&ws_path, rel, &trie, &allowed_ro)?;
            }
            for rel in &norm_res {
                validate_writable_or_tracked_symlink(&ws_path, rel, &trie, &allowed_ro)?;
            }

            let src_dirs = cached_base
                .as_deref()
                .map(|lm| lm.src_dirs.clone())
                .unwrap_or_else(|| read_src_dirs(&ws_path));
            let (mut created, mut updated, mut unchanged, mut deleted, mut restored) =
                (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
            let (mut purged, mut events) = (BTreeSet::new(), Vec::new());
            let (mut new_manifest, mut new_overlay) = (prev_manifest, prev_overlay);

            let mut to_delete = norm_del;
            if full {
                let existing: Vec<String> = new_overlay
                    .keys()
                    .chain(new_manifest.keys())
                    .filter(|k| k.ends_with(".lean") && !is_lake_config_file(k))
                    .cloned()
                    .collect();
                for k in existing {
                    if let Ok(r) = RelPath::parse_writable(&k)
                        && !norm_files.contains_key(&r)
                        && !norm_res.contains(&r)
                    {
                        to_delete.insert(r);
                    }
                }
            }

            let (mut to_split, mut prev_existed, mut disk_unchanged) =
                (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
            for (rel, data) in &norm_files {
                let d = sha256_hex(data);
                let bsha = get_base_sha(rel.as_str());
                let p = ws_path.join(rel.as_str());
                if p.symlink_metadata().is_ok() || p.is_file() {
                    prev_existed.insert(rel.as_str().to_owned());
                }
                let same = if trie.is_beneath_symlink(rel.as_str()) {
                    bsha.as_ref() == Some(&d) && p.is_file()
                } else {
                    p.symlink_metadata().is_ok_and(|m| m.file_type().is_file())
                        && fs::read(&p).ok().map(|b| sha256_hex(&b)) == Some(d)
                };
                if same {
                    disk_unchanged.insert(rel.as_str().to_owned());
                } else {
                    to_split.insert(rel.as_str().to_owned());
                }
            }
            let add_art_splits = |rel: &str, set: &mut BTreeSet<String>| {
                if rel.ends_with(".lean")
                    && !is_lake_config_file(rel)
                    && let Some(m) = relpath_to_module(rel, &src_dirs)
                {
                    set.extend(artifact_relpaths_for_module(&m));
                }
            };
            for rel in &norm_res {
                to_split.insert(rel.as_str().to_owned());
                add_art_splits(rel.as_str(), &mut to_split);
            }
            for rel in &to_delete {
                if !is_lake_config_file(rel.as_str()) {
                    let p = ws_path.join(rel.as_str());
                    if p.symlink_metadata().is_ok() || p.is_file() {
                        prev_existed.insert(rel.as_str().to_owned());
                    }
                    to_split.insert(rel.as_str().to_owned());
                    add_art_splits(rel.as_str(), &mut to_split);
                }
            }

            if !to_split.is_empty() {
                let ops = trie.split_for_writable_paths(&to_split, |lid, d| {
                    list_layer_dir_from_map(&layer_paths, lid, d)
                });
                apply_fs_ops(&ws_path, &ops, &layer_paths).map_err(|e| {
                    ApiError::server_error(500, "sync_split_failed", false, format!("{e}"))
                })?;
            }

            for (rel, data) in &norm_files {
                let d = sha256_hex(data);
                let bsha = get_base_sha(rel.as_str());
                if disk_unchanged.contains(rel.as_str()) {
                    unchanged.push(rel.as_str().to_owned());
                } else {
                    let target = resolve_within_root_no_symlinks(&ws_path, rel, true)?;
                    write_file_atomic(&target, data).map_err(|e| {
                        ApiError::server_error(500, "sync_write_failed", false, format!("{e}"))
                    })?;
                    trie.set_writable_sha256(rel.as_str(), Some(d.clone()));
                    if prev_existed.contains(rel.as_str()) {
                        updated.push(rel.as_str().to_owned());
                        events.push((rel.clone(), WATCHED_FILE_CHANGED));
                    } else {
                        created.push(rel.as_str().to_owned());
                        events.push((rel.clone(), WATCHED_FILE_CREATED));
                    }
                }
                let was_ov = new_overlay.contains_key(rel.as_str());
                let mod_opt = rel
                    .as_str()
                    .ends_with(".lean")
                    .then(|| relpath_to_module(rel.as_str(), &src_dirs))
                    .flatten();
                let was_del_or_built = mod_opt
                    .as_ref()
                    .is_some_and(|m| del_mods.contains(m) || built_mods.contains(m));
                if let Some(ref m) = mod_opt {
                    del_mods.remove(m);
                }
                new_manifest.insert(rel.as_str().to_owned(), d.clone());
                if bsha.as_ref() == Some(&d) {
                    new_overlay.remove(rel.as_str());
                    if was_ov || was_del_or_built {
                        restore_converged_module_artifacts(
                            &mut trie,
                            &ws_path,
                            &proj_path,
                            &layer_paths,
                            rel.as_str(),
                            &src_dirs,
                            &allowed_ro,
                            &mut built_mods,
                        );
                    }
                } else {
                    new_overlay.insert(rel.as_str().to_owned(), d);
                }
            }

            for rel in &norm_res {
                let base_src = resolve_readable_within_roots(&proj_path, rel, &allowed_ro)
                    .ok()
                    .filter(|p| p.is_file());
                let target = resolve_within_root_no_symlinks(&ws_path, rel, true)?;
                if let Some(src) = base_src {
                    let data = fs::read(&src).map_err(|e| {
                        ApiError::server_error(500, "restore_failed", false, format!("{e}"))
                    })?;
                    let d = sha256_hex(&data);
                    write_file_atomic(&target, &data).map_err(|e| {
                        ApiError::server_error(500, "restore_failed", false, format!("{e}"))
                    })?;
                    trie.set_writable_sha256(rel.as_str(), Some(d.clone()));
                    if rel.as_str().ends_with(".lean") {
                        purged.extend(purge_module_artifacts(&ws_path, rel.as_str(), &src_dirs));
                        restore_base_module_artifacts(
                            &proj_path,
                            &ws_path,
                            rel.as_str(),
                            &src_dirs,
                            &allowed_ro,
                        );
                        if let Some(m) = relpath_to_module(rel.as_str(), &src_dirs) {
                            del_mods.remove(&m);
                            built_mods.remove(&m);
                        }
                    }
                    new_overlay.remove(rel.as_str());
                    new_manifest.insert(rel.as_str().to_owned(), d);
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
                let target = resolve_within_root_no_symlinks(&ws_path, rel, true)?;
                let mut removed = false;
                if let Ok(md) = target.symlink_metadata() {
                    let ok = if md.file_type().is_dir() {
                        fs::remove_dir_all(&target).is_ok()
                    } else {
                        fs::remove_file(&target).is_ok()
                    };
                    if ok {
                        prune_empty_parents(&target, &ws_path);
                        removed = true;
                    }
                }
                trie.remove_writable_path(rel.as_str());
                if rel.as_str().ends_with(".lean") {
                    for art in purge_module_artifacts(&ws_path, rel.as_str(), &src_dirs) {
                        trie.remove_writable_path(&art);
                        purged.insert(art);
                    }
                    if let Some(m) = relpath_to_module(rel.as_str(), &src_dirs) {
                        del_mods.insert(m.clone());
                        built_mods.remove(&m);
                    }
                }
                let removed_overlay = new_overlay.remove(rel.as_str()).is_some();
                let removed_manifest = new_manifest.remove(rel.as_str()).is_some();
                if removed
                    || prev_existed.contains(rel.as_str())
                    || removed_overlay
                    || removed_manifest
                {
                    deleted.push(rel.as_str().to_owned());
                    events.push((rel.clone(), WATCHED_FILE_DELETED));
                }
            }
            let manifest_sha256 = compute_manifest_sha256(&new_manifest);
            Ok(SyncApplyOutcome {
                created,
                updated,
                unchanged,
                deleted,
                restored,
                purged: purged.into_iter().collect(),
                events,
                trie,
                manifest: new_manifest,
                overlay_files: new_overlay,
                deleted_local_modules: del_mods,
                built_local_modules: built_mods,
                manifest_sha256,
            })
        })
        .await
        .map_err(|e| ApiError::server_error(500, "sync_join_failed", false, format!("{e}")))??;

        let file_count = out.manifest.len();
        let overlay_files: Vec<String> = out.overlay_files.keys().cloned().collect();
        {
            let mut meta = rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            meta.trie = out.trie;
            meta.manifest = out.manifest;
            meta.overlay_files = out.overlay_files;
            meta.deleted_local_modules = out.deleted_local_modules;
            meta.built_local_modules = out.built_local_modules;
            meta.manifest_sha256 = Some(out.manifest_sha256.clone());
        }
        rec.touch();

        let close_open = !out.purged.is_empty()
            || !out.restored.is_empty()
            || out.deleted.iter().any(|path| path.ends_with(".lean"));
        if !out.events.is_empty() || close_open {
            lsp_pool
                .notify_if_warm(ws_id.as_str(), &out.events, close_open)
                .await;
        }
        let written: Vec<String> = out
            .created
            .iter()
            .chain(out.updated.iter())
            .cloned()
            .collect();
        Ok(json!({
            "ok": true,
            "applied": true,
            "workspace_id": ws_id.as_str(),
            "project": cur_proj.name.as_str(),
            "base_layer": cur_proj.name.as_str(),
            "toolchain": cur_proj.toolchain,
            "full": full,
            "overlay_files": overlay_files,
            "created": out.created,
            "updated": out.updated,
            "written": written,
            "unchanged": out.unchanged,
            "deleted": out.deleted,
            "restored": out.restored,
            "purged_artifacts": out.purged,
            "file_count": file_count,
            "manifest_sha256": out.manifest_sha256.as_str(),
        }))
    }

    // Note [Sub-10ms CoW rebase & artifact preservation]
    //
    // When another agent compiles and promotes a new base layer, rebasing a workspace
    // onto `target_project` avoids recreating or rebuilding the workspace from scratch:
    //   1. Classify each local overlay file as `converged` (now byte-identical to the
    //      new layer) or `diverged` (still locally modified).
    //   2. Compute the reverse import closure of modules that changed between the old
    //      and new layers to identify which locally built `.olean`s are invalidated.
    //   3. Keep still-valid local `.olean` artifacts in `writable_paths`, let
    //      `OverlayTrie::plan_rebase` repoint all unmodified subtrees in O(1), and
    //      only close/restart open LSP docs whose imports were actually invalidated.
    pub async fn rebase(
        &self,
        ws_id: &str,
        target_project: &ProjectSpec,
        target_pin: Option<LayerPin>,
        pm: &ProjectManager,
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
        let (old_layer, new_layer) = tokio::try_join!(
            pm.get_or_scan_manifest(&old_project),
            pm.get_or_scan_manifest(target_project),
        )?;
        let (overlay_keys, built_local, mut trie) = {
            let m = rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            (
                m.overlay_files.keys().cloned().collect::<BTreeSet<_>>(),
                m.built_local_modules.clone(),
                m.trie.clone(),
            )
        };
        let ws_path = rec.path.clone();
        let (old_p, target_p) = (old_project.clone(), target_project.clone());
        let base_ro = pm.base_project_roots();
        let promoted_root = pm.promoted_root().to_path_buf();
        let layer_paths = pm.layer_paths_map();
        let new_layer_bg = Arc::clone(&new_layer);

        enum RebaseErr {
            Clean(ApiError),
            Dirty(ApiError),
        }

        let res = tokio::task::spawn_blocking(move || -> Result<_, RebaseErr> {
            let before_plan = build_mount_plan_with_promoted_root(
                &old_p,
                &ws_path,
                DirRole::WritableWorkspace,
                &base_ro,
                Some(&promoted_root),
            )
            .map_err(RebaseErr::Clean)?;

            let mut changed_files = BTreeSet::new();
            for (rel, sha) in &new_layer_bg.files {
                if old_layer.files.get(rel) != Some(sha) {
                    changed_files.insert(rel.clone());
                }
            }
            for rel in old_layer.files.keys() {
                if !new_layer_bg.files.contains_key(rel) {
                    changed_files.insert(rel.clone());
                }
            }
            let mut changed_mods = BTreeSet::new();
            for f in &changed_files {
                if let Some(m) = relpath_to_module(f, &new_layer_bg.src_dirs)
                    .or_else(|| relpath_to_module(f, &old_layer.src_dirs))
                {
                    changed_mods.insert(m);
                }
            }

            let (mut diverged_ov, mut converged_mods) = (BTreeSet::new(), BTreeSet::new());
            for ov in &overlay_keys {
                let p = ws_path.join(ov);
                let converged = p.symlink_metadata().is_ok_and(|m| m.file_type().is_file())
                    && fs::read(&p).ok().map(|b| sha256_hex(&b)).as_ref()
                        == new_layer_bg.files.get(ov);
                if converged {
                    if ov.ends_with(".lean")
                        && let Some(m) = relpath_to_module(ov, &new_layer_bg.src_dirs)
                            .or_else(|| relpath_to_module(ov, &old_layer.src_dirs))
                    {
                        converged_mods.insert(m);
                    }
                } else {
                    diverged_ov.insert(ov.clone());
                }
            }
            let overlay_mods: BTreeSet<String> = diverged_ov
                .iter()
                .filter(|ov| ov.ends_with(".lean"))
                .filter_map(|ov| {
                    relpath_to_module(ov, &new_layer_bg.src_dirs)
                        .or_else(|| relpath_to_module(ov, &old_layer.src_dirs))
                })
                .collect();

            let invalidated_mods: Vec<String> =
                if overlay_mods.is_empty() || changed_mods.is_empty() {
                    Vec::new()
                } else {
                    let seed: Vec<String> = changed_mods.iter().cloned().collect();
                    let (mi, m2f, sd) = overlay_import_graph(&new_layer_bg, &ws_path, &diverged_ov);
                    compute_reverse_import_closure(&mi, &m2f, &seed, &sd)
                        .affected_modules
                        .into_iter()
                        .filter(|m| overlay_mods.contains(m))
                        .collect()
                };
            let inv_set: BTreeSet<String> = invalidated_mods.iter().cloned().collect();

            let mut writable_paths = diverged_ov.clone();
            let mut kept_built = BTreeSet::new();
            let target_has_olean = |m: &str| {
                let stem = module_to_rel_stem(m);
                target_p
                    .path
                    .join(format!(".lake/build/lib/lean/{stem}.olean"))
                    .is_file()
                    || target_p
                        .path
                        .join(format!(".lake/build/lib/{stem}.olean"))
                        .is_file()
            };
            for m in overlay_mods.iter().chain(built_local.iter()) {
                if converged_mods.contains(m) && target_has_olean(m) {
                    continue;
                }
                let (is_inv, base_chg, is_ov) = (
                    inv_set.contains(m),
                    changed_mods.contains(m),
                    overlay_mods.contains(m),
                );
                if is_inv || (is_ov && base_chg) {
                    if is_ov {
                        writable_paths.extend(artifact_relpaths_for_module(m));
                    }
                } else if !base_chg {
                    if built_local.contains(m) && (!target_has_olean(m) || is_ov) {
                        kept_built.insert(m.clone());
                    }
                    if is_ov || !target_has_olean(m) {
                        for art in artifact_relpaths_for_module(m) {
                            if ws_path
                                .join(&art)
                                .symlink_metadata()
                                .is_ok_and(|md| md.file_type().is_file())
                            {
                                writable_paths.insert(art);
                            }
                        }
                    }
                }
            }

            let disk_res: Result<(), ApiError> = (|| {
                let ops = trie.plan_rebase(target_p.name.as_str(), &writable_paths, |lid, d| {
                    list_layer_dir_from_map(&layer_paths, lid, d)
                });
                apply_fs_ops(&ws_path, &ops, &layer_paths).map_err(|e| {
                    ApiError::server_error(500, "rebase_io_error", false, format!("{e}"))
                })?;
                let mut post = Vec::new();
                for dir in [
                    ".lake",
                    ".lake/build",
                    ".lake/build/lib",
                    ".lake/build/lib/lean",
                    ".lake/build/ir",
                    ".lake/build/bin",
                ] {
                    post.extend(
                        trie.split_dir(dir, |lid, d| list_layer_dir_from_map(&layer_paths, lid, d)),
                    );
                }
                if !post.is_empty() {
                    apply_fs_ops(&ws_path, &post, &layer_paths).map_err(|e| {
                        ApiError::server_error(500, "rebase_io_error", false, format!("{e}"))
                    })?;
                }
                for m in &invalidated_mods {
                    for art in purge_module_artifacts(&ws_path, m, &new_layer_bg.src_dirs) {
                        trie.remove_writable_path(&art);
                    }
                }
                Ok(())
            })();
            disk_res.map_err(RebaseErr::Dirty)?;

            let mut events = Vec::new();
            for rel in &changed_files {
                if diverged_ov.contains(rel) || is_lake_config_file(rel) {
                    continue;
                }
                let Ok(rp) = RelPath::parse_writable(rel) else {
                    continue;
                };
                match (
                    old_layer.files.contains_key(rel),
                    new_layer_bg.files.contains_key(rel),
                ) {
                    (false, true) => events.push((rp, WATCHED_FILE_CREATED)),
                    (true, true) => events.push((rp, WATCHED_FILE_CHANGED)),
                    (true, false) => events.push((rp, WATCHED_FILE_DELETED)),
                    _ => {}
                }
            }
            let after_plan = build_mount_plan_with_promoted_root(
                &target_p,
                &ws_path,
                DirRole::WritableWorkspace,
                &base_ro,
                Some(&promoted_root),
            )
            .map_err(RebaseErr::Clean)?;

            let mut refreshed = new_layer_bg.files.clone();
            let mut kept_ov = BTreeMap::new();
            for ov in &diverged_ov {
                let p = ws_path.join(ov);
                if p.symlink_metadata().is_ok_and(|m| m.file_type().is_file())
                    && let Ok(b) = fs::read(&p)
                {
                    let sha = sha256_hex(&b);
                    if new_layer_bg.files.get(ov) != Some(&sha) {
                        kept_ov.insert(ov.clone(), sha.clone());
                    }
                    refreshed.insert(ov.clone(), sha);
                } else {
                    refreshed.remove(ov);
                }
            }
            for cfg in LAKE_CONFIG_FILES {
                if !refreshed.contains_key(*cfg)
                    && let Ok(b) = fs::read(ws_path.join(cfg))
                {
                    refreshed.insert((*cfg).to_owned(), sha256_hex(&b));
                }
            }
            let sha = compute_manifest_sha256(&refreshed);
            Ok((
                before_plan,
                after_plan,
                trie,
                changed_mods,
                invalidated_mods,
                events,
                refreshed,
                kept_ov,
                kept_built,
                sha,
            ))
        })
        .await
        .map_err(|e| ApiError::server_error(500, "rebase_join_failed", false, format!("{e}")))?;

        let (
            before_plan,
            after_plan,
            new_trie,
            changed_mods,
            invalidated_mods,
            events,
            refreshed,
            kept_ov,
            kept_built,
            sha,
        ) = match res {
            Ok(v) => v,
            Err(RebaseErr::Clean(e)) => return Err(e),
            Err(RebaseErr::Dirty(e)) => {
                rec.dirty.store(true, Ordering::Release);
                lsp_pool.evict(ws_id, false, true).await;
                return Err(e);
            }
        };

        let kept_ov_keys: BTreeSet<String> = kept_ov.keys().cloned().collect();
        let _old_pin = {
            let mut m = rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            m.project = target_project.clone();
            let prev = m.layer_pin.take();
            m.layer_pin = target_pin;
            m.trie = new_trie;
            m.overlay_files = kept_ov;
            m.built_local_modules = kept_built;
            m.deleted_local_modules.clear();
            m.manifest = refreshed;
            m.manifest_sha256 = Some(sha.clone());
            prev
        };
        rec.dirty.store(false, Ordering::Release);
        rec.touch();

        let requires_restart = sandbox.is_isolated()
            && before_plan.mount_fingerprint() != after_plan.mount_fingerprint();
        let mut closed_docs = Vec::new();
        let (lsp_restarted, lsp_notified) = if requires_restart {
            (lsp_pool.evict(ws_id, false, false).await, false)
        } else {
            if !changed_mods.is_empty() {
                let open_docs = lsp_pool.open_doc_relpaths(ws_id).await;
                if !open_docs.is_empty() {
                    let (wp, layer_c, cmods) = (
                        rec.path.clone(),
                        Arc::clone(&new_layer),
                        changed_mods.clone(),
                    );
                    let inv_docs = tokio::task::spawn_blocking(move || {
                        compute_invalidated_open_docs(
                            &layer_c,
                            &wp,
                            &kept_ov_keys,
                            &open_docs,
                            &cmods,
                        )
                    })
                    .await
                    .unwrap_or_default();
                    if !inv_docs.is_empty() {
                        lsp_pool.close_docs_in_session(ws_id, &inv_docs).await;
                        closed_docs = inv_docs.into_iter().collect();
                    }
                }
            }
            (false, lsp_pool.notify_if_warm(ws_id, &events, false).await)
        };

        Ok(json!({
            "ok": true,
            "workspace_id": ws_id,
            "previous_layer": old_project.name.as_str(),
            "layer": target_project.name.as_str(),
            "project": target_project.name.as_str(),
            "toolchain": target_project.toolchain,
            "changed_base_modules": changed_mods.into_iter().collect::<Vec<_>>(),
            "invalidated_modules": invalidated_mods,
            "closed_open_docs": closed_docs,
            "lsp_restarted": lsp_restarted,
            "lsp_notified": lsp_notified,
            "manifest_sha256": sha.as_str(),
        }))
    }

    // ── Read-only --stdin axioms inspection ─────────────────────────────────

    pub async fn inspect_axioms(
        &self,
        ws_id: &str,
        module_raw: &str,
        decls_raw: &[String],
        timeout: Duration,
        sandbox: &Sandbox,
        pm: &ProjectManager,
    ) -> Result<Value, ApiError> {
        let module = LeanModuleName::parse(module_raw)?;
        if decls_raw.is_empty() {
            return Err(ApiError::bad_request(
                "invalid_request",
                "declarations must be non-empty",
            ));
        }
        let decls: Vec<LeanDeclName> = decls_raw
            .iter()
            .map(|d| LeanDeclName::parse(d))
            .collect::<Result<_, _>>()?;
        let driver = render_axioms_driver(&module, &decls);
        let rec = self.get(ws_id)?;
        let t0 = Instant::now();
        let _fs = rec.fs_lock.lock().await;
        if rec.reclaimed.load(Ordering::Acquire) {
            return Err(ApiError::conflict(
                "workspace_reclaimed",
                format!("workspace was reclaimed: {ws_id}"),
            ));
        }
        let project = rec.project();
        let plan = build_mount_plan_with_promoted_root(
            &project,
            &rec.path,
            DirRole::ReadOnlyAxiomsProbe,
            &pm.base_project_roots(),
            Some(pm.promoted_root()),
        )?;
        let lake_cand = project.toolchain_dir.join("bin/lake");
        let lake_bin = if lake_cand.is_file() {
            lake_cand.to_string_lossy().into_owned()
        } else {
            "lake".to_owned()
        };
        let argv = vec![lake_bin, "env".into(), "lean".into(), "--stdin".into()];
        let env = BTreeMap::from([("LEAN_NUM_THREADS".to_owned(), "1".to_owned())]);
        let (rc, out_b, err_b) = sandbox
            .run_capture(
                &plan,
                &project.toolchain_dir,
                &argv,
                &env,
                Some(driver.as_bytes()),
                timeout,
            )
            .await
            .map_err(|e| {
                if e.code == "subprocess_timeout" {
                    ApiError::timeout(
                        "axioms_timeout",
                        format!(
                            "axioms inspection timed out after {:.1}s",
                            timeout.as_secs_f64()
                        ),
                    )
                } else {
                    e
                }
            })?;
        rec.touch();

        let stdout = String::from_utf8_lossy(&out_b);
        let stderr = String::from_utf8_lossy(&err_b);
        if rc != 0 {
            let tail = |s: &str| {
                let c: Vec<char> = s.chars().collect();
                c[c.len().saturating_sub(1000)..].iter().collect::<String>()
            };
            return Err(ApiError::lean_error(
                422,
                "axioms_failed",
                format!("axioms inspection failed with exit code {rc}"),
            )
            .with_details(
                json!({ "exit_code": rc, "stdout": tail(&stdout), "stderr": tail(&stderr) }),
            ));
        }
        let parsed = parse_axioms_output(&stdout, &decls, module.as_str())?;
        Ok(json!({
            "ok": parsed.values().all(|e| e.found),
            "workspace_id": ws_id,
            "project": project.name.as_str(),
            "module": module.as_str(),
            "elapsed_s": (t0.elapsed().as_secs_f64() * 10_000.0).round() / 10_000.0,
            "declarations": parsed,
        }))
    }
}

#[allow(clippy::too_many_arguments)]
fn restore_converged_module_artifacts(
    trie: &mut OverlayTrie,
    ws_path: &Path,
    proj_path: &Path,
    layer_paths: &BTreeMap<String, PathBuf>,
    rel: &str,
    src_dirs: &[String],
    allowed_ro: &[PathBuf],
    built_modules: &mut BTreeSet<String>,
) {
    if !rel.ends_with(".lean") || is_lake_config_file(rel) {
        return;
    }
    let Some(module) = relpath_to_module(rel, src_dirs) else {
        return;
    };
    let base_id = trie.base_layer_id().to_owned();
    let mut arts: BTreeSet<String> = artifact_relpaths_for_module(&module).into_iter().collect();
    let stem = module_to_rel_stem(&module);
    let (parent_sub, leaf) = stem
        .rsplit_once('/')
        .map_or((None, stem.as_str()), |(p, l)| (Some(p), l));
    let leaf_dot = format!("{leaf}.");
    for root_sub in [".lake/build/lib/lean", ".lake/build/lib", ".lake/build/ir"] {
        let dir_rel = parent_sub.map_or_else(|| root_sub.to_owned(), |p| format!("{root_sub}/{p}"));
        for entry in list_layer_dir_from_map(layer_paths, &base_id, &dir_rel) {
            if entry == leaf || entry.starts_with(&leaf_dot) {
                arts.insert(format!("{dir_rel}/{entry}"));
            }
        }
    }
    let mut ops = Vec::new();
    for art in &arts {
        let Ok(rp) = RelPath::parse(art) else {
            continue;
        };
        let exists = resolve_readable_within_roots(proj_path, &rp, allowed_ro)
            .ok()
            .is_some_and(|p| p.is_file());
        if !trie.is_beneath_symlink(art) {
            ops.extend(trie.restore_path_to_layer(art, &base_id, exists));
            let dst = ws_path.join(art);
            if !exists
                && dst
                    .symlink_metadata()
                    .is_ok_and(|m| m.file_type().is_file())
            {
                let _ = fs::remove_file(&dst);
            }
        }
    }
    if !ops.is_empty() {
        let _ = apply_fs_ops(ws_path, &ops, layer_paths);
    }
    let base_olean = proj_path.join(format!(".lake/build/lib/lean/{stem}.olean"));
    let ws_olean = ws_path.join(format!(".lake/build/lib/lean/{stem}.olean"));
    if base_olean.is_file() && ws_olean.symlink_metadata().is_err() {
        restore_base_module_artifacts(proj_path, ws_path, rel, src_dirs, allowed_ro);
    }
    built_modules.remove(&module);
}

fn compute_invalidated_open_docs(
    new_layer: &LayerManifest,
    ws_path: &Path,
    overlay_keys: &BTreeSet<String>,
    open_docs: &[String],
    changed_mods: &BTreeSet<String>,
) -> BTreeSet<String> {
    if changed_mods.is_empty() || open_docs.is_empty() {
        return BTreeSet::new();
    }
    let (mod_imports, _, src_dirs) = overlay_import_graph(new_layer, ws_path, overlay_keys);
    let mut doc_map = BTreeMap::new();
    for rel in open_docs {
        let own = relpath_to_module(rel, &src_dirs);
        let direct = own
            .as_deref()
            .and_then(|m| mod_imports.get(m).cloned())
            .unwrap_or_else(|| {
                fs::read_to_string(ws_path.join(rel))
                    .map(|s| extract_lean_imports(&s))
                    .unwrap_or_default()
            });
        let (mut trans, mut q) = (BTreeSet::new(), VecDeque::new());
        for imp in direct {
            if trans.insert(imp.clone()) {
                q.push_back(imp);
            }
        }
        while let Some(cur) = q.pop_front() {
            if let Some(deps) = mod_imports.get(&cur) {
                for dep in deps {
                    if trans.insert(dep.clone()) {
                        q.push_back(dep.clone());
                    }
                }
            }
        }
        doc_map.insert(rel.clone(), (own, trans));
    }
    select_invalidated_open_docs_with_own_module(&doc_map, changed_mods)
}
