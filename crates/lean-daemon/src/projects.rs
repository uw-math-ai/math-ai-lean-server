//! Immutable `ProjectManager`, `MountPlan`-driven directory materialization (zero hardlinks!),
//! `srcDir`-aware base `.olean` detection, promoted workspace snapshot layers, and `project init`.

use crate::config::{ProjectSpec, read_toolchain_tag};
use crate::sandbox::{
    apply_fs_ops, copy_dir_cow, copy_tree_no_hardlink, list_dir_entries, list_layer_dir_from_map,
    which_bin, write_file_atomic,
};
use crate::workspaces::{read_src_dirs, scan_workspace_manifest_and_imports};
use lean_kernel::imports::{
    LakeLibSpec, extract_lean_imports, module_to_rel_stem, parse_lakefile_libs,
    parse_lakefile_src_dirs, relpath_to_module,
};
use lean_kernel::mount::{
    CopyMode, DirRole, LakeSubdirStrategy, LinkMode, MountPlan, MountPlanSpec,
};
use lean_kernel::overlay_trie::OverlayTrie;
use lean_kernel::types::{ApiError, LayerName, RelPath, Sha256Hex, sha256_hex};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, Weak};
use tokio::sync::OnceCell;

const LAKE_CONFIG_FILES: &[&str] = &[
    "lean-toolchain",
    "lakefile.toml",
    "lakefile.lean",
    "lake-manifest.json",
];

const SEED_SKIP_ROOT: &[&str] = &[
    ".lake",
    ".git",
    "Scratch.lean",
    "lean-toolchain",
    "lakefile.toml",
    "lakefile.lean",
    "lake-manifest.json",
];

const DEFAULT_TOOLCHAIN: &str = "leanprover/lean4:v4.16.0";

fn replace_symlink(target: &Path, link_path: &Path) -> std::io::Result<()> {
    if let Some(parent) = link_path.parent() {
        fs::create_dir_all(parent)?;
    }
    if let Ok(meta) = link_path.symlink_metadata() {
        if meta.file_type().is_dir() {
            fs::remove_dir_all(link_path)?;
        } else {
            fs::remove_file(link_path)?;
        }
    }
    symlink(target, link_path)
}

/// Strictly materialize a directory (`ReadOnlyEphemeralSlot` or `WritableWorkspace`) following
/// `lean_kernel::mount::DirRole::materialization_policy()`.
///
/// Enforces `P0-1`: NEVER creates hardlinks from immutable base/promoted layers into writable trees!
pub fn materialize_dir_from_project(
    project: &ProjectSpec,
    dst: &Path,
    role: DirRole,
    seed_sources: bool,
) -> Result<(), ApiError> {
    let policy = role.materialization_policy();
    fs::create_dir_all(dst).map_err(|e| {
        ApiError::server_error(
            500,
            "materialize_failed",
            false,
            format!("failed creating {}: {e}", dst.display()),
        )
    })?;

    for cfg_name in LAKE_CONFIG_FILES {
        let src_cfg = project.path.join(cfg_name);
        if src_cfg.is_file() {
            fs::copy(&src_cfg, dst.join(cfg_name)).map_err(|e| {
                ApiError::server_error(
                    500,
                    "materialize_failed",
                    false,
                    format!("failed copying {cfg_name}: {e}"),
                )
            })?;
        }
    }

    let src_lake = project.path.join(".lake");
    if src_lake.exists() {
        let dst_lake = dst.join(".lake");
        fs::create_dir_all(&dst_lake).map_err(|e| {
            ApiError::server_error(
                500,
                "materialize_failed",
                false,
                format!("failed creating .lake: {e}"),
            )
        })?;

        let src_pkgs = src_lake.join("packages");
        if src_pkgs.exists() {
            match policy.lake_packages {
                LinkMode::ReadOnlySymlink => {
                    let resolved = fs::canonicalize(&src_pkgs).unwrap_or(src_pkgs);
                    replace_symlink(&resolved, &dst_lake.join("packages")).map_err(|e| {
                        ApiError::server_error(
                            500,
                            "materialize_failed",
                            false,
                            format!("failed symlinking .lake/packages: {e}"),
                        )
                    })?;
                }
            }
        }

        for (subdir, strat) in [("build", policy.lake_build), ("config", policy.lake_config)] {
            let src_sub = src_lake.join(subdir);
            if !src_sub.exists() {
                continue;
            }
            let dst_sub = dst_lake.join(subdir);
            match strat {
                LakeSubdirStrategy::ReadOnlySymlink => {
                    let resolved = fs::canonicalize(&src_sub).unwrap_or(src_sub);
                    replace_symlink(&resolved, &dst_sub).map_err(|e| {
                        ApiError::server_error(
                            500,
                            "materialize_failed",
                            false,
                            format!("failed symlinking .lake/{subdir}: {e}"),
                        )
                    })?;
                }
                LakeSubdirStrategy::CowCopy => {
                    copy_dir_cow(&src_sub, &dst_sub).map_err(|e| {
                        ApiError::server_error(
                            500,
                            "materialize_failed",
                            false,
                            format!("failed CoW copying .lake/{subdir}: {e}"),
                        )
                    })?;
                }
                LakeSubdirStrategy::ReadOnlyMount => {}
            }
        }
    }

    if seed_sources {
        match policy.seeded_sources {
            CopyMode::CopyNoHardlink | CopyMode::CowCopy => {
                copy_tree_no_hardlink(&project.path, dst, SEED_SKIP_ROOT).map_err(|e| {
                    ApiError::server_error(
                        500,
                        "materialize_failed",
                        false,
                        format!("failed copying seeded sources: {e}"),
                    )
                })?;
            }
        }
    }

    Ok(())
}

/// Fast `< 5ms` Copy-on-Write symlink materialization backed by [`OverlayTrie`].
///
/// Lists ONLY top-level entries of `project.path` (skipping `.git` and `Scratch.lean`),
/// symlinks untouched source subtrees and `.lake/build` directly to immutable layer inodes
/// (100% Linux `Shared_Clean` `.olean` page sharing on `ext4`), and optionally splits `.lake`
/// once so `.lake/packages` stays a canonical symlink while `.lake/config` is copied cleanly.
pub fn materialize_cow_dir_with_trie(
    project: &ProjectSpec,
    dst: &Path,
    split_lake_config: bool,
) -> Result<OverlayTrie, ApiError> {
    fs::create_dir_all(dst).map_err(|e| {
        ApiError::server_error(
            500,
            "materialize_failed",
            false,
            format!("failed creating {}: {e}", dst.display()),
        )
    })?;

    let mut top_entries = list_dir_entries(&project.path);
    top_entries.remove(".git");
    top_entries.remove("Scratch.lean");

    let mut layer_paths = BTreeMap::new();
    layer_paths.insert(project.name.as_str().to_owned(), project.path.clone());

    let (mut trie, init_ops) =
        OverlayTrie::from_layer_top_entries(project.name.as_str(), &top_entries);
    apply_fs_ops(dst, &init_ops, &layer_paths).map_err(|e| {
        ApiError::server_error(
            500,
            "materialize_failed",
            false,
            format!("failed applying OverlayTrie init ops: {e}"),
        )
    })?;

    if split_lake_config {
        // P0-2: ALWAYS split `.lake`, `.lake/build`, and `.lake/build/{lib,lib/lean,ir,bin}` into
        // real `SplitDir`s for WritableWorkspace (even when `.lake/config` does not exist, as in
        // Lake 5 `lakefile.toml` projects!), keeping `.lake/packages` as a canonical symlink and
        // child module subdirs under `lib/lean` and `ir` as `ImmutableSymlink`s.
        let mut build_split_ops = Vec::new();
        for dir_rel in [
            ".lake",
            ".lake/build",
            ".lake/build/lib",
            ".lake/build/lib/lean",
            ".lake/build/ir",
            ".lake/build/bin",
        ] {
            build_split_ops.extend(trie.split_dir(dir_rel, |lid, dir| {
                list_layer_dir_from_map(&layer_paths, lid, dir)
            }));
        }
        apply_fs_ops(dst, &build_split_ops, &layer_paths).map_err(|e| {
            ApiError::server_error(
                500,
                "materialize_failed",
                false,
                format!("failed splitting .lake/build dirs: {e}"),
            )
        })?;

        let src_cfg = project.path.join(".lake/config");
        if src_cfg.exists() {
            let mut split_set = BTreeSet::new();
            split_set.insert(".lake/config".to_owned());
            let split_ops = trie.split_for_writable_paths(&split_set, |lid, dir| {
                list_layer_dir_from_map(&layer_paths, lid, dir)
            });
            apply_fs_ops(dst, &split_ops, &layer_paths).map_err(|e| {
                ApiError::server_error(
                    500,
                    "materialize_failed",
                    false,
                    format!("failed splitting .lake/config: {e}"),
                )
            })?;
            let dst_cfg = dst.join(".lake/config");
            let copy_res = if src_cfg.is_dir() {
                copy_dir_cow(&src_cfg, &dst_cfg)
            } else {
                fs::read(&src_cfg).and_then(|b| write_file_atomic(&dst_cfg, &b))
            };
            copy_res.map_err(|e| {
                ApiError::server_error(
                    500,
                    "materialize_failed",
                    false,
                    format!("failed copying .lake/config: {e}"),
                )
            })?;
        }
    }

    Ok(trie)
}

/// Build a validated `lean_kernel::mount::MountPlan` for executing Lean/Lake in `cwd`.
pub fn build_mount_plan(
    project: &ProjectSpec,
    cwd: &Path,
    role: DirRole,
    scratch_dir: Option<&Path>,
    extra_ro_binds: &[PathBuf],
) -> Result<MountPlan, ApiError> {
    build_mount_plan_with_promoted_root(project, cwd, role, scratch_dir, extra_ro_binds, None)
}

/// Build a validated `lean_kernel::mount::MountPlan`, optionally mounting `promoted_layers_root`
/// read-only once so `mount_fingerprint()` stays invariant when rebasing between promoted layers.
pub fn build_mount_plan_with_promoted_root(
    project: &ProjectSpec,
    cwd: &Path,
    role: DirRole,
    scratch_dir: Option<&Path>,
    extra_ro_binds: &[PathBuf],
    promoted_layers_root: Option<&Path>,
) -> Result<MountPlan, ApiError> {
    let cwd_abs = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    let tc_abs =
        fs::canonicalize(&project.toolchain_dir).unwrap_or_else(|_| project.toolchain_dir.clone());
    let proj_abs = fs::canonicalize(&project.path).unwrap_or_else(|_| project.path.clone());
    let promoted_root_abs = promoted_layers_root
        .map(|p| fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf()))
        .map(|p| p.to_string_lossy().into_owned());

    // P1-2: Resolve `.lake/packages` from immutable `proj_abs` rather than mutable `cwd_abs`
    // so `mount_fingerprint()` never drifts as workspace symlinks split or rebase.
    let pkgs_resolved = fs::canonicalize(proj_abs.join(".lake/packages")).ok();

    let scratch_abs = scratch_dir.map(|s| fs::canonicalize(s).unwrap_or_else(|_| s.to_path_buf()));
    let mut extra_ro: Vec<String> = extra_ro_binds
        .iter()
        .map(|p| {
            fs::canonicalize(p)
                .unwrap_or_else(|_| p.clone())
                .to_string_lossy()
                .into_owned()
        })
        .collect();

    // P1-2: Include canonicalized `.lake/build` and `.lake/config` targets ONLY from immutable
    // `proj_abs` (never probing mutable `cwd_abs`), so external `.lake/build` symlinks are bound
    // read-only while `MountPlan::build` collapses any path nested under `project_root` or
    // `promoted_layers_root` to keep `mount_fingerprint()` 100% invariant across rebases!
    for sub in [".lake/build", ".lake/config"] {
        let cand = proj_abs.join(sub);
        if cand
            .symlink_metadata()
            .is_ok_and(|m| m.file_type().is_symlink())
            && let Ok(target) = fs::canonicalize(&cand)
        {
            let conflicts_rw_cwd =
                role == DirRole::WritableWorkspace && target.starts_with(&cwd_abs);
            if !conflicts_rw_cwd {
                let s = target.to_string_lossy().into_owned();
                if !extra_ro.contains(&s) {
                    extra_ro.push(s);
                }
            }
        }
    }

    // Avoid marking project_root == cwd as protected RO when role is WritableWorkspace.
    let project_root = if role == DirRole::WritableWorkspace && proj_abs == cwd_abs {
        None
    } else {
        Some(proj_abs.to_string_lossy().into_owned())
    };

    MountPlan::build(MountPlanSpec {
        role,
        cwd: cwd_abs.to_string_lossy().into_owned(),
        toolchain_dir: tc_abs.to_string_lossy().into_owned(),
        project_root,
        promoted_layers_root: promoted_root_abs,
        lake_packages_resolved: pkgs_resolved.map(|p| p.to_string_lossy().into_owned()),
        scratch_dir: scratch_abs.map(|p| p.to_string_lossy().into_owned()),
        extra_ro_binds: extra_ro,
        extra_rw_binds: Vec::new(),
    })
}

/// `srcDir`-aware check whether `project` already ships a compiled `.olean` for `rel_path`.
pub fn has_base_module_olean(project: &ProjectSpec, rel_path: &RelPath) -> bool {
    let toml = fs::read_to_string(project.path.join("lakefile.toml")).ok();
    let lean = fs::read_to_string(project.path.join("lakefile.lean")).ok();
    let src_dirs = parse_lakefile_src_dirs(toml.as_deref(), lean.as_deref());
    let Some(module) = relpath_to_module(rel_path.as_str(), &src_dirs) else {
        return false;
    };
    let stem = module_to_rel_stem(&module);
    let build_dir = project.path.join(".lake/build");
    build_dir
        .join("lib/lean")
        .join(format!("{stem}.olean"))
        .is_file()
        || build_dir
            .join("lib")
            .join(format!("{stem}.olean"))
            .is_file()
}

/// Parse `[[lean_lib]]` / `lean_lib` library specifications from `root/lakefile.toml` or
/// `root/lakefile.lean`.
pub fn read_lakefile_libs(root: &Path) -> Vec<LakeLibSpec> {
    if let Ok(toml) = fs::read_to_string(root.join("lakefile.toml")) {
        let libs = parse_lakefile_libs(&toml);
        if !libs.is_empty() {
            return libs;
        }
    }
    if let Ok(lean) = fs::read_to_string(root.join("lakefile.lean")) {
        return parse_lakefile_libs(&lean);
    }
    Vec::new()
}

/// Cached immutable file manifest, `srcDir` roots, `lakefile` library specs, and Lean import graph
/// for a base project or promoted layer.
#[derive(Debug, Clone)]
pub struct LayerManifest {
    pub files: BTreeMap<String, Sha256Hex>,
    pub src_dirs: Vec<String>,
    pub libs: Vec<LakeLibSpec>,
    pub mod_imports: BTreeMap<String, Vec<String>>,
    pub mod_to_file: BTreeMap<String, String>,
}

pub type OverlayImportGraph = (
    BTreeMap<String, Vec<String>>,
    BTreeMap<String, String>,
    Vec<String>,
);

/// Build an up-to-date workspace import graph by cloning `base.mod_imports`/`base.mod_to_file`
/// and re-parsing ONLY the small `overlay_keys` `.lean` files from `ws_path` (0 full-repo scans).
pub fn overlay_import_graph(
    base: &LayerManifest,
    ws_path: &Path,
    overlay_keys: &BTreeSet<String>,
) -> OverlayImportGraph {
    let mut mod_imports = base.mod_imports.clone();
    let mut mod_to_file = base.mod_to_file.clone();
    let src_dirs = base.src_dirs.clone();

    for rel in overlay_keys {
        if !rel.ends_with(".lean") || rel == "lakefile.lean" {
            continue;
        }
        let Some(module) = relpath_to_module(rel, &src_dirs) else {
            continue;
        };
        let p = ws_path.join(rel);
        if p.symlink_metadata()
            .is_ok_and(|md| md.file_type().is_file())
            && let Ok(text) = fs::read_to_string(&p)
        {
            mod_to_file.insert(module.clone(), rel.clone());
            mod_imports.insert(module, extract_lean_imports(&text));
        } else {
            mod_to_file.remove(&module);
            mod_imports.remove(&module);
        }
    }

    (mod_imports, mod_to_file, src_dirs)
}

struct ProjectState {
    base: BTreeMap<String, ProjectSpec>,
    promoted: BTreeMap<String, ProjectSpec>,
    promoted_lru: VecDeque<String>,
    /// Promoted layer name -> set of OTHER promoted layer names referenced by its symlinks.
    promoted_deps: HashMap<String, BTreeSet<String>>,
    /// Active RAII pin reference counts preventing deletion or LRU eviction while in use (`P0-5`).
    pins: HashMap<String, usize>,
    manifest_cache: HashMap<PathBuf, Arc<OnceCell<Arc<LayerManifest>>>>,
}

/// RAII pin holding a reference count on a registered base/promoted layer inside
/// [`ProjectManager`], preventing `delete_layer` and LRU eviction while an operation or
/// workspace references that layer (`P0-5`).
pub struct LayerPin {
    state: Weak<Mutex<ProjectState>>,
    layer_name: String,
}

impl std::fmt::Debug for LayerPin {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LayerPin")
            .field("layer_name", &self.layer_name)
            .finish()
    }
}

impl LayerPin {
    pub fn layer_name(&self) -> &str {
        &self.layer_name
    }
}

impl Drop for LayerPin {
    fn drop(&mut self) {
        if let Some(st) = self.state.upgrade()
            && let Ok(mut guard) = st.lock()
            && let Some(cnt) = guard.pins.get_mut(&self.layer_name)
        {
            if *cnt <= 1 {
                guard.pins.remove(&self.layer_name);
            } else {
                *cnt -= 1;
            }
        }
    }
}

/// Thread-safe registry of immutable base projects and promoted workspace snapshot layers.
pub struct ProjectManager {
    state: Arc<Mutex<ProjectState>>,
    promoted_root: PathBuf,
    base_ro_roots: Vec<PathBuf>,
    max_promoted_layers: usize,
    manifest_scans: Arc<AtomicU64>,
}

impl ProjectManager {
    pub fn new(
        base_projects: Vec<ProjectSpec>,
        work_root: &Path,
        max_promoted_layers: usize,
    ) -> Result<Self, ApiError> {
        let promoted_root = work_root.join("promoted-layers");
        fs::create_dir_all(&promoted_root).map_err(|e| {
            ApiError::server_error(
                500,
                "project_manager_init_failed",
                false,
                format!("failed creating {}: {e}", promoted_root.display()),
            )
        })?;
        let mut base = BTreeMap::new();
        let mut base_ro_roots: Vec<PathBuf> = Vec::new();
        let mut push_unique = |p: PathBuf| {
            if !base_ro_roots.contains(&p) {
                base_ro_roots.push(p);
            }
        };
        for p in base_projects {
            let proj_canon = fs::canonicalize(&p.path).unwrap_or_else(|_| p.path.clone());
            push_unique(proj_canon.clone());
            // P1-2: Canonicalize `.lake/{packages,build,config}` ONCE at registration so external
            // targets stay read-only bound and `base_project_roots()` is invariant across rebases.
            for sub in [".lake/packages", ".lake/build", ".lake/config"] {
                let cand = proj_canon.join(sub);
                if (cand.exists() || cand.symlink_metadata().is_ok())
                    && let Ok(resolved) = fs::canonicalize(&cand)
                {
                    push_unique(resolved);
                }
            }
            base.insert(p.name.as_str().to_owned(), p);
        }
        Ok(Self {
            state: Arc::new(Mutex::new(ProjectState {
                base,
                promoted: BTreeMap::new(),
                promoted_lru: VecDeque::new(),
                promoted_deps: HashMap::new(),
                pins: HashMap::new(),
                manifest_cache: HashMap::new(),
            })),
            promoted_root,
            base_ro_roots,
            max_promoted_layers,
            manifest_scans: Arc::new(AtomicU64::new(0)),
        })
    }

    /// Directory holding immutable promoted snapshot layers.
    pub fn promoted_root(&self) -> &Path {
        &self.promoted_root
    }

    /// Canonical paths of all immutable base projects and their `.lake/{packages,build,config}`
    /// targets registered at startup (invariant across rebases).
    pub fn base_project_roots(&self) -> Vec<PathBuf> {
        self.base_ro_roots.clone()
    }

    /// Canonical paths of all allowed read-only immutable roots (base projects + promoted layers root).
    pub fn allowed_ro_roots(&self) -> Vec<PathBuf> {
        let mut roots = self.base_project_roots();
        roots.push(
            fs::canonicalize(&self.promoted_root).unwrap_or_else(|_| self.promoted_root.clone()),
        );
        roots
    }

    /// Snapshot map of `layer_id -> layer_path` for all base and promoted layers.
    pub fn layer_paths_map(&self) -> BTreeMap<String, PathBuf> {
        let guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let mut map = BTreeMap::new();
        for (k, v) in &guard.base {
            map.insert(k.clone(), v.path.clone());
        }
        for (k, v) in &guard.promoted {
            map.insert(k.clone(), v.path.clone());
        }
        map
    }

    /// Number of full-directory manifest scans performed on cache misses (for diagnostics/tests).
    pub fn manifest_scan_count(&self) -> u64 {
        self.manifest_scans.load(Ordering::Relaxed)
    }

    /// Return the cached [`LayerManifest`] if already populated without triggering a disk scan.
    pub fn get_cached_manifest(&self, project: &ProjectSpec) -> Option<Arc<LayerManifest>> {
        let guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
        guard
            .manifest_cache
            .get(&project.path)
            .and_then(|cell| cell.get().cloned())
    }

    /// Lazily compute (once per immutable layer, inside `spawn_blocking` with single-flight
    /// deduplication) and cache the [`LayerManifest`] for `project`.
    pub async fn get_or_scan_manifest(
        &self,
        project: &ProjectSpec,
    ) -> Result<Arc<LayerManifest>, ApiError> {
        let cell = {
            let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
            Arc::clone(
                guard
                    .manifest_cache
                    .entry(project.path.clone())
                    .or_insert_with(|| Arc::new(OnceCell::new())),
            )
        };
        let path = project.path.clone();
        let scans = Arc::clone(&self.manifest_scans);
        let manifest = cell
            .get_or_try_init(|| async move {
                tokio::task::spawn_blocking(move || {
                    scans.fetch_add(1, Ordering::Relaxed);
                    let (files, src_dirs, mod_imports, mod_to_file) =
                        scan_workspace_manifest_and_imports(&path);
                    let libs = read_lakefile_libs(&path);
                    Arc::new(LayerManifest {
                        files,
                        src_dirs,
                        libs,
                        mod_imports,
                        mod_to_file,
                    })
                })
                .await
                .map_err(|e| {
                    ApiError::server_error(
                        500,
                        "manifest_scan_failed",
                        false,
                        format!("layer manifest scan task failed: {e}"),
                    )
                })
            })
            .await?;
        Ok(Arc::clone(manifest))
    }

    fn available_names(st: &ProjectState) -> Vec<String> {
        st.base.keys().chain(st.promoted.keys()).cloned().collect()
    }

    pub fn list_projects(&self) -> Vec<Value> {
        let guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
        guard
            .base
            .values()
            .chain(guard.promoted.values())
            .map(ProjectSpec::to_wire_json)
            .collect()
    }

    pub fn get_project(&self, name: &str) -> Result<ProjectSpec, ApiError> {
        let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(p) = guard.base.get(name) {
            return Ok(p.clone());
        }
        if let Some(p) = guard.promoted.get(name).cloned() {
            guard.promoted_lru.retain(|k| k != name);
            guard.promoted_lru.push_back(name.to_owned());
            return Ok(p);
        }
        Err(
            ApiError::not_found("unknown_project", format!("unknown project: {name}"))
                .with_details(json!({ "available_projects": Self::available_names(&guard) })),
        )
    }

    /// Look up `name` and atomically acquire an RAII [`LayerPin`] preventing `delete_layer`
    /// or LRU eviction while the caller holds the returned pin (`P0-5`).
    pub fn get_project_pinned(&self, name: &str) -> Result<(ProjectSpec, LayerPin), ApiError> {
        let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let spec = if let Some(p) = guard.base.get(name) {
            p.clone()
        } else if let Some(p) = guard.promoted.get(name).cloned() {
            guard.promoted_lru.retain(|k| k != name);
            guard.promoted_lru.push_back(name.to_owned());
            p
        } else {
            return Err(
                ApiError::not_found("unknown_project", format!("unknown project: {name}"))
                    .with_details(json!({ "available_projects": Self::available_names(&guard) })),
            );
        };
        *guard.pins.entry(name.to_owned()).or_insert(0) += 1;
        Ok((
            spec,
            LayerPin {
                state: Arc::downgrade(&self.state),
                layer_name: name.to_owned(),
            },
        ))
    }

    /// Current active pin count for `name` (diagnostics/tests).
    pub fn pin_count(&self, name: &str) -> usize {
        self.state
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .pins
            .get(name)
            .copied()
            .unwrap_or(0)
    }

    /// Promote a workspace directory into a strictly immutable, reusable snapshot layer.
    /// Auto-generates a layer name when `name_opt` is `None`.
    ///
    /// Materializes `promoted_layers/<name>` in O(|real_files|) by copying ONLY real
    /// (non-symlink) workspace files while preserving read-only symlinks resolved to canonical
    /// immutable layer paths (never symlinking into the mutable workspace directory!).
    /// Returns `(new_spec, evicted_layer_specs)`.
    pub fn promote_workspace_dir(
        &self,
        ws_id: &str,
        ws_path: &Path,
        parent: &ProjectSpec,
        name_opt: Option<&str>,
        active_project_names: &HashSet<String>,
        ws_manifest: Option<&BTreeMap<String, Sha256Hex>>,
    ) -> Result<(ProjectSpec, Vec<ProjectSpec>), ApiError> {
        let layer_name = match name_opt {
            Some(raw) => LayerName::parse(raw)?,
            None => {
                let short = &uuid::Uuid::new_v4().simple().to_string()[..8];
                LayerName::parse(&format!("layer-{ws_id}-{short}"))?
            }
        };
        let key = layer_name.as_str().to_owned();

        let parent_manifest = {
            let guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
            if guard.base.contains_key(&key) || guard.promoted.contains_key(&key) {
                return Err(ApiError::conflict(
                    "layer_already_exists",
                    format!("layer already exists: {key}"),
                ));
            }
            guard
                .manifest_cache
                .get(&parent.path)
                .and_then(|cell| cell.get().cloned())
        };

        fs::create_dir_all(&self.promoted_root)
            .map_err(|e| ApiError::server_error(500, "promote_failed", false, format!("{e}")))?;
        let promoted_root_canon =
            fs::canonicalize(&self.promoted_root).unwrap_or_else(|_| self.promoted_root.clone());
        let ws_canon = fs::canonicalize(ws_path).unwrap_or_else(|_| ws_path.to_path_buf());
        let staging = self.promoted_root.join(format!(
            ".staging-{key}-{}",
            &uuid::Uuid::new_v4().simple().to_string()[..10]
        ));

        let stage_res = (|| -> std::io::Result<(LayerManifest, BTreeSet<String>)> {
            fs::create_dir_all(&staging)?;
            let src_dirs = read_src_dirs(ws_path);
            let mut copied_files = BTreeMap::new();
            let mut copied_imports = BTreeMap::new();
            let mut copied_mod_to_file = BTreeMap::new();
            let mut referenced_promoted = BTreeSet::new();

            stage_promoted_tree_cow(
                ws_path,
                &staging,
                "",
                &ws_canon,
                &promoted_root_canon,
                &src_dirs,
                &mut copied_files,
                &mut copied_imports,
                &mut copied_mod_to_file,
                &mut referenced_promoted,
            )?;

            // Ensure `.lake/packages` points cleanly to canonical packages if `.lake` was split.
            let staging_lake = staging.join(".lake");
            if staging_lake
                .symlink_metadata()
                .is_ok_and(|m| m.file_type().is_dir())
            {
                let parent_pkgs = parent.path.join(".lake/packages");
                let staging_pkgs = staging_lake.join("packages");
                if parent_pkgs.exists() && staging_pkgs.symlink_metadata().is_err() {
                    let resolved = fs::canonicalize(&parent_pkgs).unwrap_or(parent_pkgs);
                    replace_symlink(&resolved, &staging_pkgs)?;
                }
            }

            let manifest = if let Some(ref pm) = parent_manifest {
                // O(|real_files|) manifest derivation from cached immutable parent manifest!
                let mut files = pm.files.clone();
                let mut mod_imports = pm.mod_imports.clone();
                let mut mod_to_file = pm.mod_to_file.clone();

                if let Some(wsm) = ws_manifest {
                    let deleted_keys: Vec<String> = files
                        .keys()
                        .filter(|k| !wsm.contains_key(*k))
                        .cloned()
                        .collect();
                    for del in deleted_keys {
                        files.remove(&del);
                        if del.ends_with(".lean")
                            && del != "lakefile.lean"
                            && let Some(m) = relpath_to_module(&del, &pm.src_dirs)
                                .or_else(|| relpath_to_module(&del, &src_dirs))
                        {
                            mod_imports.remove(&m);
                            mod_to_file.remove(&m);
                        }
                    }
                }

                for (rel, sha) in copied_files {
                    files.insert(rel, sha);
                }
                for (m, rel) in copied_mod_to_file {
                    mod_to_file.insert(m, rel);
                }
                for (m, imps) in copied_imports {
                    mod_imports.insert(m, imps);
                }
                LayerManifest {
                    files,
                    src_dirs,
                    libs: read_lakefile_libs(&staging),
                    mod_imports,
                    mod_to_file,
                }
            } else {
                let (files, scanned_src_dirs, mod_imports, mod_to_file) =
                    scan_workspace_manifest_and_imports(&staging);
                LayerManifest {
                    files,
                    src_dirs: scanned_src_dirs,
                    libs: read_lakefile_libs(&staging),
                    mod_imports,
                    mod_to_file,
                }
            };

            Ok((manifest, referenced_promoted))
        })();

        let (layer_manifest, referenced_promoted) = match stage_res {
            Ok((lm, deps)) => (Arc::new(lm), deps),
            Err(e) => {
                let _ = fs::remove_dir_all(&staging);
                return Err(ApiError::server_error(
                    500,
                    "promote_failed",
                    false,
                    format!("failed staging promoted layer {key}: {e}"),
                ));
            }
        };

        let dst = self.promoted_root.join(&key);
        let mut evicted = Vec::new();
        let spec = {
            let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
            if guard.base.contains_key(&key) || guard.promoted.contains_key(&key) || dst.exists() {
                drop(guard);
                let _ = fs::remove_dir_all(&staging);
                return Err(ApiError::conflict(
                    "layer_already_exists",
                    format!("layer already exists: {key}"),
                ));
            }
            if let Err(e) = fs::rename(&staging, &dst) {
                drop(guard);
                let _ = fs::remove_dir_all(&staging);
                return Err(ApiError::server_error(
                    500,
                    "promote_failed",
                    false,
                    format!("failed committing promoted layer {key}: {e}"),
                ));
            }

            let spec = ProjectSpec {
                name: layer_name,
                path: dst,
                toolchain: parent.toolchain.clone(),
                toolchain_dir: parent.toolchain_dir.clone(),
                promoted: true,
                parent_project: Some(parent.name.as_str().to_owned()),
            };
            guard.manifest_cache.insert(
                spec.path.clone(),
                Arc::new(OnceCell::new_with(Some(layer_manifest))),
            );
            guard.promoted.insert(key.clone(), spec.clone());
            guard.promoted_deps.insert(key.clone(), referenced_promoted);
            guard.promoted_lru.push_back(key.clone());

            if self.max_promoted_layers > 0 && guard.promoted.len() > self.max_promoted_layers {
                let candidates: Vec<String> = guard.promoted_lru.iter().cloned().collect();
                for cand in candidates {
                    if guard.promoted.len() <= self.max_promoted_layers {
                        break;
                    }
                    let depended_on = guard
                        .promoted_deps
                        .iter()
                        .any(|(owner, deps)| owner != &cand && deps.contains(&cand));
                    let is_pinned = guard.pins.get(&cand).copied().unwrap_or(0) > 0;
                    if cand == key
                        || active_project_names.contains(&cand)
                        || depended_on
                        || is_pinned
                    {
                        continue;
                    }
                    guard.promoted_lru.retain(|k| k != &cand);
                    guard.promoted_deps.remove(&cand);
                    if let Some(old) = guard.promoted.remove(&cand) {
                        guard.manifest_cache.remove(&old.path);
                        evicted.push(old);
                    }
                }
            }
            spec
        };

        Ok((spec, evicted))
    }

    /// Delete a promoted layer if no active workspace or dependent promoted layer references it.
    pub fn delete_layer(
        &self,
        name: &str,
        referencing_workspaces: &[String],
    ) -> Result<ProjectSpec, ApiError> {
        let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
        if guard.base.contains_key(name) {
            return Err(ApiError::new(
                403,
                "cannot_delete_base_project",
                lean_kernel::types::Blame::Client,
                false,
                format!("cannot delete base project: {name}"),
            ));
        }
        if !guard.promoted.contains_key(name) {
            return Err(
                ApiError::not_found("unknown_project", format!("unknown project: {name}"))
                    .with_details(json!({ "available_projects": Self::available_names(&guard) })),
            );
        }
        if !referencing_workspaces.is_empty() {
            return Err(ApiError::conflict(
                "layer_in_use",
                format!("layer {name:?} is referenced by active workspaces"),
            )
            .with_details(json!({ "workspaces": referencing_workspaces })));
        }
        let active_pins = guard.pins.get(name).copied().unwrap_or(0);
        if active_pins > 0 {
            return Err(ApiError::conflict(
                "layer_in_use",
                format!("layer {name:?} is currently pinned by {active_pins} active operation(s)"),
            )
            .with_details(json!({ "active_pins": active_pins })));
        }
        let dependent_layers: Vec<String> = guard
            .promoted_deps
            .iter()
            .filter(|(owner, deps)| owner.as_str() != name && deps.contains(name))
            .map(|(owner, _)| owner.clone())
            .collect();
        if !dependent_layers.is_empty() {
            return Err(ApiError::conflict(
                "layer_in_use",
                format!("layer {name:?} is referenced by dependent promoted layers"),
            )
            .with_details(json!({ "dependent_layers": dependent_layers })));
        }
        guard.promoted_lru.retain(|k| k != name);
        guard.promoted_deps.remove(name);
        let spec = guard.promoted.remove(name).expect("verified present");
        guard.manifest_cache.remove(&spec.path);
        Ok(spec)
    }
}

fn is_promoted_manifest_eligible(rel: &str) -> bool {
    let mut parts = rel.split('/');
    let Some(first) = parts.next() else {
        return false;
    };
    if matches!(first, ".lake" | ".git")
        || first.starts_with(".tmp-")
        || first.starts_with(".staging-")
    {
        return false;
    }
    !parts.any(|p| p.starts_with(".tmp-") || p.starts_with(".staging-"))
}

#[allow(clippy::too_many_arguments)]
fn stage_promoted_tree_cow(
    src_dir: &Path,
    dst_dir: &Path,
    rel_prefix: &str,
    ws_canon: &Path,
    promoted_root_canon: &Path,
    src_dirs: &[String],
    copied_files: &mut BTreeMap<String, Sha256Hex>,
    copied_imports: &mut BTreeMap<String, Vec<String>>,
    copied_mod_to_file: &mut BTreeMap<String, String>,
    referenced_promoted: &mut BTreeSet<String>,
) -> std::io::Result<()> {
    let mut entries: Vec<_> = fs::read_dir(src_dir)?.collect::<std::io::Result<Vec<_>>>()?;
    entries.sort_by_key(|e| e.file_name());

    for entry in entries {
        let name_os = entry.file_name();
        let Some(name) = name_os.to_str() else {
            continue;
        };
        if name == ".git" || name.starts_with(".tmp-") || name.starts_with(".staging-") {
            continue;
        }
        let src_p = entry.path();
        let dst_p = dst_dir.join(name);
        let rel = if rel_prefix.is_empty() {
            name.to_owned()
        } else {
            format!("{rel_prefix}/{name}")
        };
        let ft = entry.file_type()?;

        if ft.is_symlink() {
            // P0-5: Fail closed on dangling/unresolvable symlinks during promote!
            let canon = fs::canonicalize(&src_p).map_err(|e| {
                std::io::Error::new(
                    e.kind(),
                    format!("broken symlink during promote at {}: {e}", src_p.display()),
                )
            })?;
            if canon.starts_with(ws_canon) {
                // Never symlink into the mutable workspace directory: materialize as real files!
                if canon.is_dir() {
                    fs::create_dir_all(&dst_p)?;
                    stage_promoted_tree_cow(
                        &canon,
                        &dst_p,
                        &rel,
                        ws_canon,
                        promoted_root_canon,
                        src_dirs,
                        copied_files,
                        copied_imports,
                        copied_mod_to_file,
                        referenced_promoted,
                    )?;
                } else if canon.is_file() {
                    copy_promoted_real_file(
                        &canon,
                        &dst_p,
                        &rel,
                        src_dirs,
                        copied_files,
                        copied_imports,
                        copied_mod_to_file,
                    )?;
                }
            } else {
                if let Ok(sub) = canon.strip_prefix(promoted_root_canon)
                    && let Some(first) = sub.components().next()
                    && let Some(dep_name) = first.as_os_str().to_str()
                {
                    referenced_promoted.insert(dep_name.to_owned());
                }
                symlink(&canon, &dst_p)?;
            }
        } else if ft.is_dir() {
            fs::create_dir_all(&dst_p)?;
            stage_promoted_tree_cow(
                &src_p,
                &dst_p,
                &rel,
                ws_canon,
                promoted_root_canon,
                src_dirs,
                copied_files,
                copied_imports,
                copied_mod_to_file,
                referenced_promoted,
            )?;
        } else if ft.is_file() {
            copy_promoted_real_file(
                &src_p,
                &dst_p,
                &rel,
                src_dirs,
                copied_files,
                copied_imports,
                copied_mod_to_file,
            )?;
        }
    }
    Ok(())
}

fn copy_promoted_real_file(
    src_p: &Path,
    dst_p: &Path,
    rel: &str,
    src_dirs: &[String],
    copied_files: &mut BTreeMap<String, Sha256Hex>,
    copied_imports: &mut BTreeMap<String, Vec<String>>,
    copied_mod_to_file: &mut BTreeMap<String, String>,
) -> std::io::Result<()> {
    if is_promoted_manifest_eligible(rel) {
        let bytes = fs::read(src_p)?;
        let sha = sha256_hex(&bytes);
        fs::write(dst_p, &bytes)?;
        if let Ok(md) = fs::metadata(src_p) {
            let _ = fs::set_permissions(dst_p, md.permissions());
        }
        if rel.ends_with(".lean")
            && rel != "lakefile.lean"
            && let Some(m) = relpath_to_module(rel, src_dirs)
        {
            let text = String::from_utf8_lossy(&bytes);
            copied_mod_to_file.insert(m.clone(), rel.to_owned());
            copied_imports.insert(m, extract_lean_imports(&text));
        }
        copied_files.insert(rel.to_owned(), sha);
    } else {
        fs::copy(src_p, dst_p)?;
    }
    Ok(())
}

/// Bootstrap a local Lean project directory (`lean-server project init`).
pub fn init_project_dir(
    dest: &Path,
    repo_url: Option<&str>,
    toolchain: Option<&str>,
    fetch_cache: bool,
) -> Result<Value, ApiError> {
    let mut env_path = std::env::var("PATH").unwrap_or_default();
    if let Some(home) = std::env::var_os("HOME") {
        let elan_bin = PathBuf::from(home).join(".elan/bin");
        if elan_bin.is_dir() {
            let s = elan_bin.to_string_lossy();
            if !env_path.split(':').any(|p| p == s) {
                env_path = if env_path.is_empty() {
                    s.into_owned()
                } else {
                    format!("{s}:{env_path}")
                };
            }
        }
    }
    let lake_bin = which_bin("lake").ok_or_else(|| {
        ApiError::server_error(
            500,
            "lake_not_found",
            false,
            "lake binary not found on PATH or in ~/.elan/bin",
        )
    })?;

    if let Some(url) = repo_url {
        let git_bin = which_bin("git").ok_or_else(|| {
            ApiError::server_error(500, "git_not_found", false, "git binary not found on PATH")
        })?;
        if dest.exists()
            && fs::read_dir(dest)
                .map(|mut it| it.next().is_some())
                .unwrap_or(false)
        {
            return Err(ApiError::bad_request(
                "destination_not_empty",
                format!("destination directory is not empty: {}", dest.display()),
            ));
        }
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).ok();
        }
        let out = Command::new(git_bin)
            .args(["clone", url])
            .arg(dest)
            .env("PATH", &env_path)
            .stdin(Stdio::null())
            .output()
            .map_err(|e| ApiError::server_error(500, "git_clone_failed", false, format!("{e}")))?;
        if !out.status.success() {
            return Err(ApiError::server_error(
                500,
                "git_clone_failed",
                false,
                format!(
                    "git clone failed: {}",
                    String::from_utf8_lossy(&out.stderr).trim()
                ),
            ));
        }
        if let Some(tc) = toolchain {
            let _ = fs::write(dest.join("lean-toolchain"), format!("{}\n", tc.trim()));
        }
    } else {
        fs::create_dir_all(dest)
            .map_err(|e| ApiError::server_error(500, "init_failed", false, format!("{e}")))?;
        let tc_file = dest.join("lean-toolchain");
        if toolchain.is_some() || !tc_file.is_file() {
            let tc_val = toolchain.unwrap_or(DEFAULT_TOOLCHAIN).trim();
            fs::write(&tc_file, format!("{tc_val}\n"))
                .map_err(|e| ApiError::server_error(500, "init_failed", false, format!("{e}")))?;
        }
        if !dest.join("lakefile.toml").is_file() && !dest.join("lakefile.lean").is_file() {
            let raw_name = dest
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("lean-project");
            let pkg_name: String = raw_name
                .chars()
                .map(|c| {
                    if c.is_ascii_alphanumeric() || matches!(c, '_' | '-') {
                        c
                    } else {
                        '-'
                    }
                })
                .collect();
            let lib_clean: String = raw_name
                .chars()
                .map(|c| {
                    if c.is_ascii_alphanumeric() || c == '_' {
                        c
                    } else {
                        '_'
                    }
                })
                .collect();
            let lib_name = if lib_clean.is_empty() {
                "MainLib".to_owned()
            } else if lib_clean.as_bytes()[0].is_ascii_digit() {
                format!("Lib_{lib_clean}")
            } else {
                let mut chs = lib_clean.chars();
                let first = chs.next().unwrap().to_ascii_uppercase();
                format!("{first}{}", chs.as_str())
            };
            let toml = format!(
                "name = \"{pkg_name}\"\ndefaultTargets = [\"{lib_name}\"]\n\n[[lean_lib]]\nname = \"{lib_name}\"\n"
            );
            let _ = fs::write(dest.join("lakefile.toml"), toml);
            let lib_file = dest.join(format!("{lib_name}.lean"));
            if !lib_file.exists() {
                let _ = fs::write(lib_file, "theorem init_ok : True := trivial\n");
            }
        }
    }

    let mut cache_fetched = false;
    let mut cache_log = String::new();
    let has_mathlib = fs::read_to_string(dest.join("lake-manifest.json"))
        .map(|s| s.to_ascii_lowercase().contains("\"mathlib\""))
        .unwrap_or(false);
    if fetch_cache
        && has_mathlib
        && let Ok(out) = Command::new(&lake_bin)
            .args(["exe", "cache", "get"])
            .current_dir(dest)
            .env("PATH", &env_path)
            .stdin(Stdio::null())
            .output()
    {
        cache_fetched = out.status.success();
        cache_log = String::from_utf8_lossy(&out.stdout).into_owned();
    }

    let build_out = Command::new(&lake_bin)
        .arg("build")
        .current_dir(dest)
        .env("PATH", &env_path)
        .stdin(Stdio::null())
        .output()
        .map_err(|e| ApiError::server_error(500, "lake_build_failed", false, format!("{e}")))?;
    if !build_out.status.success() {
        return Err(ApiError::server_error(
            500,
            "lake_build_failed",
            false,
            format!(
                "lake build failed: {}{}",
                String::from_utf8_lossy(&build_out.stdout),
                String::from_utf8_lossy(&build_out.stderr)
            ),
        ));
    }

    Ok(json!({
        "ok": true,
        "path": dest.to_string_lossy(),
        "toolchain": read_toolchain_tag(dest)?,
        "cache_fetched": cache_fetched,
        "cache_log": cache_log,
        "build_log": String::from_utf8_lossy(&build_out.stdout),
    }))
}
