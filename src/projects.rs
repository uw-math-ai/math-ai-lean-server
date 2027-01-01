//! Immutable base project and promoted workspace layer registry, manifest caching,
//! `MountPlan` builder, CoW `promote`, and `project init`.

use crate::imports::{
    LakeLibSpec, extract_lean_imports, module_to_rel_stem, parse_lakefile_libs,
    parse_lakefile_src_dirs, relpath_to_module,
};
use crate::lean::{ApiError, Blame, LayerName, RelPath, Sha256Hex, sha256_hex};
use crate::sandbox::{DirRole, MountPlan, MountPlanSpec};
use crate::workspace::{read_src_dirs, scan_workspace_manifest_and_imports};
use crate::{ProjectSpec, read_toolchain_tag};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex, Weak};
use tokio::sync::OnceCell;

const DEFAULT_TOOLCHAIN: &str = "leanprover/lean4:v4.35.0";

pub fn build_mount_plan_with_promoted_root(
    project: &ProjectSpec,
    cwd: &Path,
    role: DirRole,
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
    let pkgs_resolved = fs::canonicalize(proj_abs.join(".lake/packages")).ok();

    let mut extra_ro: Vec<String> = extra_ro_binds
        .iter()
        .map(|p| {
            fs::canonicalize(p)
                .unwrap_or_else(|_| p.clone())
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    for sub in [".lake/build", ".lake/config"] {
        let cand = proj_abs.join(sub);
        if cand
            .symlink_metadata()
            .is_ok_and(|m| m.file_type().is_symlink())
            && let Ok(target) = fs::canonicalize(&cand)
        {
            let conflicts = role == DirRole::WritableWorkspace && target.starts_with(&cwd_abs);
            let s = target.to_string_lossy().into_owned();
            if !conflicts && !extra_ro.contains(&s) {
                extra_ro.push(s);
            }
        }
    }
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
        extra_ro_binds: extra_ro,
    })
}

pub fn has_base_module_olean(project: &ProjectSpec, rel_path: &RelPath) -> bool {
    let toml = fs::read_to_string(project.path.join("lakefile.toml")).ok();
    let lean = fs::read_to_string(project.path.join("lakefile.lean")).ok();
    let src_dirs = parse_lakefile_src_dirs(toml.as_deref(), lean.as_deref());
    let Some(module) = relpath_to_module(rel_path.as_str(), &src_dirs) else {
        return false;
    };
    let stem = module_to_rel_stem(&module);
    let build = project.path.join(".lake/build");
    build.join(format!("lib/lean/{stem}.olean")).is_file()
        || build.join(format!("lib/{stem}.olean")).is_file()
}

pub fn read_lakefile_libs(root: &Path) -> Vec<LakeLibSpec> {
    if let Ok(toml) = fs::read_to_string(root.join("lakefile.toml")) {
        let libs = parse_lakefile_libs(&toml);
        if !libs.is_empty() {
            return libs;
        }
    }
    fs::read_to_string(root.join("lakefile.lean"))
        .map(|s| parse_lakefile_libs(&s))
        .unwrap_or_default()
}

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
        if p.symlink_metadata().is_ok_and(|m| m.file_type().is_file())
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
    promoted_deps: HashMap<String, BTreeSet<String>>,
    pins: HashMap<String, usize>,
    manifest_cache: HashMap<PathBuf, Arc<OnceCell<Arc<LayerManifest>>>>,
}

#[derive(Debug)]
pub struct LayerPin {
    state: Weak<Mutex<ProjectState>>,
    layer_name: String,
}

impl Drop for LayerPin {
    fn drop(&mut self) {
        if let Some(st) = self.state.upgrade()
            && let Ok(mut g) = st.lock()
            && let Some(cnt) = g.pins.get_mut(&self.layer_name)
        {
            if *cnt <= 1 {
                g.pins.remove(&self.layer_name);
            } else {
                *cnt -= 1;
            }
        }
    }
}

pub struct ProjectManager {
    state: Arc<Mutex<ProjectState>>,
    promoted_root: PathBuf,
    base_ro_roots: Vec<PathBuf>,
    max_promoted_layers: usize,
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
        let mut base_ro_roots = Vec::new();
        let mut push_unique = |p: PathBuf| {
            if !base_ro_roots.contains(&p) {
                base_ro_roots.push(p);
            }
        };
        for p in base_projects {
            let proj_canon = fs::canonicalize(&p.path).unwrap_or_else(|_| p.path.clone());
            push_unique(proj_canon.clone());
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
        })
    }

    pub fn promoted_root(&self) -> &Path {
        &self.promoted_root
    }

    pub fn base_project_roots(&self) -> Vec<PathBuf> {
        self.base_ro_roots.clone()
    }

    pub fn allowed_ro_roots(&self) -> Vec<PathBuf> {
        let mut roots = self.base_ro_roots.clone();
        roots.push(
            fs::canonicalize(&self.promoted_root).unwrap_or_else(|_| self.promoted_root.clone()),
        );
        roots
    }

    pub fn layer_paths_map(&self) -> BTreeMap<String, PathBuf> {
        let g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        g.base
            .iter()
            .chain(g.promoted.iter())
            .map(|(k, v)| (k.clone(), v.path.clone()))
            .collect()
    }

    pub fn get_cached_manifest(&self, project: &ProjectSpec) -> Option<Arc<LayerManifest>> {
        self.state
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .manifest_cache
            .get(&project.path)
            .and_then(|c| c.get().cloned())
    }

    pub async fn get_or_scan_manifest(
        &self,
        project: &ProjectSpec,
    ) -> Result<Arc<LayerManifest>, ApiError> {
        let cell = {
            let mut g = self.state.lock().unwrap_or_else(|e| e.into_inner());
            Arc::clone(
                g.manifest_cache
                    .entry(project.path.clone())
                    .or_insert_with(|| Arc::new(OnceCell::new())),
            )
        };
        let path = project.path.clone();
        let manifest = cell
            .get_or_try_init(|| async move {
                tokio::task::spawn_blocking(move || {
                    let (files, src_dirs, mod_imports, mod_to_file) =
                        scan_workspace_manifest_and_imports(&path);
                    Arc::new(LayerManifest {
                        files,
                        src_dirs,
                        libs: read_lakefile_libs(&path),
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
                        format!("manifest scan join failed: {e}"),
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
        let g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        g.base
            .values()
            .chain(g.promoted.values())
            .map(ProjectSpec::to_wire_json)
            .collect()
    }

    pub fn get_project(&self, name: &str) -> Result<ProjectSpec, ApiError> {
        let mut g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(p) = g.base.get(name) {
            return Ok(p.clone());
        }
        if let Some(p) = g.promoted.get(name).cloned() {
            g.promoted_lru.retain(|k| k != name);
            g.promoted_lru.push_back(name.to_owned());
            return Ok(p);
        }
        Err(
            ApiError::not_found("unknown_project", format!("unknown project: {name}"))
                .with_details(json!({ "available_projects": Self::available_names(&g) })),
        )
    }

    pub fn get_project_pinned(&self, name: &str) -> Result<(ProjectSpec, LayerPin), ApiError> {
        let mut g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        let spec = if let Some(p) = g.base.get(name) {
            p.clone()
        } else if let Some(p) = g.promoted.get(name).cloned() {
            g.promoted_lru.retain(|k| k != name);
            g.promoted_lru.push_back(name.to_owned());
            p
        } else {
            return Err(
                ApiError::not_found("unknown_project", format!("unknown project: {name}"))
                    .with_details(json!({ "available_projects": Self::available_names(&g) })),
            );
        };
        *g.pins.entry(name.to_owned()).or_insert(0) += 1;
        Ok((
            spec,
            LayerPin {
                state: Arc::downgrade(&self.state),
                layer_name: name.to_owned(),
            },
        ))
    }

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
            None => LayerName::parse(&format!(
                "layer-{ws_id}-{}",
                &uuid::Uuid::new_v4().simple().to_string()[..8]
            ))?,
        };
        let key = layer_name.as_str().to_owned();
        let parent_manifest = {
            let g = self.state.lock().unwrap_or_else(|e| e.into_inner());
            if g.base.contains_key(&key) || g.promoted.contains_key(&key) {
                return Err(ApiError::conflict(
                    "layer_already_exists",
                    format!("layer already exists: {key}"),
                ));
            }
            g.manifest_cache
                .get(&parent.path)
                .and_then(|c| c.get().cloned())
        };

        fs::create_dir_all(&self.promoted_root)
            .map_err(|e| ApiError::server_error(500, "promote_failed", false, format!("{e}")))?;
        let promoted_canon =
            fs::canonicalize(&self.promoted_root).unwrap_or_else(|_| self.promoted_root.clone());
        let ws_canon = fs::canonicalize(ws_path).unwrap_or_else(|_| ws_path.to_path_buf());
        let staging = self.promoted_root.join(format!(
            ".staging-{key}-{}",
            &uuid::Uuid::new_v4().simple().to_string()[..10]
        ));

        let stage_res = (|| -> std::io::Result<(LayerManifest, BTreeSet<String>)> {
            fs::create_dir_all(&staging)?;
            let src_dirs = read_src_dirs(ws_path);
            let (mut copied_files, mut copied_imports, mut copied_mod_to_file, mut ref_promoted) = (
                BTreeMap::new(),
                BTreeMap::new(),
                BTreeMap::new(),
                BTreeSet::new(),
            );

            stage_promoted_tree_cow(
                ws_path,
                &staging,
                "",
                &ws_canon,
                &promoted_canon,
                &src_dirs,
                &mut copied_files,
                &mut copied_imports,
                &mut copied_mod_to_file,
                &mut ref_promoted,
            )?;

            let staging_lake = staging.join(".lake");
            if staging_lake
                .symlink_metadata()
                .is_ok_and(|m| m.file_type().is_dir())
            {
                let parent_pkgs = parent.path.join(".lake/packages");
                let staging_pkgs = staging_lake.join("packages");
                if parent_pkgs.exists() && staging_pkgs.symlink_metadata().is_err() {
                    let resolved = fs::canonicalize(&parent_pkgs).unwrap_or(parent_pkgs);
                    symlink(&resolved, &staging_pkgs)?;
                }
            }

            let manifest = if let Some(ref pm) = parent_manifest {
                let (mut files, mut mod_imports, mut mod_to_file) = (
                    pm.files.clone(),
                    pm.mod_imports.clone(),
                    pm.mod_to_file.clone(),
                );
                if let Some(wsm) = ws_manifest {
                    let deleted: Vec<String> = files
                        .keys()
                        .filter(|k| !wsm.contains_key(*k))
                        .cloned()
                        .collect();
                    for del in deleted {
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
                files.extend(copied_files);
                mod_to_file.extend(copied_mod_to_file);
                mod_imports.extend(copied_imports);
                LayerManifest {
                    files,
                    src_dirs,
                    libs: read_lakefile_libs(&staging),
                    mod_imports,
                    mod_to_file,
                }
            } else {
                let (files, scanned_dirs, mod_imports, mod_to_file) =
                    scan_workspace_manifest_and_imports(&staging);
                LayerManifest {
                    files,
                    src_dirs: scanned_dirs,
                    libs: read_lakefile_libs(&staging),
                    mod_imports,
                    mod_to_file,
                }
            };
            Ok((manifest, ref_promoted))
        })();

        let (layer_manifest, ref_promoted) = match stage_res {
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
            let mut g = self.state.lock().unwrap_or_else(|e| e.into_inner());
            if g.base.contains_key(&key) || g.promoted.contains_key(&key) || dst.exists() {
                drop(g);
                let _ = fs::remove_dir_all(&staging);
                return Err(ApiError::conflict(
                    "layer_already_exists",
                    format!("layer already exists: {key}"),
                ));
            }
            if let Err(e) = fs::rename(&staging, &dst) {
                drop(g);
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
            g.manifest_cache.insert(
                spec.path.clone(),
                Arc::new(OnceCell::new_with(Some(layer_manifest))),
            );
            g.promoted.insert(key.clone(), spec.clone());
            g.promoted_deps.insert(key.clone(), ref_promoted);
            g.promoted_lru.push_back(key.clone());

            if self.max_promoted_layers > 0 && g.promoted.len() > self.max_promoted_layers {
                let cands: Vec<String> = g.promoted_lru.iter().cloned().collect();
                for cand in cands {
                    if g.promoted.len() <= self.max_promoted_layers {
                        break;
                    }
                    let dep_on = g
                        .promoted_deps
                        .iter()
                        .any(|(o, deps)| o != &cand && deps.contains(&cand));
                    if cand == key
                        || active_project_names.contains(&cand)
                        || dep_on
                        || g.pins.get(&cand).copied().unwrap_or(0) > 0
                    {
                        continue;
                    }
                    g.promoted_lru.retain(|k| k != &cand);
                    g.promoted_deps.remove(&cand);
                    if let Some(old) = g.promoted.remove(&cand) {
                        g.manifest_cache.remove(&old.path);
                        evicted.push(old);
                    }
                }
            }
            spec
        };
        Ok((spec, evicted))
    }

    pub fn delete_layer(
        &self,
        name: &str,
        referencing_workspaces: &[String],
    ) -> Result<ProjectSpec, ApiError> {
        let mut g = self.state.lock().unwrap_or_else(|e| e.into_inner());
        if g.base.contains_key(name) {
            return Err(ApiError::new(
                403,
                "cannot_delete_base_project",
                Blame::Client,
                false,
                format!("cannot delete base project: {name}"),
            ));
        }
        if !g.promoted.contains_key(name) {
            return Err(
                ApiError::not_found("unknown_project", format!("unknown project: {name}"))
                    .with_details(json!({ "available_projects": Self::available_names(&g) })),
            );
        }
        if !referencing_workspaces.is_empty() {
            return Err(ApiError::conflict(
                "layer_in_use",
                format!("layer {name:?} is referenced by active workspaces"),
            )
            .with_details(json!({ "workspaces": referencing_workspaces })));
        }
        if g.pins.get(name).copied().unwrap_or(0) > 0 {
            return Err(ApiError::conflict(
                "layer_in_use",
                format!("layer {name:?} is pinned by active operations"),
            ));
        }
        let dep_layers: Vec<String> = g
            .promoted_deps
            .iter()
            .filter(|(o, deps)| o.as_str() != name && deps.contains(name))
            .map(|(o, _)| o.clone())
            .collect();
        if !dep_layers.is_empty() {
            return Err(ApiError::conflict(
                "layer_in_use",
                format!("layer {name:?} is referenced by dependent promoted layers"),
            )
            .with_details(json!({ "dependent_layers": dep_layers })));
        }
        g.promoted_lru.retain(|k| k != name);
        g.promoted_deps.remove(name);
        let spec = g.promoted.remove(name).expect("verified present");
        g.manifest_cache.remove(&spec.path);
        Ok(spec)
    }
}

fn is_promoted_manifest_eligible(rel: &str) -> bool {
    let mut parts = rel.split('/');
    let Some(first) = parts.next() else {
        return false;
    };
    !matches!(first, ".lake" | ".git")
        && !first.starts_with(".tmp-")
        && !first.starts_with(".staging-")
        && !parts.any(|p| p.starts_with(".tmp-") || p.starts_with(".staging-"))
}

#[allow(clippy::too_many_arguments)]
fn stage_promoted_tree_cow(
    src_dir: &Path,
    dst_dir: &Path,
    rel_prefix: &str,
    ws_canon: &Path,
    promoted_canon: &Path,
    src_dirs: &[String],
    copied_files: &mut BTreeMap<String, Sha256Hex>,
    copied_imports: &mut BTreeMap<String, Vec<String>>,
    copied_mod_to_file: &mut BTreeMap<String, String>,
    ref_promoted: &mut BTreeSet<String>,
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
        let (src_p, dst_p) = (entry.path(), dst_dir.join(name));
        let rel = if rel_prefix.is_empty() {
            name.to_owned()
        } else {
            format!("{rel_prefix}/{name}")
        };
        let ft = entry.file_type()?;
        if ft.is_symlink() {
            let canon = fs::canonicalize(&src_p).map_err(|e| {
                std::io::Error::new(
                    e.kind(),
                    format!("broken symlink at {}: {e}", src_p.display()),
                )
            })?;
            if canon.starts_with(ws_canon) {
                if canon.is_dir() {
                    fs::create_dir_all(&dst_p)?;
                    stage_promoted_tree_cow(
                        &canon,
                        &dst_p,
                        &rel,
                        ws_canon,
                        promoted_canon,
                        src_dirs,
                        copied_files,
                        copied_imports,
                        copied_mod_to_file,
                        ref_promoted,
                    )?;
                } else if canon.is_file() {
                    copy_promoted_file(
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
                if let Ok(sub) = canon.strip_prefix(promoted_canon)
                    && let Some(first) = sub.components().next()
                    && let Some(dep) = first.as_os_str().to_str()
                {
                    ref_promoted.insert(dep.to_owned());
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
                promoted_canon,
                src_dirs,
                copied_files,
                copied_imports,
                copied_mod_to_file,
                ref_promoted,
            )?;
        } else if ft.is_file() {
            copy_promoted_file(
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

fn copy_promoted_file(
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
            copied_mod_to_file.insert(m.clone(), rel.to_owned());
            copied_imports.insert(m, extract_lean_imports(&String::from_utf8_lossy(&bytes)));
        }
        copied_files.insert(rel.to_owned(), sha);
    } else {
        fs::copy(src_p, dst_p)?;
    }
    Ok(())
}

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
    let lake_bin = which::which("lake").map_err(|_| {
        ApiError::server_error(
            500,
            "lake_not_found",
            false,
            "lake binary not found on PATH or in ~/.elan/bin",
        )
    })?;

    if let Some(url) = repo_url {
        let git_bin = which::which("git").map_err(|_| {
            ApiError::server_error(500, "git_not_found", false, "git binary not found on PATH")
        })?;
        if dest.exists() && fs::read_dir(dest).is_ok_and(|mut it| it.next().is_some()) {
            return Err(ApiError::bad_request(
                "destination_not_empty",
                format!("destination directory is not empty: {}", dest.display()),
            ));
        }
        if let Some(p) = dest.parent() {
            let _ = fs::create_dir_all(p);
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
            let raw = dest
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("lean-project");
            let pkg: String = raw
                .chars()
                .map(|c| {
                    if c.is_ascii_alphanumeric() || matches!(c, '_' | '-') {
                        c
                    } else {
                        '-'
                    }
                })
                .collect();
            let lib_clean: String = raw
                .chars()
                .map(|c| {
                    if c.is_ascii_alphanumeric() || c == '_' {
                        c
                    } else {
                        '_'
                    }
                })
                .collect();
            let lib = if lib_clean.is_empty() {
                "MainLib".to_owned()
            } else if lib_clean.as_bytes()[0].is_ascii_digit() {
                format!("Lib_{lib_clean}")
            } else {
                let mut chs = lib_clean.chars();
                format!(
                    "{}{}",
                    chs.next().unwrap().to_ascii_uppercase(),
                    chs.as_str()
                )
            };
            let _ = fs::write(
                dest.join("lakefile.toml"),
                format!(
                    "name = \"{pkg}\"\ndefaultTargets = [\"{lib}\"]\n\n[[lean_lib]]\nname = \"{lib}\"\n"
                ),
            );
            let lib_file = dest.join(format!("{lib}.lean"));
            if !lib_file.exists() {
                let _ = fs::write(lib_file, "theorem init_ok : True := trivial\n");
            }
        }
    }

    let has_mathlib = fs::read_to_string(dest.join("lake-manifest.json"))
        .is_ok_and(|s| s.to_ascii_lowercase().contains("\"mathlib\""));
    let cache_fetched = fetch_cache
        && has_mathlib
        && Command::new(&lake_bin)
            .args(["exe", "cache", "get"])
            .current_dir(dest)
            .env("PATH", &env_path)
            .stdin(Stdio::null())
            .output()
            .is_ok_and(|o| o.status.success());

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
        "build_log": String::from_utf8_lossy(&build_out.stdout),
    }))
}
