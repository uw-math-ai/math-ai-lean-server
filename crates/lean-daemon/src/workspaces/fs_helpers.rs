//! Filesystem scanning, manifest hashing, import graph discovery, and build artifact helpers.

use crate::sandbox::{
    copy_tree_no_hardlink, resolve_readable_within_roots, resolve_within_root_no_symlinks,
    write_file_atomic,
};
use lean_kernel::imports::{
    artifact_relpaths_for_module, extract_lean_imports, parse_lakefile_src_dirs, relpath_to_module,
};
use lean_kernel::types::{RelPath, Sha256Hex, sha256_hex};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

pub(super) const LAKE_CONFIG_FILES: &[&str] = &[
    "lean-toolchain",
    "lakefile.toml",
    "lakefile.lean",
    "lake-manifest.json",
];

pub(super) fn is_lake_config_file(rel: &str) -> bool {
    LAKE_CONFIG_FILES.contains(&rel)
}

/// Helper for seeding files without hardlinks when restoring or cloning.
pub fn copy_workspace_snapshot(src: &Path, dst: &Path) -> std::io::Result<Vec<String>> {
    copy_tree_no_hardlink(src, dst, &[])
}

pub fn read_src_dirs(root: &Path) -> Vec<String> {
    let toml = fs::read_to_string(root.join("lakefile.toml")).ok();
    let lean = fs::read_to_string(root.join("lakefile.lean")).ok();
    parse_lakefile_src_dirs(toml.as_deref(), lean.as_deref())
}

/// `(module_imports, module_to_file, src_dirs)` scanned from a workspace tree.
pub type ImportGraphScan = (
    BTreeMap<String, Vec<String>>,
    BTreeMap<String, String>,
    Vec<String>,
);

pub fn scan_workspace_import_graph(root: &Path) -> ImportGraphScan {
    let src_dirs = read_src_dirs(root);
    let mut mod_imports = BTreeMap::new();
    let mut mod_to_file = BTreeMap::new();
    for rel in collect_workspace_lean_files(root) {
        if let Some(m) = relpath_to_module(&rel, &src_dirs) {
            mod_to_file.insert(m.clone(), rel.clone());
            if let Ok(text) = fs::read_to_string(root.join(&rel)) {
                mod_imports.insert(m, extract_lean_imports(&text));
            }
        }
    }
    (mod_imports, mod_to_file, src_dirs)
}

pub fn purge_module_artifacts(
    workspace_dir: &Path,
    rel_or_mod: &str,
    src_dirs: &[String],
) -> Vec<String> {
    // P1-4: Bail out immediately if `.lake` or `.lake/build` is a symlink!
    let lake_dir = workspace_dir.join(".lake");
    let build_dir = lake_dir.join("build");
    if lake_dir
        .symlink_metadata()
        .is_ok_and(|m| m.file_type().is_symlink())
        || build_dir
            .symlink_metadata()
            .is_ok_and(|m| m.file_type().is_symlink())
    {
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
        if let Ok(rp) = RelPath::parse(&rel)
            && let Ok(p) = resolve_within_root_no_symlinks(workspace_dir, &rp, true)
            && p.symlink_metadata().is_ok()
            && fs::remove_file(&p).is_ok()
        {
            purged.push(rel);
        }
    }
    purged
}

pub(super) fn restore_base_module_artifacts(
    base_dir: &Path,
    workspace_dir: &Path,
    rel_file: &str,
    src_dirs: &[String],
    allowed_ro_roots: &[PathBuf],
) {
    let lake_dir = workspace_dir.join(".lake");
    let build_dir = lake_dir.join("build");
    if lake_dir
        .symlink_metadata()
        .is_ok_and(|m| m.file_type().is_symlink())
        || build_dir
            .symlink_metadata()
            .is_ok_and(|m| m.file_type().is_symlink())
    {
        return;
    }
    let Some(module) = relpath_to_module(rel_file, src_dirs) else {
        return;
    };
    for art_rel in artifact_relpaths_for_module(&module) {
        let Ok(rp) = RelPath::parse(&art_rel) else {
            continue;
        };
        let Ok(src) = resolve_readable_within_roots(base_dir, &rp, allowed_ro_roots) else {
            continue;
        };
        if !src.is_file() {
            continue;
        }
        let Ok(dst) = resolve_within_root_no_symlinks(workspace_dir, &rp, true) else {
            continue;
        };
        if let Ok(bytes) = fs::read(&src) {
            let _ = write_file_atomic(&dst, &bytes);
        }
    }
}

fn walk_workspace_files_rec(
    cur_dir: &Path,
    rel_prefix: &str,
    depth: usize,
    skip_lake_config: bool,
    skip_tmp: bool,
    visited_dirs: &mut HashSet<PathBuf>,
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
        // Follow symlinks safely (supporting CoW symlink layers/workspaces) while guarding cycles.
        let Ok(meta) = fs::metadata(&path) else {
            continue;
        };
        if meta.is_dir() {
            let canon = fs::canonicalize(&path).unwrap_or_else(|_| path.clone());
            if visited_dirs.insert(canon) {
                walk_workspace_files_rec(
                    &path,
                    &rel,
                    depth + 1,
                    skip_lake_config,
                    skip_tmp,
                    visited_dirs,
                    out,
                );
            }
        } else if meta.is_file() {
            out.push((rel, path));
        }
    }
}

fn walk_workspace_files(
    root: &Path,
    skip_lake_config: bool,
    skip_tmp: bool,
) -> Vec<(String, PathBuf)> {
    let mut out = Vec::new();
    let mut visited = HashSet::new();
    let root_canon = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    visited.insert(root_canon);
    walk_workspace_files_rec(
        root,
        "",
        1,
        skip_lake_config,
        skip_tmp,
        &mut visited,
        &mut out,
    );
    out
}

pub(super) fn collect_workspace_lean_files(root: &Path) -> Vec<String> {
    walk_workspace_files(root, true, false)
        .into_iter()
        .map(|(rel, _)| rel)
        .filter(|rel| rel.ends_with(".lean"))
        .collect()
}

pub(crate) fn scan_workspace_manifest(root: &Path) -> BTreeMap<String, Sha256Hex> {
    let mut manifest = BTreeMap::new();
    for (rel, path) in walk_workspace_files(root, false, true) {
        if let Ok(bytes) = fs::read(&path) {
            manifest.insert(rel, sha256_hex(&bytes));
        }
    }
    manifest
}

pub(crate) type WorkspaceManifestScan = (
    BTreeMap<String, Sha256Hex>,
    Vec<String>,
    BTreeMap<String, Vec<String>>,
    BTreeMap<String, String>,
);

/// Single-pass scan returning `(files_sha256, src_dirs, mod_imports, mod_to_file)` with zero
/// extra file reads.
pub(crate) fn scan_workspace_manifest_and_imports(root: &Path) -> WorkspaceManifestScan {
    let src_dirs = read_src_dirs(root);
    let mut manifest = BTreeMap::new();
    let mut mod_imports = BTreeMap::new();
    let mut mod_to_file = BTreeMap::new();
    for (rel, path) in walk_workspace_files(root, false, true) {
        if let Ok(bytes) = fs::read(&path) {
            let sha = sha256_hex(&bytes);
            if rel.ends_with(".lean")
                && !is_lake_config_file(&rel)
                && let Some(m) = relpath_to_module(&rel, &src_dirs)
            {
                let text = String::from_utf8_lossy(&bytes);
                mod_to_file.insert(m.clone(), rel.clone());
                mod_imports.insert(m, extract_lean_imports(&text));
            }
            manifest.insert(rel, sha);
        }
    }
    (manifest, src_dirs, mod_imports, mod_to_file)
}

pub(super) fn base_file_sha256(
    base_root: &Path,
    rel_path: &str,
    allowed_ro_roots: &[PathBuf],
) -> Option<Sha256Hex> {
    let rp = RelPath::parse(rel_path).ok()?;
    let p = resolve_readable_within_roots(base_root, &rp, allowed_ro_roots).ok()?;
    if !p.is_file() {
        return None;
    }
    fs::read(&p).ok().map(|b| sha256_hex(&b))
}

pub(super) fn compute_manifest_sha256(manifest: &BTreeMap<String, Sha256Hex>) -> Sha256Hex {
    let mut buf = String::new();
    for (k, v) in manifest {
        buf.push_str(k);
        buf.push('\0');
        buf.push_str(v.as_str());
        buf.push('\n');
    }
    sha256_hex(buf.as_bytes())
}
