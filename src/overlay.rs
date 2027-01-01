//! Copy-on-Write (CoW) symlink directory trie (`OverlayTrie`) and safe filesystem I/O helpers.
//!
//! Unmodified source and `.lake/build` subtrees stay read-only symlinks into immutable layers,
//! splitting only the minimal ancestor spine of writable overlays so workspace creation, promote,
//! and rebase run in milliseconds while preserving Linux `Shared_Clean` `.olean` page sharing.

use crate::ProjectSpec;
use crate::lean::{ApiError, RelPath, Sha256Hex};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

// Note [Sparse CoW overlay]
//
// Lean 4 FileWorkers load compiled `.olean` files via `mmap`. If N concurrent agents
// keep separate copies of `.lake/build` (as with plain `git worktree` builds), each
// copy gets distinct inodes, so Linux cannot share `Shared_Clean` pages across workers
// and every agent rebuilds shared dependencies. Conversely, kernel `overlayfs` requires
// mount namespaces/privileges that fail in many Linux and container setups.
//
// `OverlayTrie` gives each workspace an isolated directory view backed by immutable
// promoted layers using plain POSIX symlinks:
//   - Unmodified subtrees (`.lake/packages/mathlib`, untouched `.lake/build` dirs,
//     untouched source dirs) stay a single `ImmutableSymlink` into the layer.
//   - Writing or building a path `A/B/C.lean` replaces only the ancestor spine (`A/`,
//     `A/B/`) with real `SplitDir`s and symlinks every untouched sibling back to the
//     layer, so workspace creation, promotion, and rebase take milliseconds while
//     preserving cross-worker `.olean` page sharing.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TrieNode {
    ImmutableSymlink {
        layer_id: String,
        layer_rel: String,
    },
    SplitDir {
        children: BTreeMap<String, TrieNode>,
    },
    WritableFile {
        sha256: Option<Sha256Hex>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum FsOp {
    MkdirAll {
        rel: String,
    },
    Remove {
        rel: String,
    },
    SymlinkToLayer {
        rel: String,
        layer_id: String,
        layer_rel: String,
    },
    CopyFromLayer {
        rel: String,
        layer_id: String,
        layer_rel: String,
    },
}

/// Layer directory still waiting to be expanded along the active split spine.
struct InheritedLayerDir {
    layer_id: String,
    layer_rel: String,
}

// Invariant: writes must never traverse an `ImmutableSymlink`; callers must plan and
// apply `split_for_writable_paths` / `split_dir` before creating or modifying files.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OverlayTrie {
    base_layer_id: String,
    children: BTreeMap<String, TrieNode>,
}

fn join_rel(prefix: &str, segment: &str) -> String {
    if prefix.is_empty() {
        segment.to_owned()
    } else {
        format!("{prefix}/{segment}")
    }
}

fn normalize_segments(raw: &str) -> Option<Vec<String>> {
    if raw.is_empty() || raw.starts_with('/') || raw.contains('\\') {
        return None;
    }
    let mut segments = Vec::new();
    for segment in raw.split('/') {
        if segment.is_empty() {
            continue;
        }
        if segment == "." || segment == ".." {
            return None;
        }
        segments.push(segment.to_owned());
    }
    // Why: workspace overlays must never symlink or mutate `.git` metadata.
    if segments.is_empty() || segments[0] == ".git" {
        return None;
    }
    Some(segments)
}

fn is_valid_child(name: &str, is_root: bool) -> bool {
    !name.is_empty()
        && name != "."
        && name != ".."
        && !name.contains(['/', '\\'])
        && !(is_root && name == ".git")
}

fn direct_child_under<'a>(path: &'a str, dir_rel: &str) -> Option<&'a str> {
    let rest = if dir_rel.is_empty() {
        path
    } else {
        path.strip_prefix(dir_rel)?.strip_prefix('/')?
    };
    rest.split('/').next().filter(|segment| !segment.is_empty())
}

impl OverlayTrie {
    pub fn from_layer_top_entries(
        layer_id: &str,
        top_entries: &BTreeSet<String>,
    ) -> (Self, Vec<FsOp>) {
        let mut children = BTreeMap::new();
        let mut ops = Vec::new();
        for name in top_entries {
            if !is_valid_child(name, true) {
                continue;
            }
            children.insert(
                name.clone(),
                TrieNode::ImmutableSymlink {
                    layer_id: layer_id.to_owned(),
                    layer_rel: name.clone(),
                },
            );
            ops.push(FsOp::SymlinkToLayer {
                rel: name.clone(),
                layer_id: layer_id.to_owned(),
                layer_rel: name.clone(),
            });
        }
        (
            Self {
                base_layer_id: layer_id.to_owned(),
                children,
            },
            ops,
        )
    }

    pub fn base_layer_id(&self) -> &str {
        &self.base_layer_id
    }

    pub fn is_beneath_symlink(&self, rel: &str) -> bool {
        let Some(segs) = normalize_segments(rel) else {
            return false;
        };
        let mut cur = &self.children;
        for (idx, seg) in segs.iter().enumerate() {
            match cur.get(seg) {
                Some(TrieNode::ImmutableSymlink { .. }) => return true,
                Some(TrieNode::SplitDir { children }) => {
                    if idx + 1 == segs.len() {
                        return false;
                    }
                    cur = children;
                }
                _ => return false,
            }
        }
        false
    }

    pub fn set_writable_sha256(&mut self, rel: &str, sha256: Option<Sha256Hex>) -> bool {
        let Some(segs) = normalize_segments(rel) else {
            return false;
        };
        let mut cur = &mut self.children;
        for (idx, seg) in segs.iter().enumerate() {
            let Some(node) = cur.get_mut(seg) else {
                return false;
            };
            if idx + 1 == segs.len() {
                if let TrieNode::WritableFile { sha256: slot } = node {
                    *slot = sha256;
                    return true;
                }
                return false;
            }
            match node {
                TrieNode::SplitDir { children } => cur = children,
                _ => return false,
            }
        }
        false
    }

    pub fn remove_writable_path(&mut self, rel: &str) -> bool {
        fn remove_rec(map: &mut BTreeMap<String, TrieNode>, segs: &[String]) -> bool {
            let seg = &segs[0];
            if segs.len() == 1 {
                return matches!(map.get(seg), Some(TrieNode::WritableFile { .. }))
                    && map.remove(seg).is_some();
            }
            let (removed, empty) = match map.get_mut(seg) {
                Some(TrieNode::SplitDir { children }) => {
                    (remove_rec(children, &segs[1..]), children.is_empty())
                }
                _ => return false,
            };
            if removed && empty {
                map.remove(seg);
            }
            removed
        }
        normalize_segments(rel).is_some_and(|segs| remove_rec(&mut self.children, &segs))
    }

    /// Ensure `dir_rel` and all ancestors are `SplitDir`s while keeping siblings as `ImmutableSymlink`s.
    pub fn split_dir(
        &mut self,
        dir_rel: &str,
        list_layer_dir: impl Fn(&str, &str) -> BTreeSet<String>,
    ) -> Vec<FsOp> {
        let mut ops = Vec::new();
        if let Some(segs) = normalize_segments(dir_rel) {
            Self::split_spine(
                &mut self.children,
                "",
                &segs,
                false,
                None,
                &list_layer_dir,
                &mut ops,
            );
        }
        ops
    }

    /// Split the minimal ancestor spine for each writable file path and mark leaves `WritableFile`.
    pub fn split_for_writable_paths(
        &mut self,
        writable_paths: &BTreeSet<String>,
        list_layer_dir: impl Fn(&str, &str) -> BTreeSet<String>,
    ) -> Vec<FsOp> {
        let mut ops = Vec::new();
        for raw in writable_paths {
            if let Some(segs) = normalize_segments(raw) {
                Self::split_spine(
                    &mut self.children,
                    "",
                    &segs,
                    true,
                    None,
                    &list_layer_dir,
                    &mut ops,
                );
            }
        }
        ops
    }

    /// Build a `SplitDir` from `layer_dir`, symlinking every sibling back to the layer
    /// and returning the child along `next_segment` (if present) so `split_spine` can
    /// keep descending.
    fn materialize_split_dir(
        cur_rel: &str,
        next_segment: Option<&str>,
        layer_dir: InheritedLayerDir,
        remove_existing_symlink: bool,
        list_layer_dir: &impl Fn(&str, &str) -> BTreeSet<String>,
        ops: &mut Vec<FsOp>,
    ) -> (TrieNode, Option<InheritedLayerDir>) {
        if remove_existing_symlink {
            ops.push(FsOp::Remove {
                rel: cur_rel.to_owned(),
            });
        }
        ops.push(FsOp::MkdirAll {
            rel: cur_rel.to_owned(),
        });

        let mut split_children = BTreeMap::new();
        let mut next_inherited = None;
        for sibling in list_layer_dir(&layer_dir.layer_id, &layer_dir.layer_rel) {
            if !is_valid_child(&sibling, false) {
                continue;
            }
            let sibling_layer_rel = join_rel(&layer_dir.layer_rel, &sibling);
            if next_segment == Some(sibling.as_str()) {
                // Why: defer creating this child until the recursive call decides
                // whether it becomes a `WritableFile` or another `SplitDir`.
                next_inherited = Some(InheritedLayerDir {
                    layer_id: layer_dir.layer_id.clone(),
                    layer_rel: sibling_layer_rel,
                });
            } else {
                ops.push(FsOp::SymlinkToLayer {
                    rel: join_rel(cur_rel, &sibling),
                    layer_id: layer_dir.layer_id.clone(),
                    layer_rel: sibling_layer_rel.clone(),
                });
                split_children.insert(
                    sibling,
                    TrieNode::ImmutableSymlink {
                        layer_id: layer_dir.layer_id.clone(),
                        layer_rel: sibling_layer_rel,
                    },
                );
            }
        }
        (
            TrieNode::SplitDir {
                children: split_children,
            },
            next_inherited,
        )
    }

    /// Walk `segments`, splitting only the ancestor spine needed to make the target
    /// writable. See Note [Sparse CoW overlay].
    fn split_spine(
        children: &mut BTreeMap<String, TrieNode>,
        prefix: &str,
        segments: &[String],
        leaf_is_file: bool,
        inherited: Option<InheritedLayerDir>,
        list_layer_dir: &impl Fn(&str, &str) -> BTreeSet<String>,
        ops: &mut Vec<FsOp>,
    ) {
        let segment = &segments[0];
        let cur_rel = join_rel(prefix, segment);

        if leaf_is_file && segments.len() == 1 {
            // Invariant: unlink any existing symlink/dir before writing the file so
            // writes never follow an `ImmutableSymlink` back into the shared layer.
            if inherited.is_none()
                && matches!(
                    children.get(segment),
                    Some(TrieNode::ImmutableSymlink { .. } | TrieNode::SplitDir { .. })
                )
            {
                ops.push(FsOp::Remove { rel: cur_rel });
            }
            children.insert(segment.clone(), TrieNode::WritableFile { sha256: None });
            return;
        }

        let next_segment = segments.get(1).map(String::as_str);
        let next_inherited = if let Some(layer_dir) = inherited {
            let (node, next) = Self::materialize_split_dir(
                &cur_rel,
                next_segment,
                layer_dir,
                false,
                list_layer_dir,
                ops,
            );
            children.insert(segment.clone(), node);
            next
        } else {
            match children.get(segment).cloned() {
                Some(TrieNode::SplitDir { .. }) => None,
                Some(TrieNode::ImmutableSymlink {
                    layer_id,
                    layer_rel,
                }) => {
                    let (node, next) = Self::materialize_split_dir(
                        &cur_rel,
                        next_segment,
                        InheritedLayerDir {
                            layer_id,
                            layer_rel,
                        },
                        true,
                        list_layer_dir,
                        ops,
                    );
                    children.insert(segment.clone(), node);
                    next
                }
                Some(TrieNode::WritableFile { .. }) => {
                    ops.push(FsOp::Remove {
                        rel: cur_rel.clone(),
                    });
                    ops.push(FsOp::MkdirAll {
                        rel: cur_rel.clone(),
                    });
                    children.insert(
                        segment.clone(),
                        TrieNode::SplitDir {
                            children: BTreeMap::new(),
                        },
                    );
                    None
                }
                None => {
                    ops.push(FsOp::MkdirAll {
                        rel: cur_rel.clone(),
                    });
                    children.insert(
                        segment.clone(),
                        TrieNode::SplitDir {
                            children: BTreeMap::new(),
                        },
                    );
                    None
                }
            }
        };

        if segments.len() > 1
            && let Some(TrieNode::SplitDir {
                children: sub_children,
            }) = children.get_mut(segment)
        {
            Self::split_spine(
                sub_children,
                &cur_rel,
                &segments[1..],
                leaf_is_file,
                next_inherited,
                list_layer_dir,
                ops,
            );
        }
    }

    pub fn restore_path_to_layer(
        &mut self,
        rel: &str,
        layer_id: &str,
        exists_in_layer: bool,
    ) -> Vec<FsOp> {
        let mut ops = Vec::new();
        let Some(segs) = normalize_segments(rel) else {
            return ops;
        };
        if self.is_beneath_symlink(rel) {
            return ops;
        }
        let mut cur = &mut self.children;
        for seg in &segs[..segs.len() - 1] {
            match cur.get_mut(seg) {
                Some(TrieNode::SplitDir { children }) => cur = children,
                _ => return ops,
            }
        }
        let leaf = &segs[segs.len() - 1];
        let full_rel = segs.join("/");
        if exists_in_layer {
            let exact = matches!(
                cur.get(leaf),
                Some(TrieNode::ImmutableSymlink { layer_id: lid, layer_rel })
                    if lid == layer_id && layer_rel == &full_rel
            );
            if !exact {
                if cur.contains_key(leaf) {
                    ops.push(FsOp::Remove {
                        rel: full_rel.clone(),
                    });
                }
                ops.push(FsOp::SymlinkToLayer {
                    rel: full_rel.clone(),
                    layer_id: layer_id.to_owned(),
                    layer_rel: full_rel.clone(),
                });
                cur.insert(
                    leaf.clone(),
                    TrieNode::ImmutableSymlink {
                        layer_id: layer_id.to_owned(),
                        layer_rel: full_rel,
                    },
                );
            }
        } else if cur.remove(leaf).is_some() {
            ops.push(FsOp::Remove { rel: full_rel });
        }
        ops
    }

    /// Rebase this trie onto `new_layer_id`, preserving `writable_overlay_paths` untouched
    /// and repointing unmodified `ImmutableSymlink` subtrees in O(1).
    /// See Note [Sparse CoW overlay].
    pub fn plan_rebase(
        &mut self,
        new_layer_id: &str,
        writable_overlay_paths: &BTreeSet<String>,
        list_layer_dir: impl Fn(&str, &str) -> BTreeSet<String>,
    ) -> Vec<FsOp> {
        let mut overlays = BTreeSet::new();
        let mut ancestors = BTreeSet::new();
        for raw in writable_overlay_paths {
            let Some(segments) = normalize_segments(raw) else {
                continue;
            };
            overlays.insert(segments.join("/"));
            let mut prefix = String::new();
            for segment in &segments[..segments.len() - 1] {
                prefix = join_rel(&prefix, segment);
                ancestors.insert(prefix.clone());
            }
        }
        let mut ops = Vec::new();
        Self::rebase_dir_rec(
            &mut self.children,
            "",
            new_layer_id,
            &overlays,
            &ancestors,
            &list_layer_dir,
            &mut ops,
        );
        self.base_layer_id = new_layer_id.to_owned();
        ops
    }

    fn rebase_dir_rec(
        children: &mut BTreeMap<String, TrieNode>,
        dir_rel: &str,
        new_layer_id: &str,
        overlays: &BTreeSet<String>,
        ancestors: &BTreeSet<String>,
        list_layer_dir: &impl Fn(&str, &str) -> BTreeSet<String>,
        ops: &mut Vec<FsOp>,
    ) {
        let new_entries: BTreeSet<String> = list_layer_dir(new_layer_id, dir_rel)
            .into_iter()
            .filter(|name| is_valid_child(name, dir_rel.is_empty()))
            .collect();
        let mut all_names: BTreeSet<String> = children.keys().cloned().collect();
        all_names.extend(new_entries.iter().cloned());
        for overlay_path in overlays.iter().chain(ancestors.iter()) {
            if let Some(child) = direct_child_under(overlay_path, dir_rel) {
                all_names.insert(child.to_owned());
            }
        }
        for name in all_names {
            let child_rel = join_rel(dir_rel, &name);
            if overlays.contains(&child_rel) {
                if !matches!(children.get(&name), Some(TrieNode::WritableFile { .. })) {
                    if children.contains_key(&name) {
                        ops.push(FsOp::Remove { rel: child_rel });
                    }
                    children.insert(name, TrieNode::WritableFile { sha256: None });
                }
                continue;
            }
            if ancestors.contains(&child_rel) {
                if !matches!(children.get(&name), Some(TrieNode::SplitDir { .. })) {
                    if children.contains_key(&name) {
                        ops.push(FsOp::Remove {
                            rel: child_rel.clone(),
                        });
                    }
                    ops.push(FsOp::MkdirAll {
                        rel: child_rel.clone(),
                    });
                    children.insert(
                        name.clone(),
                        TrieNode::SplitDir {
                            children: BTreeMap::new(),
                        },
                    );
                }
                if let Some(TrieNode::SplitDir {
                    children: sub_children,
                }) = children.get_mut(&name)
                {
                    Self::rebase_dir_rec(
                        sub_children,
                        &child_rel,
                        new_layer_id,
                        overlays,
                        ancestors,
                        list_layer_dir,
                        ops,
                    );
                }
                continue;
            }
            if new_entries.contains(&name) {
                let already_points_to_new_layer = matches!(
                    children.get(&name),
                    Some(TrieNode::ImmutableSymlink { layer_id, layer_rel })
                        if layer_id == new_layer_id && layer_rel == &child_rel
                );
                if !already_points_to_new_layer {
                    if children.contains_key(&name) {
                        ops.push(FsOp::Remove {
                            rel: child_rel.clone(),
                        });
                    }
                    ops.push(FsOp::SymlinkToLayer {
                        rel: child_rel.clone(),
                        layer_id: new_layer_id.to_owned(),
                        layer_rel: child_rel.clone(),
                    });
                    children.insert(
                        name,
                        TrieNode::ImmutableSymlink {
                            layer_id: new_layer_id.to_owned(),
                            layer_rel: child_rel,
                        },
                    );
                }
            } else if children.remove(&name).is_some() {
                ops.push(FsOp::Remove { rel: child_rel });
            }
        }
    }
}

pub fn list_dir_entries(dir: &Path) -> BTreeSet<String> {
    fs::read_dir(dir)
        .ok()
        .map(|entries| {
            entries
                .flatten()
                .filter_map(|entry| entry.file_name().to_str().map(ToOwned::to_owned))
                .collect()
        })
        .unwrap_or_default()
}

pub fn list_layer_dir_from_map(
    layer_paths: &BTreeMap<String, PathBuf>,
    layer_id: &str,
    dir_rel: &str,
) -> BTreeSet<String> {
    let Some(base) = layer_paths.get(layer_id) else {
        return BTreeSet::new();
    };
    list_dir_entries(&if dir_rel.is_empty() {
        base.clone()
    } else {
        base.join(dir_rel)
    })
}

fn remove_path_no_follow(target: &Path) -> io::Result<()> {
    // Invariant: inspect `symlink_metadata` (lstat) so removing a symlinked directory
    // only unlinks the symlink and never recursively deletes the shared layer target.
    match fs::symlink_metadata(target) {
        Ok(meta) if meta.file_type().is_dir() => fs::remove_dir_all(target),
        Ok(_) => fs::remove_file(target),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(err) => Err(err),
    }
}

/// Execute [`FsOp`] instructions against `root`.
/// Invariant: never follows symlinks on delete and never hardlinks into immutable layers.
pub fn apply_fs_ops(
    root: &Path,
    ops: &[FsOp],
    layer_paths: &BTreeMap<String, PathBuf>,
) -> io::Result<()> {
    for op in ops {
        match op {
            FsOp::MkdirAll { rel } => fs::create_dir_all(root.join(rel))?,
            FsOp::Remove { rel } => remove_path_no_follow(&root.join(rel))?,
            FsOp::SymlinkToLayer {
                rel,
                layer_id,
                layer_rel,
            } => {
                let base = layer_paths.get(layer_id).ok_or_else(|| {
                    io::Error::new(
                        io::ErrorKind::NotFound,
                        format!("unknown layer {layer_id:?}"),
                    )
                })?;
                let raw_src = base.join(layer_rel);
                // Why: canonicalize symlink targets so chained layers point straight
                // to the underlying immutable file and stay valid across promotions.
                let target_path = fs::canonicalize(&raw_src).unwrap_or(raw_src);
                let dst = root.join(rel);
                if let Some(parent) = dst.parent() {
                    fs::create_dir_all(parent)?;
                }
                remove_path_no_follow(&dst)?;
                std::os::unix::fs::symlink(&target_path, &dst)?;
            }
            FsOp::CopyFromLayer {
                rel,
                layer_id,
                layer_rel,
            } => {
                let base = layer_paths.get(layer_id).ok_or_else(|| {
                    io::Error::new(
                        io::ErrorKind::NotFound,
                        format!("unknown layer {layer_id:?}"),
                    )
                })?;
                write_file_atomic(&root.join(rel), &fs::read(base.join(layer_rel))?)?;
            }
        }
    }
    Ok(())
}

/// Fast CoW symlink materialization backed by [`OverlayTrie`].
pub fn materialize_cow_dir_with_trie(
    project: &ProjectSpec,
    dst: &Path,
    split_lake_build: bool,
) -> Result<OverlayTrie, ApiError> {
    let map_err = |msg: String| ApiError::server_error(500, "materialize_failed", false, msg);
    fs::create_dir_all(dst)
        .map_err(|e| map_err(format!("failed creating {}: {e}", dst.display())))?;

    let mut top = list_dir_entries(&project.path);
    top.remove(".git");
    top.remove("Scratch.lean");

    let mut layer_paths = BTreeMap::new();
    layer_paths.insert(project.name.as_str().to_owned(), project.path.clone());

    let (mut trie, init_ops) = OverlayTrie::from_layer_top_entries(project.name.as_str(), &top);
    apply_fs_ops(dst, &init_ops, &layer_paths)
        .map_err(|e| map_err(format!("failed applying OverlayTrie init ops: {e}")))?;

    if split_lake_build {
        let mut ops = Vec::new();
        for dir in [
            ".lake",
            ".lake/build",
            ".lake/build/lib",
            ".lake/build/lib/lean",
            ".lake/build/ir",
            ".lake/build/bin",
        ] {
            ops.extend(trie.split_dir(dir, |lid, d| list_layer_dir_from_map(&layer_paths, lid, d)));
        }
        apply_fs_ops(dst, &ops, &layer_paths)
            .map_err(|e| map_err(format!("failed splitting .lake/build dirs: {e}")))?;

        let src_cfg = project.path.join(".lake/config");
        if src_cfg.exists() {
            let split_set = BTreeSet::from([".lake/config".to_owned()]);
            let split_ops = trie.split_for_writable_paths(&split_set, |lid, d| {
                list_layer_dir_from_map(&layer_paths, lid, d)
            });
            apply_fs_ops(dst, &split_ops, &layer_paths)
                .map_err(|e| map_err(format!("failed splitting .lake/config: {e}")))?;
            let dst_cfg = dst.join(".lake/config");
            let res = if src_cfg.is_dir() {
                copy_dir_cow(&src_cfg, &dst_cfg)
            } else {
                fs::read(&src_cfg).and_then(|b| write_file_atomic(&dst_cfg, &b))
            };
            res.map_err(|e| map_err(format!("failed copying .lake/config: {e}")))?;
        }
    }
    Ok(trie)
}

/// Copy `src` to `dst` via `cp -a --reflink=auto` with recursive symlink-preserving fallback.
pub fn copy_dir_cow(src: &Path, dst: &Path) -> io::Result<()> {
    if let Some(parent) = dst.parent() {
        fs::create_dir_all(parent)?;
    }
    remove_path_no_follow(dst)?;
    if let Ok(cp_bin) = which::which("cp") {
        let ok = Command::new(cp_bin)
            .args(["-a", "--reflink=auto"])
            .arg(src)
            .arg(dst)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|s| s.success());
        if ok && dst.is_dir() {
            return Ok(());
        }
        let _ = fs::remove_dir_all(dst);
    }
    copy_dir_preserving_symlinks(src, dst)
}

fn copy_dir_preserving_symlinks(src: &Path, dst: &Path) -> io::Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let ft = entry.file_type()?;
        let (sp, dp) = (entry.path(), dst.join(entry.file_name()));
        if ft.is_symlink() {
            std::os::unix::fs::symlink(fs::read_link(&sp)?, &dp)?;
        } else if ft.is_dir() {
            copy_dir_preserving_symlinks(&sp, &dp)?;
        } else if ft.is_file() {
            fs::copy(&sp, &dp)?;
        }
    }
    Ok(())
}

pub fn write_file_atomic(target: &Path, data: &[u8]) -> io::Result<()> {
    let parent = target
        .parent()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "target has no parent dir"))?;
    fs::create_dir_all(parent)?;
    let mut tmp = tempfile::Builder::new()
        .prefix(".tmp-sync-")
        .tempfile_in(parent)?;
    tmp.write_all(data)?;
    tmp.persist(target).map_err(|e| e.error)?;
    Ok(())
}

pub fn prune_empty_parents(path: &Path, stop_dir: &Path) {
    let stop = fs::canonicalize(stop_dir).unwrap_or_else(|_| stop_dir.to_path_buf());
    let mut cur = path.parent().map(Path::to_path_buf);
    while let Some(dir) = cur {
        let canon = fs::canonicalize(&dir).unwrap_or_else(|_| dir.clone());
        if canon == stop || !canon.starts_with(&stop) || fs::remove_dir(&dir).is_err() {
            break;
        }
        cur = dir.parent().map(Path::to_path_buf);
    }
}

fn map_resolve_err(e: io::Error, rel: &str) -> ApiError {
    if e.kind() == io::ErrorKind::NotFound {
        ApiError::not_found("file_not_found", format!("file not found: {rel}"))
    } else {
        ApiError::server_error(
            500,
            "path_check_failed",
            false,
            format!("failed resolving {rel}: {e}"),
        )
    }
}

/// Resolve `rel` strictly inside `root_canon` without traversing ANY symlinks.
pub fn resolve_within_root_no_symlinks(
    root_canon: &Path,
    rel: &RelPath,
    allow_missing_leaf: bool,
) -> Result<PathBuf, ApiError> {
    let root = fs::canonicalize(root_canon).unwrap_or_else(|_| root_canon.to_path_buf());
    let parts: Vec<&str> = rel.as_str().split('/').collect();
    let mut cur = root.clone();
    for (idx, comp) in parts.iter().enumerate() {
        cur.push(comp);
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(ApiError::bad_request(
                        "symlink_escape",
                        format!("symlink component rejected in path: {}", rel.as_str()),
                    ));
                }
                if idx + 1 < parts.len() && !meta.file_type().is_dir() {
                    return Err(ApiError::bad_request(
                        "invalid_relpath",
                        format!("non-directory component in path: {}", rel.as_str()),
                    ));
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound && allow_missing_leaf => {
                for rest in &parts[idx + 1..] {
                    cur.push(rest);
                }
                return Ok(cur);
            }
            Err(e) => return Err(map_resolve_err(e, rel.as_str())),
        }
    }
    if let Ok(resolved) = fs::canonicalize(&cur)
        && !resolved.starts_with(&root)
    {
        return Err(ApiError::bad_request(
            "symlink_escape",
            format!("resolved path escapes root: {}", rel.as_str()),
        ));
    }
    Ok(cur)
}

/// Resolve `rel` for read-only access inside `root_canon`, permitting symlinks whose canonical
/// target stays within `[root_canon] ∪ allowed_ro_roots`.
pub fn resolve_readable_within_roots(
    root_canon: &Path,
    rel: &RelPath,
    allowed_ro_roots: &[PathBuf],
) -> Result<PathBuf, ApiError> {
    let root = fs::canonicalize(root_canon).unwrap_or_else(|_| root_canon.to_path_buf());
    let allowed: Vec<PathBuf> = allowed_ro_roots
        .iter()
        .map(|p| fs::canonicalize(p).unwrap_or_else(|_| p.clone()))
        .collect();
    let is_allowed = |p: &Path| p.starts_with(&root) || allowed.iter().any(|r| p.starts_with(r));

    let parts: Vec<&str> = rel.as_str().split('/').collect();
    let mut cur = root.clone();
    for (idx, comp) in parts.iter().enumerate() {
        cur.push(comp);
        match fs::symlink_metadata(&cur) {
            Ok(meta) if meta.file_type().is_symlink() => {
                let comp_res =
                    fs::canonicalize(&cur).map_err(|e| map_resolve_err(e, rel.as_str()))?;
                if !is_allowed(&comp_res) {
                    return Err(ApiError::bad_request(
                        "symlink_escape",
                        format!("symlink escapes allowed roots: {}", rel.as_str()),
                    ));
                }
                let full_res = fs::canonicalize(root.join(rel.as_str()))
                    .map_err(|e| map_resolve_err(e, rel.as_str()))?;
                if !is_allowed(&full_res) {
                    return Err(ApiError::bad_request(
                        "symlink_escape",
                        format!("resolved path escapes allowed roots: {}", rel.as_str()),
                    ));
                }
                return Ok(full_res);
            }
            Ok(meta) if idx + 1 < parts.len() && !meta.file_type().is_dir() => {
                return Err(ApiError::bad_request(
                    "invalid_relpath",
                    format!("non-directory component in path: {}", rel.as_str()),
                ));
            }
            Ok(_) => {}
            Err(e) => return Err(map_resolve_err(e, rel.as_str())),
        }
    }
    let resolved = fs::canonicalize(&cur).map_err(|e| map_resolve_err(e, rel.as_str()))?;
    if !is_allowed(&resolved) {
        return Err(ApiError::bad_request(
            "symlink_escape",
            format!("resolved path escapes root: {}", rel.as_str()),
        ));
    }
    Ok(cur)
}

/// Pre-flight check before `OverlayTrie::split_for_writable_paths`: permits existing symlinks
/// ONLY if tracked as `ImmutableSymlink` in `trie` and resolving inside `allowed_ro_roots`.
pub fn validate_writable_or_tracked_symlink(
    ws_root: &Path,
    rel: &RelPath,
    trie: &OverlayTrie,
    allowed_ro_roots: &[PathBuf],
) -> Result<(), ApiError> {
    let root = fs::canonicalize(ws_root).unwrap_or_else(|_| ws_root.to_path_buf());
    let allowed: Vec<PathBuf> = allowed_ro_roots
        .iter()
        .map(|p| fs::canonicalize(p).unwrap_or_else(|_| p.clone()))
        .collect();
    let parts: Vec<&str> = rel.as_str().split('/').collect();
    let (mut cur, mut prefix) = (root, String::new());
    for (idx, comp) in parts.iter().enumerate() {
        cur.push(comp);
        if !prefix.is_empty() {
            prefix.push('/');
        }
        prefix.push_str(comp);
        match fs::symlink_metadata(&cur) {
            Ok(meta) if meta.file_type().is_symlink() => {
                if !trie.is_beneath_symlink(&prefix) {
                    return Err(ApiError::bad_request(
                        "symlink_escape",
                        format!("untracked symlink rejected in path: {}", rel.as_str()),
                    ));
                }
                let resolved = fs::canonicalize(&cur).map_err(|_| {
                    ApiError::bad_request(
                        "symlink_escape",
                        format!("dangling symlink rejected in path: {}", rel.as_str()),
                    )
                })?;
                if !allowed.iter().any(|r| resolved.starts_with(r)) {
                    return Err(ApiError::bad_request(
                        "symlink_escape",
                        format!("symlink escapes immutable layers in path: {}", rel.as_str()),
                    ));
                }
                return Ok(());
            }
            Ok(meta) if idx + 1 < parts.len() && !meta.file_type().is_dir() => {
                return Err(ApiError::bad_request(
                    "invalid_relpath",
                    format!("non-directory component in path: {}", rel.as_str()),
                ));
            }
            Ok(_) => {}
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(map_resolve_err(e, rel.as_str())),
        }
    }
    Ok(())
}
