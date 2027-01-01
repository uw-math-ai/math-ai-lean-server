//! Pure functional Copy-on-Write (CoW) symlink directory trie (`OverlayTrie`).
//!
//! Unmodified source subtrees and `.lake/build` subtrees stay single read-only symlinks
//! into immutable layer directories, splitting only the minimal ancestor spine of
//! writable overlay paths so workspace creation, `promote`, and `rebase` run in
//! $O(\text{depth} \times |\text{overlays}| + |\text{split\_nodes}|)$ filesystem ops
//! while preserving 100% Linux `Shared_Clean` `.olean` page-cache sharing on `ext4`.

use crate::types::Sha256Hex;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Node in an [`OverlayTrie`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TrieNode {
    /// Symlink pointing directly into an immutable base/promoted layer entry.
    ImmutableSymlink { layer_id: String, layer_rel: String },
    /// Real directory created only along the ancestor spine of writable overlays.
    SplitDir {
        children: BTreeMap<String, TrieNode>,
    },
    /// Writable overlay file owned by this workspace (never beneath an `ImmutableSymlink`).
    WritableFile { sha256: Option<Sha256Hex> },
}

/// Pure filesystem operations emitted by [`OverlayTrie`] transitions for execution
/// by a thin I/O shell (or deterministic virtual filesystem simulator in tests).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum FsOp {
    MkdirAll {
        rel: String,
    },
    /// Safely removes a file, symlink, or directory tree at `rel`.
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

/// Pure persistent CoW symlink directory trie representing a workspace root.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OverlayTrie {
    base_layer_id: String,
    children: BTreeMap<String, TrieNode>,
}

fn join_rel(prefix: &str, seg: &str) -> String {
    if prefix.is_empty() {
        seg.to_owned()
    } else {
        format!("{prefix}/{seg}")
    }
}

fn normalize_segments(raw: &str) -> Option<Vec<String>> {
    if raw.is_empty() || raw.starts_with('/') || raw.contains('\\') {
        return None;
    }
    let mut segs = Vec::new();
    for seg in raw.split('/') {
        if seg.is_empty() {
            continue;
        }
        if seg == "." || seg == ".." {
            return None;
        }
        segs.push(seg.to_owned());
    }
    if segs.is_empty() || segs[0] == ".git" {
        return None;
    }
    Some(segs)
}

fn is_valid_child_entry(name: &str, is_root: bool) -> bool {
    !name.is_empty()
        && name != "."
        && name != ".."
        && !name.contains('/')
        && !name.contains('\\')
        && !(is_root && name == ".git")
}

fn direct_child_under<'a>(path: &'a str, dir_rel: &str) -> Option<&'a str> {
    let rest = if dir_rel.is_empty() {
        path
    } else {
        path.strip_prefix(dir_rel)?.strip_prefix('/')?
    };
    rest.split('/').next().filter(|s| !s.is_empty())
}

impl OverlayTrie {
    /// Initialize a workspace trie with one `ImmutableSymlink` per top-level entry
    /// of `layer_id` (skipping `.git`), emitting corresponding [`FsOp::SymlinkToLayer`] ops.
    pub fn from_layer_top_entries(
        layer_id: &str,
        top_entries: &BTreeSet<String>,
    ) -> (Self, Vec<FsOp>) {
        let mut children = BTreeMap::new();
        let mut ops = Vec::new();

        for name in top_entries {
            if !is_valid_child_entry(name, true) {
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

    pub fn root_children(&self) -> &BTreeMap<String, TrieNode> {
        &self.children
    }

    /// Look up the exact [`TrieNode`] at `rel`, if present in the trie.
    pub fn get(&self, rel: &str) -> Option<&TrieNode> {
        let segs = normalize_segments(rel)?;
        let mut cur = &self.children;
        for (idx, seg) in segs.iter().enumerate() {
            let node = cur.get(seg)?;
            if idx + 1 == segs.len() {
                return Some(node);
            }
            match node {
                TrieNode::SplitDir { children } => cur = children,
                TrieNode::ImmutableSymlink { .. } | TrieNode::WritableFile { .. } => return None,
            }
        }
        None
    }

    /// Returns `true` iff `rel` is currently a [`TrieNode::WritableFile`] leaf in the trie.
    pub fn is_writable_file(&self, rel: &str) -> bool {
        matches!(self.get(rel), Some(TrieNode::WritableFile { .. }))
    }

    /// Returns `true` iff `rel` or any strict ancestor of `rel` is an [`TrieNode::ImmutableSymlink`].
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
                Some(TrieNode::WritableFile { .. }) | None => return false,
            }
        }
        false
    }

    /// Update the recorded content digest of an existing [`TrieNode::WritableFile`].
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
                TrieNode::ImmutableSymlink { .. } | TrieNode::WritableFile { .. } => return false,
            }
        }
        false
    }

    /// Remove a tracked [`TrieNode::WritableFile`] leaf at `rel` and prune any ancestor
    /// `SplitDir`s that become empty (leaving `ImmutableSymlink`s and non-empty dirs untouched).
    pub fn remove_writable_path(&mut self, rel: &str) -> bool {
        fn remove_rec(map: &mut BTreeMap<String, TrieNode>, segs: &[String]) -> bool {
            let seg = &segs[0];
            if segs.len() == 1 {
                if matches!(map.get(seg), Some(TrieNode::WritableFile { .. })) {
                    map.remove(seg);
                    return true;
                }
                return false;
            }
            let (removed, empty_after) = match map.get_mut(seg) {
                Some(TrieNode::SplitDir { children }) => {
                    let r = remove_rec(children, &segs[1..]);
                    (r, children.is_empty())
                }
                _ => return false,
            };
            if removed && empty_after {
                map.remove(seg);
            }
            removed
        }

        let Some(segs) = normalize_segments(rel) else {
            return false;
        };
        remove_rec(&mut self.children, &segs)
    }

    /// Ensure `dir_rel` (and all of its ancestors) is materialized as a real [`TrieNode::SplitDir`],
    /// preserving all sibling entries as [`TrieNode::ImmutableSymlink`]s without creating any
    /// dummy leaf file.
    pub fn split_dir(
        &mut self,
        dir_rel: &str,
        list_layer_dir: impl Fn(&str, &str) -> BTreeSet<String>,
    ) -> Vec<FsOp> {
        fn split_dir_rec(
            cur_map: &mut BTreeMap<String, TrieNode>,
            prefix: &str,
            segs: &[String],
            inherited_unmaterialized: Option<(String, String)>,
            list_layer_dir: &impl Fn(&str, &str) -> BTreeSet<String>,
            ops: &mut Vec<FsOp>,
        ) {
            let seg = &segs[0];
            let cur_rel = join_rel(prefix, seg);
            let next_seg = segs.get(1);

            let next_inherited = if let Some((layer_id, layer_rel)) = inherited_unmaterialized {
                ops.push(FsOp::MkdirAll {
                    rel: cur_rel.clone(),
                });
                let siblings = list_layer_dir(&layer_id, &layer_rel);
                let mut new_children = BTreeMap::new();
                let mut inherited = None;
                for sib in siblings {
                    if !is_valid_child_entry(&sib, false) {
                        continue;
                    }
                    let sib_layer_rel = join_rel(&layer_rel, &sib);
                    if next_seg.is_some_and(|ns| ns == &sib) {
                        inherited = Some((layer_id.clone(), sib_layer_rel));
                    } else {
                        let sib_rel = join_rel(&cur_rel, &sib);
                        ops.push(FsOp::SymlinkToLayer {
                            rel: sib_rel,
                            layer_id: layer_id.clone(),
                            layer_rel: sib_layer_rel.clone(),
                        });
                        new_children.insert(
                            sib,
                            TrieNode::ImmutableSymlink {
                                layer_id: layer_id.clone(),
                                layer_rel: sib_layer_rel,
                            },
                        );
                    }
                }
                cur_map.insert(
                    seg.clone(),
                    TrieNode::SplitDir {
                        children: new_children,
                    },
                );
                inherited
            } else {
                enum Action {
                    DescendExisting,
                    SplitSymlink(String, String),
                    ReplaceFileWithDir,
                    CreateNewDir,
                }
                let action = match cur_map.get(seg) {
                    Some(TrieNode::SplitDir { .. }) => Action::DescendExisting,
                    Some(TrieNode::ImmutableSymlink {
                        layer_id,
                        layer_rel,
                    }) => Action::SplitSymlink(layer_id.clone(), layer_rel.clone()),
                    Some(TrieNode::WritableFile { .. }) => Action::ReplaceFileWithDir,
                    None => Action::CreateNewDir,
                };
                match action {
                    Action::DescendExisting => None,
                    Action::SplitSymlink(layer_id, layer_rel) => {
                        ops.push(FsOp::Remove {
                            rel: cur_rel.clone(),
                        });
                        ops.push(FsOp::MkdirAll {
                            rel: cur_rel.clone(),
                        });
                        let siblings = list_layer_dir(&layer_id, &layer_rel);
                        let mut new_children = BTreeMap::new();
                        let mut inherited = None;
                        for sib in siblings {
                            if !is_valid_child_entry(&sib, false) {
                                continue;
                            }
                            let sib_layer_rel = join_rel(&layer_rel, &sib);
                            if next_seg.is_some_and(|ns| ns == &sib) {
                                inherited = Some((layer_id.clone(), sib_layer_rel));
                            } else {
                                let sib_rel = join_rel(&cur_rel, &sib);
                                ops.push(FsOp::SymlinkToLayer {
                                    rel: sib_rel,
                                    layer_id: layer_id.clone(),
                                    layer_rel: sib_layer_rel.clone(),
                                });
                                new_children.insert(
                                    sib,
                                    TrieNode::ImmutableSymlink {
                                        layer_id: layer_id.clone(),
                                        layer_rel: sib_layer_rel,
                                    },
                                );
                            }
                        }
                        cur_map.insert(
                            seg.clone(),
                            TrieNode::SplitDir {
                                children: new_children,
                            },
                        );
                        inherited
                    }
                    Action::ReplaceFileWithDir => {
                        ops.push(FsOp::Remove {
                            rel: cur_rel.clone(),
                        });
                        ops.push(FsOp::MkdirAll {
                            rel: cur_rel.clone(),
                        });
                        cur_map.insert(
                            seg.clone(),
                            TrieNode::SplitDir {
                                children: BTreeMap::new(),
                            },
                        );
                        None
                    }
                    Action::CreateNewDir => {
                        ops.push(FsOp::MkdirAll {
                            rel: cur_rel.clone(),
                        });
                        cur_map.insert(
                            seg.clone(),
                            TrieNode::SplitDir {
                                children: BTreeMap::new(),
                            },
                        );
                        None
                    }
                }
            };

            if segs.len() > 1
                && let Some(TrieNode::SplitDir { children }) = cur_map.get_mut(seg)
            {
                split_dir_rec(
                    children,
                    &cur_rel,
                    &segs[1..],
                    next_inherited,
                    list_layer_dir,
                    ops,
                );
            }
        }

        let mut ops = Vec::new();
        let Some(segs) = normalize_segments(dir_rel) else {
            return ops;
        };
        split_dir_rec(
            &mut self.children,
            "",
            &segs,
            None,
            &list_layer_dir,
            &mut ops,
        );
        ops
    }

    /// Restore a split leaf path `rel` back to `layer_id` (replacing a `WritableFile` or
    /// missing entry with `ImmutableSymlink` when `exists_in_layer` is `true`, or removing
    /// it when `exists_in_layer` is `false`). Never mutates paths already beneath an
    /// `ImmutableSymlink` pointing at `layer_id`.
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
            let already_exact = matches!(
                cur.get(leaf),
                Some(TrieNode::ImmutableSymlink { layer_id: lid, layer_rel })
                    if lid == layer_id && layer_rel == &full_rel
            );
            if !already_exact {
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

    /// Count `(split_dirs, immutable_symlinks, writable_files)` in the trie (excluding root).
    pub fn node_counts(&self) -> (usize, usize, usize) {
        fn count_map(map: &BTreeMap<String, TrieNode>) -> (usize, usize, usize) {
            let (mut dirs, mut syms, mut files) = (0, 0, 0);
            for node in map.values() {
                match node {
                    TrieNode::ImmutableSymlink { .. } => syms += 1,
                    TrieNode::WritableFile { .. } => files += 1,
                    TrieNode::SplitDir { children } => {
                        dirs += 1;
                        let (d, s, f) = count_map(children);
                        dirs += d;
                        syms += s;
                        files += f;
                    }
                }
            }
            (dirs, syms, files)
        }
        count_map(&self.children)
    }

    /// Split ONLY the minimal ancestor `ImmutableSymlink` spine for every path in
    /// `writable_paths`, replacing each ancestor symlink with a `SplitDir` whose
    /// untouched siblings remain `ImmutableSymlink`s, and marking every leaf as
    /// `WritableFile` (emitting `Remove` if a symlink/dir existed at the leaf so
    /// the caller can write or `CopyFromLayer`).
    ///
    /// Strictly enforces that no `WritableFile` ever lives under an `ImmutableSymlink`.
    pub fn split_for_writable_paths(
        &mut self,
        writable_paths: &BTreeSet<String>,
        list_layer_dir: impl Fn(&str, &str) -> BTreeSet<String>,
    ) -> Vec<FsOp> {
        let mut ops = Vec::new();
        for raw in writable_paths {
            let Some(segs) = normalize_segments(raw) else {
                continue;
            };
            Self::split_path_rec(
                &mut self.children,
                "",
                &segs,
                None,
                &list_layer_dir,
                &mut ops,
            );
        }
        ops
    }

    fn split_path_rec(
        cur_map: &mut BTreeMap<String, TrieNode>,
        prefix: &str,
        segs: &[String],
        inherited_unmaterialized: Option<(String, String)>,
        list_layer_dir: &impl Fn(&str, &str) -> BTreeSet<String>,
        ops: &mut Vec<FsOp>,
    ) {
        let seg = &segs[0];
        let cur_rel = join_rel(prefix, seg);

        if segs.len() == 1 {
            // Leaf writable file.
            if inherited_unmaterialized.is_some() {
                // Parent SplitDir was just created and skipped creating a symlink for `seg`.
                cur_map.insert(seg.clone(), TrieNode::WritableFile { sha256: None });
                return;
            }
            match cur_map.get(seg) {
                Some(TrieNode::WritableFile { .. }) => {}
                Some(TrieNode::ImmutableSymlink { .. }) | Some(TrieNode::SplitDir { .. }) => {
                    ops.push(FsOp::Remove { rel: cur_rel });
                    cur_map.insert(seg.clone(), TrieNode::WritableFile { sha256: None });
                }
                None => {
                    cur_map.insert(seg.clone(), TrieNode::WritableFile { sha256: None });
                }
            }
            return;
        }

        let next_seg = &segs[1];

        if let Some((layer_id, layer_rel)) = inherited_unmaterialized {
            // `cur_rel` is known to belong to `layer_id/layer_rel`, and we skipped creating
            // a temporary symlink for it when splitting its parent.
            ops.push(FsOp::MkdirAll {
                rel: cur_rel.clone(),
            });
            let siblings = list_layer_dir(&layer_id, &layer_rel);
            let mut new_children = BTreeMap::new();
            let mut next_inherited = None;

            for sib in siblings {
                if !is_valid_child_entry(&sib, false) {
                    continue;
                }
                let sib_layer_rel = join_rel(&layer_rel, &sib);
                if sib == *next_seg {
                    next_inherited = Some((layer_id.clone(), sib_layer_rel));
                } else {
                    let sib_rel = join_rel(&cur_rel, &sib);
                    ops.push(FsOp::SymlinkToLayer {
                        rel: sib_rel,
                        layer_id: layer_id.clone(),
                        layer_rel: sib_layer_rel.clone(),
                    });
                    new_children.insert(
                        sib,
                        TrieNode::ImmutableSymlink {
                            layer_id: layer_id.clone(),
                            layer_rel: sib_layer_rel,
                        },
                    );
                }
            }

            cur_map.insert(
                seg.clone(),
                TrieNode::SplitDir {
                    children: new_children,
                },
            );
            if let Some(TrieNode::SplitDir { children }) = cur_map.get_mut(seg) {
                Self::split_path_rec(
                    children,
                    &cur_rel,
                    &segs[1..],
                    next_inherited,
                    list_layer_dir,
                    ops,
                );
            }
            return;
        }

        // Normal descent into an already-materialized level.
        enum Action {
            DescendExisting,
            SplitSymlink(String, String),
            ReplaceFileWithDir,
            CreateNewDir,
        }

        let action = match cur_map.get(seg) {
            Some(TrieNode::SplitDir { .. }) => Action::DescendExisting,
            Some(TrieNode::ImmutableSymlink {
                layer_id,
                layer_rel,
            }) => Action::SplitSymlink(layer_id.clone(), layer_rel.clone()),
            Some(TrieNode::WritableFile { .. }) => Action::ReplaceFileWithDir,
            None => Action::CreateNewDir,
        };

        let next_inherited = match action {
            Action::DescendExisting => None,
            Action::SplitSymlink(layer_id, layer_rel) => {
                ops.push(FsOp::Remove {
                    rel: cur_rel.clone(),
                });
                ops.push(FsOp::MkdirAll {
                    rel: cur_rel.clone(),
                });
                let siblings = list_layer_dir(&layer_id, &layer_rel);
                let mut new_children = BTreeMap::new();
                let mut inherited = None;

                for sib in siblings {
                    if !is_valid_child_entry(&sib, false) {
                        continue;
                    }
                    let sib_layer_rel = join_rel(&layer_rel, &sib);
                    if sib == *next_seg {
                        inherited = Some((layer_id.clone(), sib_layer_rel));
                    } else {
                        let sib_rel = join_rel(&cur_rel, &sib);
                        ops.push(FsOp::SymlinkToLayer {
                            rel: sib_rel,
                            layer_id: layer_id.clone(),
                            layer_rel: sib_layer_rel.clone(),
                        });
                        new_children.insert(
                            sib,
                            TrieNode::ImmutableSymlink {
                                layer_id: layer_id.clone(),
                                layer_rel: sib_layer_rel,
                            },
                        );
                    }
                }

                cur_map.insert(
                    seg.clone(),
                    TrieNode::SplitDir {
                        children: new_children,
                    },
                );
                inherited
            }
            Action::ReplaceFileWithDir => {
                ops.push(FsOp::Remove {
                    rel: cur_rel.clone(),
                });
                ops.push(FsOp::MkdirAll {
                    rel: cur_rel.clone(),
                });
                cur_map.insert(
                    seg.clone(),
                    TrieNode::SplitDir {
                        children: BTreeMap::new(),
                    },
                );
                None
            }
            Action::CreateNewDir => {
                ops.push(FsOp::MkdirAll {
                    rel: cur_rel.clone(),
                });
                cur_map.insert(
                    seg.clone(),
                    TrieNode::SplitDir {
                        children: BTreeMap::new(),
                    },
                );
                None
            }
        };

        if let Some(TrieNode::SplitDir { children }) = cur_map.get_mut(seg) {
            Self::split_path_rec(
                children,
                &cur_rel,
                &segs[1..],
                next_inherited,
                list_layer_dir,
                ops,
            );
        }
    }

    /// Rebase this workspace trie onto `new_layer_id`, preserving all `writable_overlay_paths`
    /// untouched and repointing untouched `ImmutableSymlink` subtrees in $O(1)$ without
    /// walking unmodified subtrees.
    pub fn plan_rebase(
        &mut self,
        new_layer_id: &str,
        _changed_relpaths: &BTreeSet<String>,
        writable_overlay_paths: &BTreeSet<String>,
        list_layer_dir: impl Fn(&str, &str) -> BTreeSet<String>,
    ) -> Vec<FsOp> {
        let mut overlays = BTreeSet::new();
        let mut overlay_ancestors = BTreeSet::new();

        for raw in writable_overlay_paths {
            let Some(segs) = normalize_segments(raw) else {
                continue;
            };
            let full = segs.join("/");
            overlays.insert(full);
            let mut prefix = String::new();
            for seg in &segs[..segs.len() - 1] {
                prefix = join_rel(&prefix, seg);
                overlay_ancestors.insert(prefix.clone());
            }
        }

        let mut ops = Vec::new();
        Self::rebase_dir_rec(
            &mut self.children,
            "",
            new_layer_id,
            &overlays,
            &overlay_ancestors,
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
        overlay_ancestors: &BTreeSet<String>,
        list_layer_dir: &impl Fn(&str, &str) -> BTreeSet<String>,
        ops: &mut Vec<FsOp>,
    ) {
        let is_root = dir_rel.is_empty();
        let new_entries: BTreeSet<String> = list_layer_dir(new_layer_id, dir_rel)
            .into_iter()
            .filter(|name| is_valid_child_entry(name, is_root))
            .collect();

        let mut all_names: BTreeSet<String> = children.keys().cloned().collect();
        all_names.extend(new_entries.iter().cloned());
        for p in overlays.iter().chain(overlay_ancestors.iter()) {
            if let Some(child) = direct_child_under(p, dir_rel) {
                all_names.insert(child.to_owned());
            }
        }

        for name in all_names {
            let child_rel = join_rel(dir_rel, &name);
            let in_new = new_entries.contains(&name);

            if overlays.contains(&child_rel) {
                match children.get(&name) {
                    Some(TrieNode::WritableFile { .. }) => {
                        // Preserve local writable overlay untouched.
                    }
                    Some(TrieNode::ImmutableSymlink { .. }) | Some(TrieNode::SplitDir { .. }) => {
                        ops.push(FsOp::Remove { rel: child_rel });
                        children.insert(name, TrieNode::WritableFile { sha256: None });
                    }
                    None => {
                        children.insert(name, TrieNode::WritableFile { sha256: None });
                    }
                }
                continue;
            }

            if overlay_ancestors.contains(&child_rel) {
                let needs_create = match children.get(&name) {
                    Some(TrieNode::SplitDir { .. }) => false,
                    Some(TrieNode::ImmutableSymlink { .. })
                    | Some(TrieNode::WritableFile { .. }) => {
                        ops.push(FsOp::Remove {
                            rel: child_rel.clone(),
                        });
                        true
                    }
                    None => true,
                };
                if needs_create {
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
                        overlay_ancestors,
                        list_layer_dir,
                        ops,
                    );
                }
                continue;
            }

            // Neither an overlay nor containing any overlay:
            // repoint to `new_layer_id` in O(1) or remove if deleted from `new_layer_id`.
            if in_new {
                let already_exact = matches!(
                    children.get(&name),
                    Some(TrieNode::ImmutableSymlink { layer_id, layer_rel })
                        if layer_id == new_layer_id && layer_rel == &child_rel
                );
                if !already_exact {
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
