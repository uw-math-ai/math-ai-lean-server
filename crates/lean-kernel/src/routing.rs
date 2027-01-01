//! Pure worker routing (`SharedHeaderSlot` vs. `WorkspaceDedicated`) and
//! selective rebase invalidation for open LSP documents.

use crate::types::{ApiError, RelPath, Sha256Hex};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Routing destination for a check/goal request.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum WorkerRoute {
    /// Reuse a shared `(layer_id, lib_root, exact header_sha256)` slot across workspaces
    /// when the file's transitive imports are completely disjoint from workspace-local edits.
    SharedHeaderSlot {
        layer_id: String,
        lib_root: String,
        header_sha256: Sha256Hex,
    },
    /// Route to the workspace's dedicated LSP session because local `.olean`/source edits
    /// or `lakefile`/`lean-toolchain` overrides affect elaboration.
    WorkspaceDedicated { workspace_id: String },
}

/// Pure routing decision for checking a file in `workspace_id`.
///
/// Routes to [`WorkerRoute::SharedHeaderSlot`] iff:
/// - `!layer_id.is_empty()` and `!lib_root.is_empty()`,
/// - `!has_lakefile_override` (workspace has no modified `lakefile.lean`/`lakefile.toml`/`lean-toolchain`), and
/// - `transitive_imports` is disjoint from `ws_local_modified_or_built_modules`.
#[allow(clippy::too_many_arguments)]
pub fn route_check(
    workspace_id: &str,
    layer_id: &str,
    lib_root: &str,
    header_sha256: Sha256Hex,
    transitive_imports: &BTreeSet<String>,
    ws_local_modified_or_built_modules: &BTreeSet<String>,
    has_lakefile_override: bool,
) -> WorkerRoute {
    route_check_guarded(
        workspace_id,
        layer_id,
        (!lib_root.is_empty()).then_some(lib_root),
        header_sha256,
        transitive_imports,
        ws_local_modified_or_built_modules,
        has_lakefile_override,
        "never",
        false,
        true,
    )
}

/// Guarded pure routing decision enforcing all `[P0-1]` `SharedHeaderSlot` invariants:
/// - `shared_slot_lib_root` is `Some(lib_root)` (exact `lakefile` submodule glob match),
/// - `dependency_build_mode == "never"`,
/// - `!has_malformed_import` (no malformed import line truncated header parsing),
/// - `all_local_deps_have_base_olean` (every local project module in `transitive_imports`
///   already has a compiled `.olean` in the base layer),
/// - `transitive_imports` is disjoint from `ws_local_modified_or_built_modules`, and
/// - `!has_lakefile_override`.
#[allow(clippy::too_many_arguments)]
pub fn route_check_guarded(
    workspace_id: &str,
    layer_id: &str,
    shared_slot_lib_root: Option<&str>,
    header_sha256: Sha256Hex,
    transitive_imports: &BTreeSet<String>,
    ws_local_modified_or_built_modules: &BTreeSet<String>,
    has_lakefile_override: bool,
    dependency_build_mode: &str,
    has_malformed_import: bool,
    all_local_deps_have_base_olean: bool,
) -> WorkerRoute {
    if let Some(lib_root) = shared_slot_lib_root
        && !layer_id.is_empty()
        && !lib_root.is_empty()
        && dependency_build_mode == "never"
        && !has_malformed_import
        && all_local_deps_have_base_olean
        && !has_lakefile_override
        && transitive_imports.is_disjoint(ws_local_modified_or_built_modules)
    {
        WorkerRoute::SharedHeaderSlot {
            layer_id: layer_id.to_owned(),
            lib_root: lib_root.to_owned(),
            header_sha256,
        }
    } else {
        WorkerRoute::WorkspaceDedicated {
            workspace_id: workspace_id.to_owned(),
        }
    }
}

/// Returns `true` if `rel_path` modifies Lake project configuration or toolchain selection,
/// requiring [`WorkerRoute::WorkspaceDedicated`].
pub fn is_lakefile_or_toolchain_path(rel_path: &str) -> bool {
    matches!(
        rel_path.trim_start_matches("./"),
        "lakefile.lean" | "lakefile.toml" | "lean-toolchain" | "lake-manifest.json"
    )
}

/// Select ONLY the open document relpaths whose transitive import set (which may also
/// include the document's own module name) intersects `changed_modules`.
///
/// Unrelated open documents keep their warm `FileWorker`s alive across `rebase`.
pub fn select_invalidated_open_docs(
    open_doc_transitive_imports: &BTreeMap<String, BTreeSet<String>>,
    changed_modules: &BTreeSet<String>,
) -> BTreeSet<String> {
    if changed_modules.is_empty() {
        return BTreeSet::new();
    }
    open_doc_transitive_imports
        .iter()
        .filter(|(_, modules)| !modules.is_disjoint(changed_modules))
        .map(|(rel_path, _)| rel_path.clone())
        .collect()
}

/// Variant of [`select_invalidated_open_docs`] accepting each open document's optional
/// own module name separately from its transitive imports.
pub fn select_invalidated_open_docs_with_own_module(
    open_docs: &BTreeMap<String, (Option<String>, BTreeSet<String>)>,
    changed_modules: &BTreeSet<String>,
) -> BTreeSet<String> {
    if changed_modules.is_empty() {
        return BTreeSet::new();
    }
    open_docs
        .iter()
        .filter(|(_, (own_module, deps))| {
            own_module
                .as_deref()
                .is_some_and(|m| changed_modules.contains(m))
                || !deps.is_disjoint(changed_modules)
        })
        .map(|(rel_path, _)| rel_path.clone())
        .collect()
}

/// Compute the validated writable relative path for a shared header slot file:
/// `<lib_root>/__ls_slot_<slot_idx>.lean` (or `__ls_slot_<slot_idx>.lean` if `lib_root == "."`).
pub fn shared_slot_relpath(lib_root: &str, slot_idx: usize) -> Result<RelPath, ApiError> {
    let trimmed = lib_root.trim();
    if trimmed.is_empty() {
        return Err(ApiError::bad_request(
            "invalid_lib_root",
            "lib_root must not be empty",
        ));
    }
    let filename = format!("__ls_slot_{slot_idx}.lean");
    let candidate = if trimmed == "." {
        filename
    } else {
        format!("{trimmed}/{filename}")
    };
    RelPath::parse_writable(&candidate)
}
