//! Reverse-import closure analysis and `.olean` readiness reporting for workspaces.

use super::WorkspaceManager;
use super::fs_helpers::scan_workspace_import_graph;
use crate::projects::{ProjectManager, overlay_import_graph};
use lean_kernel::imports::{compute_reverse_import_closure, module_to_rel_stem};
use lean_kernel::types::{ApiError, RelPath};
use lean_kernel::validation::LeanModuleName;
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::sync::atomic::Ordering;

impl WorkspaceManager {
    /// Analyze workspace reverse-import closure in Kahn topological order and `.olean` readiness.
    pub async fn analyze(
        &self,
        ws_id: &str,
        files: Option<&[String]>,
        project_manager: Option<&ProjectManager>,
    ) -> Result<Value, ApiError> {
        let rec = self.get(ws_id)?;
        let _fs = rec.fs_lock.lock().await;
        if rec.reclaimed.load(Ordering::Acquire) {
            return Err(ApiError::conflict(
                "workspace_reclaimed",
                format!("workspace was reclaimed: {ws_id}"),
            ));
        }

        let explicit_targets: Option<Vec<String>> = match files {
            Some(list) if !list.is_empty() => {
                let mut out = Vec::with_capacity(list.len());
                for f in list {
                    if f.ends_with(".lean") {
                        out.push(RelPath::parse_writable(f)?.into_inner());
                    } else {
                        out.push(LeanModuleName::parse(f)?.as_str().to_owned());
                    }
                }
                Some(out)
            }
            _ => None,
        };
        let (project, overlay_keys) = {
            let meta = rec.inner.lock().unwrap_or_else(|e| e.into_inner());
            (
                meta.project.clone(),
                meta.overlay_files
                    .keys()
                    .cloned()
                    .collect::<BTreeSet<String>>(),
            )
        };
        let overlay_lean_files: Vec<String> = if explicit_targets.is_none() {
            overlay_keys
                .iter()
                .filter(|k| k.ends_with(".lean"))
                .cloned()
                .collect()
        } else {
            Vec::new()
        };
        let base_manifest = match project_manager {
            Some(pm) => Some(pm.get_or_scan_manifest(&project).await?),
            None => None,
        };

        let ws_path = rec.path.clone();
        let ws_id_owned = ws_id.to_owned();
        let res = tokio::task::spawn_blocking(move || {
            let (mod_imports, mod_to_file, src_dirs) = match base_manifest {
                Some(ref bm) => overlay_import_graph(bm, &ws_path, &overlay_keys),
                None => scan_workspace_import_graph(&ws_path),
            };
            let target_files = if let Some(t) = explicit_targets {
                t
            } else if !overlay_lean_files.is_empty() {
                overlay_lean_files
            } else {
                mod_to_file.values().cloned().collect()
            };

            let closure = compute_reverse_import_closure(
                &mod_imports,
                &mod_to_file,
                &target_files,
                &src_dirs,
            );

            let build_dir = ws_path.join(".lake/build");
            let mut ready_count = 0usize;
            let mut missing_local = Vec::new();
            for m in &closure.affected_modules {
                let stem = module_to_rel_stem(m);
                let has_olean = build_dir
                    .join("lib/lean")
                    .join(format!("{stem}.olean"))
                    .is_file()
                    || build_dir
                        .join("lib")
                        .join(format!("{stem}.olean"))
                        .is_file();
                if has_olean {
                    ready_count += 1;
                } else {
                    missing_local.push(m.clone());
                }
            }

            json!({
                "ok": true,
                "workspace_id": ws_id_owned,
                "files": target_files,
                "changed_modules": closure.changed_modules,
                "affected_modules": closure.affected_modules,
                "affected_files": closure.affected_files,
                "ready_count": ready_count,
                "missing_local": missing_local,
            })
        })
        .await
        .map_err(|e| ApiError::server_error(500, "analyze_join_failed", false, format!("{e}")))?;

        rec.touch();
        Ok(res)
    }
}
