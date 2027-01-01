//! Persistent isolated workspaces: dual inline & content-addressed `sync`, mount-fingerprint-verified
//! in-place `rebase`, Kahn topological `analyze`, and read-only policy-free `axioms`.

mod analyze;
mod axioms;
mod fs_helpers;
mod rebase;
mod sync;

pub use fs_helpers::{
    ImportGraphScan, copy_workspace_snapshot, purge_module_artifacts, read_src_dirs,
    scan_workspace_import_graph,
};
pub(crate) use fs_helpers::{scan_workspace_manifest, scan_workspace_manifest_and_imports};

use crate::config::ProjectSpec;
use crate::host::monotonic_ms;
use crate::projects::{LayerPin, ProjectManager, materialize_cow_dir_with_trie};
use fs_helpers::{LAKE_CONFIG_FILES, compute_manifest_sha256};
use lean_kernel::overlay_trie::OverlayTrie;
use lean_kernel::types::{ApiError, Blame, Sha256Hex, WorkspaceId, sha256_hex};
use lean_kernel::validation::{LeanDeclName, LeanModuleName};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex as StdMutex};
use tokio::sync::Mutex as TokioMutex;

/// Mutable persistent workspace bound to a base or promoted project layer.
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

    pub fn to_wire_json(&self) -> Value {
        let meta = self.inner.lock().unwrap_or_else(|e| e.into_inner());
        json!({
            "workspace_id": self.workspace_id.as_str(),
            "project": meta.project.name.as_str(),
            "base_layer": meta.project.name.as_str(),
            "toolchain": meta.project.toolchain,
            "path": self.path.to_string_lossy(),
            "overlay_file_count": meta.overlay_files.len(),
            "file_count": meta.manifest.len(),
            "manifest_sha256": meta.manifest_sha256.as_ref().map(Sha256Hex::as_str),
            "dirty": self.dirty.load(Ordering::Acquire),
        })
    }
}

/// Optional test hook overriding axioms subprocess execution.
pub type AxiomsRunnerOverride = Arc<
    dyn Fn(
            &WorkspaceRecord,
            &LeanModuleName,
            &[LeanDeclName],
            &str,
        ) -> Result<(i32, String, String), ApiError>
        + Send
        + Sync,
>;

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

/// Manages persistent isolated workspaces on disk.
pub struct WorkspaceManager {
    root: PathBuf,
    registry: Arc<StdMutex<WorkspaceRegistry>>,
    rebase_import_graph_scans: Arc<AtomicU64>,
}

fn workspace_busy_error(ws_id: &str) -> ApiError {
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
            rebase_import_graph_scans: Arc::new(AtomicU64::new(0)),
        })
    }

    /// Number of full-workspace import-graph scans executed during `rebase` (for diagnostics/tests).
    pub fn rebase_import_graph_scan_count(&self) -> u64 {
        self.rebase_import_graph_scans.load(Ordering::Relaxed)
    }

    pub fn get(&self, ws_id: &str) -> Result<Arc<WorkspaceRecord>, ApiError> {
        let guard = self.registry.lock().unwrap_or_else(|e| e.into_inner());
        if guard.in_flight.contains(ws_id) {
            return Err(workspace_busy_error(ws_id));
        }
        match guard.records.get(ws_id) {
            Some(rec) if !rec.reclaimed.load(Ordering::Acquire) => Ok(Arc::clone(rec)),
            _ => Err(ApiError::not_found(
                "unknown_workspace",
                format!("unknown workspace: {ws_id}"),
            )),
        }
    }

    pub fn list_active(&self) -> Vec<Arc<WorkspaceRecord>> {
        let guard = self.registry.lock().unwrap_or_else(|e| e.into_inner());
        guard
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
            let mut guard = self.registry.lock().unwrap_or_else(|e| e.into_inner());
            if guard.in_flight.contains(ws_id) {
                return Err(workspace_busy_error(ws_id));
            }
            let Some(r) = guard.records.remove(ws_id) else {
                return Ok(None);
            };
            r.reclaimed.store(true, Ordering::Release);
            guard.in_flight.insert(ws_id.to_owned());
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

    /// Atomically verify TTL expiration AND `is_idle()` under registry lock before reaping.
    pub async fn reap_if_expired<F>(&self, ws_id: &str, ttl_ms: u64, is_idle: F) -> bool
    where
        F: FnOnce() -> bool,
    {
        let (rec, _flight) = {
            let mut guard = self.registry.lock().unwrap_or_else(|e| e.into_inner());
            if guard.in_flight.contains(ws_id) {
                return false;
            }
            let Some(existing) = guard.records.get(ws_id) else {
                return false;
            };
            let now = monotonic_ms();
            let expired =
                now.saturating_sub(existing.last_used_ms.load(Ordering::Acquire)) > ttl_ms;
            if !expired || !is_idle() {
                return false;
            }
            let r = guard.records.remove(ws_id).expect("verified present");
            r.reclaimed.store(true, Ordering::Release);
            guard.in_flight.insert(ws_id.to_owned());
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

    pub(super) async fn get_or_create_record(
        &self,
        ws_id: &WorkspaceId,
        project: &ProjectSpec,
        project_manager: Option<&ProjectManager>,
    ) -> Result<Arc<WorkspaceRecord>, ApiError> {
        let _flight = {
            let mut guard = self.registry.lock().unwrap_or_else(|e| e.into_inner());
            if guard.in_flight.contains(ws_id.as_str()) {
                return Err(workspace_busy_error(ws_id.as_str()));
            }
            if let Some(existing) = guard.records.get(ws_id.as_str())
                && !existing.reclaimed.load(Ordering::Acquire)
            {
                let cur_proj = existing.project();
                if cur_proj.name != project.name {
                    return Err(ApiError::conflict(
                        "workspace_project_mismatch",
                        format!(
                            "workspace {:?} belongs to project {:?}, not {:?}",
                            ws_id.as_str(),
                            cur_proj.name.as_str(),
                            project.name.as_str()
                        ),
                    ));
                }
                return Ok(Arc::clone(existing));
            }
            guard.in_flight.insert(ws_id.as_str().to_owned());
            InFlightGuard {
                registry: Arc::clone(&self.registry),
                ws_id: ws_id.as_str().to_owned(),
            }
        };

        // P0-5: Acquire a LayerPin BEFORE scanning/materializing so a promoted layer cannot
        // be deleted or LRU-evicted while this workspace is being created or lives in registry!
        let layer_pin = match project_manager {
            Some(pm) => Some(pm.get_project_pinned(project.name.as_str())?.1),
            None => None,
        };

        let cached_layer = match project_manager {
            Some(pm) => Some(pm.get_or_scan_manifest(project).await?),
            None => None,
        };

        // P1-1 + Phase 2B: Materialize into `.staging-<ws>-<uuid>` via `<5ms` OverlayTrie CoW
        // symlinks inside spawn_blocking OUTSIDE registry lock, then rename atomically into place!
        let root = self.root.clone();
        let ws_name = ws_id.as_str().to_owned();
        let proj_clone = project.clone();
        let (ws_dir, initial_trie, initial_manifest, initial_sha) =
            tokio::task::spawn_blocking(move || {
                let staging = root.join(format!(
                    ".staging-{ws_name}-{}",
                    &uuid::Uuid::new_v4().simple().to_string()[..10]
                ));
                let ws_dir = root.join(&ws_name);
                let mat_res = (|| -> Result<
                    (PathBuf, OverlayTrie, BTreeMap<String, Sha256Hex>, Sha256Hex),
                    ApiError,
                > {
                    let trie = materialize_cow_dir_with_trie(&proj_clone, &staging, true)?;
                    let initial_manifest = if let Some(ref layer) = cached_layer {
                        let mut m: BTreeMap<String, Sha256Hex> = layer
                            .files
                            .iter()
                            .filter(|(k, _)| {
                                *k != "Scratch.lean" && !k.split('/').any(|c| c == ".git")
                            })
                            .map(|(k, v)| (k.clone(), v.clone()))
                            .collect();
                        for cfg in LAKE_CONFIG_FILES {
                            if !m.contains_key(*cfg) {
                                let p = staging.join(cfg);
                                if p.is_file()
                                    && let Ok(bytes) = fs::read(&p)
                                {
                                    m.insert((*cfg).to_owned(), sha256_hex(&bytes));
                                }
                            }
                        }
                        m
                    } else {
                        scan_workspace_manifest(&staging)
                    };
                    let initial_sha = compute_manifest_sha256(&initial_manifest);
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
                    Ok((ws_dir, trie, initial_manifest, initial_sha))
                })();
                if mat_res.is_err() {
                    let _ = fs::remove_dir_all(&staging);
                }
                mat_res
            })
            .await
            .map_err(|e| {
                ApiError::server_error(
                    500,
                    "materialize_failed",
                    false,
                    format!("workspace materialization task failed: {e}"),
                )
            })??;

        let rec = Arc::new(WorkspaceRecord {
            workspace_id: ws_id.clone(),
            path: ws_dir,
            fs_lock: Arc::new(TokioMutex::new(())),
            inner: StdMutex::new(WorkspaceMeta {
                project: project.clone(),
                layer_pin,
                trie: initial_trie,
                overlay_files: BTreeMap::new(),
                built_local_modules: BTreeSet::new(),
                deleted_local_modules: BTreeSet::new(),
                manifest: initial_manifest,
                manifest_sha256: Some(initial_sha),
            }),
            last_used_ms: AtomicU64::new(monotonic_ms()),
            reclaimed: AtomicBool::new(false),
            dirty: AtomicBool::new(false),
        });
        {
            let mut guard = self.registry.lock().unwrap_or_else(|e| e.into_inner());
            guard
                .records
                .insert(ws_id.as_str().to_owned(), Arc::clone(&rec));
        }
        Ok(rec)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_kernel::types::LayerName;

    #[tokio::test]
    async fn p1_2_workspace_busy_is_retryable_at_all_three_sites() {
        let tmp = tempfile::tempdir().unwrap();
        let mgr = WorkspaceManager::new(tmp.path()).unwrap();
        let ws_id = WorkspaceId::parse("ws_busy").unwrap();
        let proj = ProjectSpec {
            name: LayerName::parse("demo").unwrap(),
            path: tmp.path().to_path_buf(),
            toolchain: "v4.37.0".to_owned(),
            toolchain_dir: tmp.path().to_path_buf(),
            promoted: false,
            parent_project: None,
        };

        // Mark workspace as in-flight (simulating concurrent creation or deletion).
        {
            let mut guard = mgr.registry.lock().unwrap();
            guard.in_flight.insert(ws_id.as_str().to_owned());
        }

        let err_get = mgr
            .get(ws_id.as_str())
            .err()
            .expect("get should return busy");
        assert_eq!(err_get.status, 409);
        assert_eq!(err_get.code, "workspace_busy");
        assert_eq!(err_get.blame, Blame::Server);
        assert!(err_get.retryable, "get workspace_busy must be retryable");

        let err_del = mgr
            .delete(ws_id.as_str())
            .await
            .err()
            .expect("delete should return busy");
        assert_eq!(err_del.status, 409);
        assert_eq!(err_del.code, "workspace_busy");
        assert_eq!(err_del.blame, Blame::Server);
        assert!(err_del.retryable, "delete workspace_busy must be retryable");

        let err_create = mgr
            .get_or_create_record(&ws_id, &proj, None)
            .await
            .err()
            .expect("get_or_create_record should return busy");
        assert_eq!(err_create.status, 409);
        assert_eq!(err_create.code, "workspace_busy");
        assert_eq!(err_create.blame, Blame::Server);
        assert!(
            err_create.retryable,
            "get_or_create_record workspace_busy must be retryable"
        );
    }
}
