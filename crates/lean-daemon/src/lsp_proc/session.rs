//! Persistent Lean 4 LSP child process lifecycle, document LRU management, and watched-file notifications.

use super::protocol::{file_uri_to_path, path_to_file_uri};
use super::types::{LspSessionConfig, OpenDoc, SessionInner, StderrRing, WATCHED_FILE_DELETED};
use crate::host::monotonic_ms;
use crate::sandbox::{kill_process_group, resolve_readable_within_roots, terminate_tokio_child};
use lean_kernel::lsp_diff::{compute_incremental_change, is_worker_crash_diagnostic};
use lean_kernel::mount::Access;
use lean_kernel::types::{ApiError, DiagnosticSeverity, RelPath, SessionGen, sha256_hex};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::sync::{Arc, Mutex as StdMutex};
use std::time::{Duration, Instant};
use tokio::io::AsyncReadExt;
use tokio::sync::Mutex;

#[derive(Debug, Clone)]
struct DocMetaSnapshot {
    uri: String,
    rel_path: String,
    cold_import_ms: u64,
    hit_count: u64,
    last_used_ms: u64,
    is_primary: bool,
}

type PendingWatchedChanges = (bool, BTreeSet<String>, Vec<(RelPath, u32)>);

/// Async persistent Lean 4 LSP child process session.
pub struct LeanLspSession {
    pub(super) cfg: LspSessionConfig,
    pub(super) workspace_canon: PathBuf,
    allowed_ro_roots: Vec<PathBuf>,
    pub(super) io_lock: Mutex<SessionInner>,
    pub(super) stderr_ring: Arc<StdMutex<StderrRing>>,
    doc_meta_cache: StdMutex<Vec<DocMetaSnapshot>>,
    pending_watched: StdMutex<PendingWatchedChanges>,
    pid_atomic: AtomicU32,
    pub(super) alive_atomic: AtomicBool,
    pub(super) needs_recycle: AtomicBool,
}

impl LeanLspSession {
    pub fn new(cfg: LspSessionConfig) -> Self {
        let workspace_canon =
            fs::canonicalize(&cfg.workspace_dir).unwrap_or_else(|_| cfg.workspace_dir.clone());
        let allowed_ro_roots: Vec<PathBuf> = cfg
            .mount_plan
            .mounts
            .iter()
            .filter(|m| m.access == Access::ReadOnly)
            .map(|m| {
                let p = PathBuf::from(&m.host_path);
                fs::canonicalize(&p).unwrap_or(p)
            })
            .collect();
        Self {
            cfg,
            workspace_canon,
            allowed_ro_roots,
            io_lock: Mutex::new(SessionInner::new()),
            stderr_ring: Arc::new(StdMutex::new(StderrRing::default())),
            doc_meta_cache: StdMutex::new(Vec::new()),
            pending_watched: StdMutex::new((false, BTreeSet::new(), Vec::new())),
            pid_atomic: AtomicU32::new(0),
            alive_atomic: AtomicBool::new(false),
            needs_recycle: AtomicBool::new(false),
        }
    }

    pub fn project_name(&self) -> &str {
        &self.cfg.project_name
    }

    fn sync_doc_meta_cache(&self, inner: &SessionInner) {
        let mut snaps = Vec::with_capacity(inner.open_files.len());
        for (uri, doc) in &inner.open_files {
            snaps.push(DocMetaSnapshot {
                uri: uri.clone(),
                rel_path: doc.rel_path.clone(),
                cold_import_ms: doc.cold_import_ms,
                hit_count: doc.hit_count,
                last_used_ms: doc.last_used_ms,
                is_primary: doc.is_primary,
            });
        }
        *self
            .doc_meta_cache
            .lock()
            .unwrap_or_else(|e| e.into_inner()) = snaps;
    }

    /// Lock-free snapshot of currently open documents including their `file://` URI:
    /// `(uri, rel_path, cold_import_ms, hit_count, last_used_ms, is_primary)`.
    pub fn cached_open_doc_snapshots(&self) -> Vec<(String, String, u64, u64, u64, bool)> {
        self.doc_meta_cache
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .iter()
            .map(|s| {
                (
                    s.uri.clone(),
                    s.rel_path.clone(),
                    s.cold_import_ms,
                    s.hit_count,
                    s.last_used_ms,
                    s.is_primary,
                )
            })
            .collect()
    }

    /// Snapshot of currently open documents:
    /// `(rel_path, cold_import_ms, hit_count, last_used_ms, is_primary)`.
    pub async fn open_doc_snapshots(&self) -> Vec<(String, u64, u64, u64, bool)> {
        self.doc_meta_cache
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .iter()
            .map(|s| {
                (
                    s.rel_path.clone(),
                    s.cold_import_ms,
                    s.hit_count,
                    s.last_used_ms,
                    s.is_primary,
                )
            })
            .collect()
    }

    /// Enqueue watched-file invalidations without acquiring `io_lock` (e.g. when the session
    /// is busy during `notify_if_warm`). Drained at the top of `ensure_open_locked`.
    pub fn enqueue_watched_files(&self, changes: &[(RelPath, u32)], close_open_files: bool) {
        let mut pending = self
            .pending_watched
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        pending.0 |= close_open_files;
        pending.2.extend(changes.iter().cloned());
    }

    /// Enqueue selective `didClose` document relpaths without acquiring `io_lock`.
    pub fn enqueue_close_docs(&self, rel_paths: &BTreeSet<String>) {
        if rel_paths.is_empty() {
            return;
        }
        let mut pending = self
            .pending_watched
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        pending.1.extend(rel_paths.iter().cloned());
    }

    pub const fn session_gen(&self) -> SessionGen {
        self.cfg.session_gen
    }

    pub fn pid(&self) -> Option<u32> {
        let p = self.pid_atomic.load(Ordering::Acquire);
        (p != 0).then_some(p)
    }

    pub fn is_alive(&self) -> bool {
        self.alive_atomic.load(Ordering::Acquire)
    }

    pub fn needs_recycle(&self) -> bool {
        self.needs_recycle.load(Ordering::Acquire)
    }

    pub fn mark_needs_recycle(&self) {
        self.needs_recycle.store(true, Ordering::Release);
    }

    fn default_server_argv(&self) -> Vec<String> {
        let mut server_args = vec![
            "-j".to_owned(),
            self.cfg.lean_threads.max(1).to_string(),
            "-Dweak.server.reportDelayMs=0".to_owned(),
        ];
        if let Some(mb) = self.cfg.max_memory_mb {
            server_args.push("-M".to_owned());
            server_args.push(mb.to_string());
        }
        if let Some(hb) = self.cfg.max_heartbeats {
            server_args.push(format!("-Dweak.maxHeartbeats={hb}"));
        }

        if let Some(ref shims_dir) = self.cfg.shims_dir
            && let Ok((real_lake, serve_old)) =
                ensure_lake_old_shims(shims_dir, &self.cfg.toolchain_dir)
        {
            let mut argv = vec![
                real_lake.to_string_lossy().into_owned(),
                "--old".to_owned(),
                "env".to_owned(),
                serve_old.to_string_lossy().into_owned(),
            ];
            argv.extend(server_args);
            return argv;
        }

        let lake_cand = self.cfg.toolchain_dir.join("bin").join("lake");
        let lake_exe = if lake_cand.is_file() {
            lake_cand.to_string_lossy().into_owned()
        } else {
            "lake".to_owned()
        };
        let mut argv = vec![
            lake_exe,
            "--old".to_owned(),
            "serve".to_owned(),
            "--".to_owned(),
        ];
        argv.extend(server_args);
        argv
    }

    pub(super) fn stderr_snippet(&self) -> String {
        self.stderr_ring
            .lock()
            .map(|r| r.tail_snippet(1000))
            .unwrap_or_default()
    }

    fn uri_for_relpath(&self, rel: &RelPath) -> String {
        let full = self.workspace_canon.join(rel.as_str());
        path_to_file_uri(&full)
    }

    pub(super) fn relpath_from_uri(&self, inner: &SessionInner, uri: &str) -> String {
        if let Some(doc) = inner.open_files.get(uri) {
            return doc.rel_path.clone();
        }
        if let Some(p) = file_uri_to_path(uri)
            && let Ok(rel) = p.strip_prefix(&self.workspace_canon)
        {
            return rel.to_string_lossy().replace('\\', "/");
        }
        uri.to_owned()
    }

    pub async fn start(&self) -> Result<(), ApiError> {
        let mut inner = self.io_lock.lock().await;
        self.start_locked(&mut inner, None).await
    }

    async fn start_locked(
        &self,
        inner: &mut SessionInner,
        skip_on_close_rel: Option<&str>,
    ) -> Result<(), ApiError> {
        if inner.started
            && !inner.inflight_dirty
            && inner
                .child
                .as_mut()
                .is_some_and(|c| c.try_wait().ok().flatten().is_none())
        {
            return Ok(());
        }
        self.cleanup_locked(inner, true, skip_on_close_rel).await;
        if let Ok(mut ring) = self.stderr_ring.lock() {
            ring.buf.clear();
            ring.truncated = false;
        }
        self.needs_recycle.store(false, Ordering::Release);
        inner.force_killed = false;
        inner.inflight_dirty = false;

        let argv = self
            .cfg
            .server_argv
            .clone()
            .unwrap_or_else(|| self.default_server_argv());
        let mut extra_env = BTreeMap::new();
        extra_env.insert(
            "LEAN_NUM_THREADS".to_owned(),
            self.cfg.lean_threads.max(1).to_string(),
        );

        let mut child = self
            .cfg
            .sandbox
            .spawn(
                &self.cfg.mount_plan,
                &self.cfg.toolchain_dir,
                &argv,
                &extra_env,
                true,
            )
            .map_err(|e| {
                ApiError::server_error(
                    503,
                    "lsp_spawn_failed",
                    true,
                    format!("failed to spawn Lean LSP process: {e}"),
                )
            })?;

        let pid = child.id().unwrap_or(0);
        self.pid_atomic.store(pid, Ordering::Release);
        let stdin = child.stdin.take();
        let stdout = child.stdout.take();
        let stderr = child.stderr.take();
        let ring_clone = Arc::clone(&self.stderr_ring);
        let stderr_task = stderr.map(|mut err_pipe| {
            tokio::spawn(async move {
                let mut buf = vec![0u8; 4096];
                while let Ok(n) = err_pipe.read(&mut buf).await {
                    if n == 0 {
                        break;
                    }
                    if let Ok(mut r) = ring_clone.lock() {
                        r.push_slice(&buf[..n]);
                    }
                }
            })
        });

        inner.child = Some(child);
        inner.stdin = stdin;
        inner.stdout = stdout;
        inner.stderr_task = stderr_task;

        let mut init_opts = json!({
            "editDelay": 0,
            "hasWidgets": false,
        });
        if !self.cfg.dependency_build_mode.is_empty()
            && let Some(obj) = init_opts.as_object_mut()
        {
            obj.insert(
                "dependencyBuildMode".to_owned(),
                json!(self.cfg.dependency_build_mode),
            );
        }
        let init_params = json!({
            "processId": std::process::id(),
            "rootUri": path_to_file_uri(&self.workspace_canon),
            "capabilities": {
                "textDocument": {
                    "publishDiagnostics": { "relatedInformation": true }
                },
                "workspace": {
                    "didChangeWatchedFiles": { "dynamicRegistration": false }
                }
            },
            "initializationOptions": init_opts,
        });

        let deadline = Instant::now() + self.cfg.init_timeout;
        if let Err(e) = self
            .send_request_locked(inner, "initialize", Some(init_params), deadline, None)
            .await
        {
            self.cleanup_locked(inner, true, skip_on_close_rel).await;
            return Err(e);
        }
        if let Err(e) = self
            .send_notification_locked(inner, "initialized", Some(json!({})))
            .await
        {
            self.cleanup_locked(inner, true, skip_on_close_rel).await;
            return Err(e);
        }

        inner.started = true;
        self.alive_atomic.store(true, Ordering::Release);
        Ok(())
    }

    /// Immediately kill the child process group without waiting on `io_lock`.
    pub fn force_kill(&self) {
        self.needs_recycle.store(true, Ordering::Release);
        self.alive_atomic.store(false, Ordering::Release);
        let pid = self.pid_atomic.swap(0, Ordering::AcqRel);
        if pid != 0 {
            kill_process_group(pid, Duration::ZERO);
        }
    }

    /// Immediately kill the child process group (skipping the 2s LSP shutdown handshake) and
    /// run `cleanup_locked` so `on_close` ephemeral file/trie callbacks execute and the child
    /// process is reaped immediately.
    pub async fn force_close(&self) {
        self.force_kill();
        let mut inner = self.io_lock.lock().await;
        self.cleanup_locked(&mut inner, true, None).await;
    }

    pub async fn close(&self) {
        let mut inner = self.io_lock.lock().await;
        if inner.started && !inner.inflight_dirty {
            let deadline = Instant::now() + Duration::from_secs(2);
            let _ = self
                .send_request_locked(&mut inner, "shutdown", None, deadline, None)
                .await;
            let _ = self
                .send_notification_locked(&mut inner, "exit", None)
                .await;
        }
        self.cleanup_locked(&mut inner, false, None).await;
    }

    async fn cleanup_locked(
        &self,
        inner: &mut SessionInner,
        force: bool,
        skip_on_close_rel: Option<&str>,
    ) {
        let closed_paths: Vec<String> = inner
            .open_files
            .values()
            .map(|d| d.rel_path.clone())
            .collect();
        inner.open_files.clear();
        inner.open_order.clear();
        inner.setup_failed_uris.clear();
        self.sync_doc_meta_cache(inner);
        inner.read_buf.clear();
        inner.started = false;
        inner.stdin = None;
        inner.stdout = None;
        self.alive_atomic.store(false, Ordering::Release);
        self.pid_atomic.store(0, Ordering::Release);

        if let Some(mut child) = inner.child.take() {
            terminate_tokio_child(
                &mut child,
                if force {
                    Duration::ZERO
                } else {
                    Duration::from_secs(1)
                },
            )
            .await;
        }
        if let Some(task) = inner.stderr_task.take() {
            task.abort();
        }
        if let Some(ref cb) = self.cfg.on_close {
            for rel in closed_paths {
                if skip_on_close_rel.is_some_and(|skip| skip == rel) {
                    continue;
                }
                cb(self.cfg.session_gen, rel);
            }
        }
    }

    async fn close_uri_inner(&self, inner: &mut SessionInner, uri: &str, invoke_cb: bool) -> bool {
        inner.open_order.retain(|u| u != uri);
        inner.setup_failed_uris.remove(uri);
        let Some(doc) = inner.open_files.remove(uri) else {
            return false;
        };
        if doc.is_primary
            && let Some(mru_uri) = inner.open_order.back().cloned()
            && let Some(mru_doc) = inner.open_files.get_mut(&mru_uri)
        {
            mru_doc.is_primary = true;
        }
        self.sync_doc_meta_cache(inner);
        if inner.started && !inner.inflight_dirty {
            let _ = self
                .send_notification_locked(
                    inner,
                    "textDocument/didClose",
                    Some(json!({ "textDocument": { "uri": uri } })),
                )
                .await;
        }
        if invoke_cb && let Some(ref cb) = self.cfg.on_close {
            cb(self.cfg.session_gen, doc.rel_path);
        }
        true
    }

    pub(super) async fn close_uri_locked(&self, inner: &mut SessionInner, uri: &str) -> bool {
        self.close_uri_inner(inner, uri, true).await
    }

    /// Close `uri` in the LSP session without invoking `on_close` (used before immediate reopen/retry
    /// so ephemeral slot files on disk are never unlinked out from under the active request).
    async fn close_uri_lsp_only_locked(&self, inner: &mut SessionInner, uri: &str) -> bool {
        self.close_uri_inner(inner, uri, false).await
    }

    async fn open_or_update_locked(
        &self,
        inner: &mut SessionInner,
        rel: &RelPath,
    ) -> Result<String, ApiError> {
        let readable_path =
            resolve_readable_within_roots(&self.workspace_canon, rel, &self.allowed_ro_roots)?;
        let raw = fs::read(&readable_path).map_err(|e| {
            ApiError::not_found(
                "file_not_found",
                format!("cannot read {}: {e}", rel.as_str()),
            )
        })?;
        let digest = sha256_hex(&raw);
        let text = String::from_utf8_lossy(&raw).into_owned();
        let uri = path_to_file_uri(&self.workspace_canon.join(rel.as_str()));
        let now = monotonic_ms();

        // Force fresh didClose + didOpen if previous check saw a Lake setup failure.
        // Use LSP-only close so we never unlink the ephemeral file we are about to reopen.
        if inner.setup_failed_uris.contains(&uri) {
            self.close_uri_lsp_only_locked(inner, &uri).await;
        }

        if inner.open_files.contains_key(&uri) {
            for (u, d) in &mut inner.open_files {
                d.is_primary = u == &uri;
            }
            let changed_payload = {
                let doc = inner.open_files.get_mut(&uri).expect("verified present");
                doc.last_used_ms = now;
                doc.hit_count = doc.hit_count.saturating_add(1);
                if doc.sha256 != digest {
                    let change = compute_incremental_change(&doc.text, &text);
                    doc.version += 1;
                    doc.text = text;
                    doc.sha256 = digest;
                    doc.diagnostics.clear();
                    doc.elaborated = false;
                    doc.fatal_error = false;
                    Some((doc.version, change))
                } else {
                    None
                }
            };
            inner.touch_order(&uri);
            self.sync_doc_meta_cache(inner);
            if let Some((ver, change)) = changed_payload {
                self.send_notification_locked(
                    inner,
                    "textDocument/didChange",
                    Some(json!({
                        "textDocument": { "uri": uri, "version": ver },
                        "contentChanges": [change],
                    })),
                )
                .await?;
            }
            return Ok(uri);
        }

        while inner.open_files.len() >= self.cfg.max_open_files.max(1) {
            let Some(victim) = inner.open_order.front().cloned() else {
                break;
            };
            self.close_uri_locked(inner, &victim).await;
        }

        for d in inner.open_files.values_mut() {
            d.is_primary = false;
        }
        let doc = OpenDoc {
            rel_path: rel.as_str().to_owned(),
            version: 1,
            text: text.clone(),
            sha256: digest,
            diagnostics: Vec::new(),
            elaborated: false,
            fatal_error: false,
            last_used_ms: now,
            cold_import_ms: 0,
            hit_count: 1,
            is_primary: true,
        };
        inner.open_files.insert(uri.clone(), doc);
        inner.touch_order(&uri);
        self.sync_doc_meta_cache(inner);

        let mut did_open = json!({
            "textDocument": {
                "uri": uri,
                "languageId": "lean4",
                "version": 1,
                "text": text,
            }
        });
        if !self.cfg.dependency_build_mode.is_empty()
            && let Some(obj) = did_open.as_object_mut()
        {
            obj.insert(
                "dependencyBuildMode".to_owned(),
                json!(self.cfg.dependency_build_mode),
            );
        }
        self.send_notification_locked(inner, "textDocument/didOpen", Some(did_open))
            .await?;
        Ok(uri)
    }

    pub(super) async fn ensure_open_locked(
        &self,
        inner: &mut SessionInner,
        rel: &RelPath,
        deadline: Instant,
    ) -> Result<(String, bool), ApiError> {
        let active_rel = Some(rel.as_str());
        // Always delegate liveness/dirty/try_wait check to `start_locked`, which has a fast-path
        // no-op when the child is already running cleanly and preserves `active_rel` on restart.
        self.start_locked(inner, active_rel).await?;
        // P0-5: Drain any watched-file invalidations queued while the session was busy!
        self.drain_pending_watched_locked(inner, active_rel).await;
        for attempt in 0..2 {
            let uri = match self.open_or_update_locked(inner, rel).await {
                Ok(u) => u,
                Err(e)
                    if e.code == "lsp_write_error"
                        && !inner.force_killed
                        && attempt == 0
                        && Instant::now() < deadline =>
                {
                    self.cleanup_locked(inner, true, active_rel).await;
                    self.start_locked(inner, active_rel).await?;
                    continue;
                }
                Err(e) => return Err(e),
            };
            let (already_elab, ver) = {
                let doc = inner.open_files.get(&uri).expect("just inserted");
                (doc.elaborated, doc.version)
            };
            if already_elab {
                return Ok((uri, false));
            }
            let elab_start = Instant::now();
            match self
                .send_request_locked(
                    inner,
                    "textDocument/waitForDiagnostics",
                    Some(json!({ "uri": uri, "version": ver })),
                    deadline,
                    Some(&uri),
                )
                .await
            {
                Ok(_) => {
                    let elab_ms = elab_start
                        .elapsed()
                        .as_millis()
                        .min(u64::MAX as u128)
                        .max(1) as u64;
                    let (is_fatal, is_worker_crash, diag_summary) = match inner.open_files.get(&uri)
                    {
                        Some(doc) if doc.fatal_error => {
                            let has_err = doc
                                .diagnostics
                                .iter()
                                .any(|d| d.severity == DiagnosticSeverity::Error);
                            let crash_diag = doc
                                .diagnostics
                                .iter()
                                .any(|d| is_worker_crash_diagnostic(&d.message));
                            let summary = doc
                                .diagnostics
                                .iter()
                                .take(3)
                                .map(|d| d.message.trim())
                                .filter(|m| !m.is_empty())
                                .collect::<Vec<_>>()
                                .join("; ");
                            (true, !has_err || crash_diag, summary)
                        }
                        _ => (false, false, String::new()),
                    };
                    if is_fatal {
                        inner.setup_failed_uris.insert(uri.clone());
                        if is_worker_crash {
                            if attempt == 1 {
                                self.close_uri_locked(inner, &uri).await;
                                self.needs_recycle.store(true, Ordering::Release);
                                let stderr = self.stderr_snippet();
                                let mut detail = format!(
                                    "Lean worker fatal error persisted after reopen: {}",
                                    rel.as_str()
                                );
                                if !diag_summary.is_empty() {
                                    detail.push_str(&format!(" | diagnostics: {diag_summary}"));
                                }
                                if !stderr.is_empty() {
                                    detail.push_str(&format!(" | stderr: {stderr}"));
                                }
                                return Err(ApiError::server_error(
                                    503,
                                    "lsp_fatal_file_progress",
                                    true,
                                    detail,
                                ));
                            }
                            self.close_uri_lsp_only_locked(inner, &uri).await;
                            continue;
                        }
                        // Deterministic Lean header/import/setup diagnostic: return diagnostics
                        // cleanly (`200 { ok: false }`) and force reopen on the next check.
                        if let Some(doc) = inner.open_files.get_mut(&uri) {
                            doc.elaborated = false;
                            doc.last_used_ms = monotonic_ms();
                            if doc.cold_import_ms == 0 {
                                doc.cold_import_ms = elab_ms;
                            }
                        }
                        self.sync_doc_meta_cache(inner);
                        return Ok((uri, attempt > 0));
                    }
                    if let Some(doc) = inner.open_files.get_mut(&uri) {
                        doc.elaborated = true;
                        doc.last_used_ms = monotonic_ms();
                        if doc.cold_import_ms == 0 {
                            doc.cold_import_ms = elab_ms;
                        }
                    }
                    self.sync_doc_meta_cache(inner);
                    return Ok((uri, attempt > 0));
                }
                Err(e)
                    if e.code != "lsp_protocol_error"
                        && e.code != "lsp_timeout"
                        && !inner.force_killed
                        && attempt == 0
                        && Instant::now() < deadline =>
                {
                    self.cleanup_locked(inner, true, active_rel).await;
                    self.start_locked(inner, active_rel).await?;
                }
                Err(e) => return Err(e),
            }
        }
        Err(ApiError::server_error(
            503,
            "lsp_error",
            true,
            "failed to elaborate file after retry",
        ))
    }

    pub async fn close_file(&self, rel_path: &RelPath) -> bool {
        let uri = self.uri_for_relpath(rel_path);
        let mut inner = self.io_lock.lock().await;
        self.close_uri_locked(&mut inner, &uri).await
    }

    /// Close a single open document by relative path or `file://` URI, sending
    /// `textDocument/didClose` (terminating that document's `lean --worker` child immediately
    /// while keeping the Watchdog process alive).
    pub async fn close_doc(&self, rel_path: &str) -> bool {
        let mut inner = self.io_lock.lock().await;
        self.close_doc_inner(&mut inner, rel_path, true).await
    }

    async fn close_doc_inner(
        &self,
        inner: &mut SessionInner,
        rel_or_uri: &str,
        invoke_cb: bool,
    ) -> bool {
        let uri = if rel_or_uri.starts_with("file://") {
            Some(rel_or_uri.to_owned())
        } else if let Ok(rp) = RelPath::parse(rel_or_uri) {
            Some(self.uri_for_relpath(&rp))
        } else {
            inner
                .open_files
                .iter()
                .find(|(_, d)| d.rel_path == rel_or_uri)
                .map(|(u, _)| u.clone())
        };
        let Some(u) = uri else {
            return false;
        };
        self.close_uri_inner(inner, &u, invoke_cb).await
    }

    pub async fn close_idle_files(&self, max_idle_ms: u64) -> usize {
        let now = monotonic_ms();
        let mut inner = self.io_lock.lock().await;
        let stale: Vec<String> = inner
            .open_files
            .iter()
            .filter(|(_, d)| now.saturating_sub(d.last_used_ms) >= max_idle_ms)
            .map(|(u, _)| u.clone())
            .collect();
        let mut closed = 0;
        for u in stale {
            if self.close_uri_locked(&mut inner, &u).await {
                closed += 1;
            }
        }
        closed
    }

    pub async fn close_all_files(&self) -> usize {
        let mut inner = self.io_lock.lock().await;
        let uris: Vec<String> = inner.open_files.keys().cloned().collect();
        let mut closed = 0;
        for u in uris {
            if self.close_uri_locked(&mut inner, &u).await {
                closed += 1;
            }
        }
        closed
    }

    pub async fn has_open_file(&self, rel_path: &RelPath) -> bool {
        let uri = self.uri_for_relpath(rel_path);
        let inner = self.io_lock.lock().await;
        inner.open_files.contains_key(&uri)
    }

    async fn drain_pending_watched_locked(
        &self,
        inner: &mut SessionInner,
        skip_on_close_rel: Option<&str>,
    ) {
        let (close_open_files, close_docs, changes) = {
            let mut pending = self
                .pending_watched
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let close = pending.0;
            pending.0 = false;
            let docs = std::mem::take(&mut pending.1);
            let list = std::mem::take(&mut pending.2);
            (close, docs, list)
        };
        if !close_open_files && !close_docs.is_empty() && inner.started && !inner.inflight_dirty {
            for rel in &close_docs {
                let skip = skip_on_close_rel.is_some_and(|s| s == rel.as_str());
                self.close_doc_inner(inner, rel, !skip).await;
            }
        }
        if close_open_files || !changes.is_empty() {
            self.apply_watched_files_locked(inner, &changes, close_open_files, skip_on_close_rel)
                .await;
        }
    }

    async fn apply_watched_files_locked(
        &self,
        inner: &mut SessionInner,
        changes: &[(RelPath, u32)],
        close_open_files: bool,
        skip_on_close_rel: Option<&str>,
    ) {
        if !inner.started || inner.inflight_dirty {
            return;
        }
        if close_open_files {
            let uris: Vec<String> = inner.open_files.keys().cloned().collect();
            for u in uris {
                let skip = skip_on_close_rel
                    .is_some_and(|s| inner.open_files.get(&u).is_some_and(|d| d.rel_path == s));
                self.close_uri_inner(inner, &u, !skip).await;
            }
        }
        let lsp_changes: Vec<Value> = changes
            .iter()
            .map(|(p, t)| json!({ "uri": self.uri_for_relpath(p), "type": t }))
            .collect();
        if !close_open_files && !lsp_changes.is_empty() {
            for (p, t) in changes {
                if *t == WATCHED_FILE_DELETED {
                    let uri = self.uri_for_relpath(p);
                    let skip = skip_on_close_rel.is_some_and(|s| s == p.as_str());
                    self.close_uri_inner(inner, &uri, !skip).await;
                }
            }
            for doc in inner.open_files.values_mut() {
                doc.elaborated = false;
            }
        }
        if !lsp_changes.is_empty() {
            let _ = self
                .send_notification_locked(
                    inner,
                    "workspace/didChangeWatchedFiles",
                    Some(json!({ "changes": lsp_changes })),
                )
                .await;
        }
    }

    pub async fn notify_watched_files(&self, changes: &[(RelPath, u32)], close_open_files: bool) {
        let mut inner = self.io_lock.lock().await;
        self.drain_pending_watched_locked(&mut inner, None).await;
        self.apply_watched_files_locked(&mut inner, changes, close_open_files, None)
            .await;
    }
}

fn posix_shell_single_quote(raw: &str) -> String {
    format!("'{}'", raw.replace('\'', "'\\''"))
}

fn write_exec_shim_atomic(path: &Path, content: &str) -> std::io::Result<()> {
    if let Ok(existing) = fs::read_to_string(path)
        && existing == content
    {
        return Ok(());
    }
    let parent = path
        .parent()
        .ok_or_else(|| std::io::Error::other("shim path missing parent"))?;
    fs::create_dir_all(parent)?;
    let tmp = parent.join(format!(
        ".{}.{}.tmp",
        path.file_name().and_then(|s| s.to_str()).unwrap_or("shim"),
        uuid::Uuid::new_v4().simple()
    ));
    fs::write(&tmp, content)?;
    fs::set_permissions(&tmp, fs::Permissions::from_mode(0o555))?;
    if let Err(e) = fs::rename(&tmp, path) {
        let _ = fs::remove_file(&tmp);
        return Err(e);
    }
    Ok(())
}

/// Materialize immutable `0555` `lake-old` and `serve-old` shims under `shims_dir/<tag>/`
/// so `lean --server` propagates `--old` when its `FileWorker` invokes `"$LAKE" setup-file`.
///
/// Upstream `lake --old serve` drops `--old` when spawning `lean --server` (`Lake/CLI/Serve.lean`),
/// causing `lake setup-file` to reject cache-restored / `--old`-built `.olean` artifacts on
/// read-only `.lake/packages` trees. Launching `lake --old env <serve-old> ...` preserves the
/// exact `ws.augmentedEnvVars` while overriding `LAKE` to `<lake-old>` before `exec`ing `lean --server`.
pub(super) fn ensure_lake_old_shims(
    shims_dir: &Path,
    toolchain_dir: &Path,
) -> std::io::Result<(PathBuf, PathBuf)> {
    let tc_canon = fs::canonicalize(toolchain_dir)?;
    let real_lake = tc_canon.join("bin").join("lake");
    let real_lean = tc_canon.join("bin").join("lean");
    if !real_lake.is_file() || !real_lean.is_file() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::NotFound,
            "toolchain missing bin/lake or bin/lean",
        ));
    }
    let hash = sha256_hex(tc_canon.to_string_lossy().as_bytes());
    let tag = &hash.as_str()[..16];
    let dir = shims_dir.join(tag);
    fs::create_dir_all(&dir)?;
    let dir_canon = fs::canonicalize(&dir)?;
    let lake_old = dir_canon.join("lake-old");
    let serve_old = dir_canon.join("serve-old");

    let lake_script = format!(
        "#!/bin/sh\nexec {} --old \"$@\"\n",
        posix_shell_single_quote(&real_lake.to_string_lossy())
    );
    write_exec_shim_atomic(&lake_old, &lake_script)?;

    let serve_script = format!(
        "#!/bin/sh\nexport LAKE={}\nexec {} --server \"$@\"\n",
        posix_shell_single_quote(&lake_old.to_string_lossy()),
        posix_shell_single_quote(&real_lean.to_string_lossy())
    );
    write_exec_shim_atomic(&serve_old, &serve_script)?;

    Ok((real_lake, serve_old))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;

    #[test]
    fn lake_old_shims_propagate_old_flag_and_lake_env() {
        let tmp = tempfile::tempdir().unwrap();
        let tc = tmp.path().join("tc 'with' spaces");
        let bin = tc.join("bin");
        fs::create_dir_all(&bin).unwrap();
        let fake_lake = bin.join("lake");
        let fake_lean = bin.join("lean");
        fs::write(&fake_lake, "#!/bin/sh\nprintf 'LAKE_ARGV:%s\\n' \"$*\"\n").unwrap();
        fs::write(
            &fake_lean,
            "#!/bin/sh\nprintf 'LEAN_ARGV:%s\\n' \"$*\"\nexec \"$LAKE\" setup-file Foo.lean - --no-build\n",
        )
        .unwrap();
        fs::set_permissions(&fake_lake, fs::Permissions::from_mode(0o755)).unwrap();
        fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o755)).unwrap();

        let shims = tmp.path().join("shims");
        let (real_lake, serve_old) = ensure_lake_old_shims(&shims, &tc).unwrap();
        assert_eq!(real_lake, fs::canonicalize(&fake_lake).unwrap());
        assert_eq!(
            fs::metadata(&serve_old).unwrap().permissions().mode() & 0o777,
            0o555
        );

        let out = Command::new(&serve_old)
            .args(["-j", "2", "-Dweak.server.reportDelayMs=0"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("LEAN_ARGV:--server -j 2 -Dweak.server.reportDelayMs=0"),
            "unexpected lean argv: {stdout}"
        );
        assert!(
            stdout.contains("LAKE_ARGV:--old setup-file Foo.lean - --no-build"),
            "LAKE shim must inject --old before setup-file: {stdout}"
        );
    }
}
