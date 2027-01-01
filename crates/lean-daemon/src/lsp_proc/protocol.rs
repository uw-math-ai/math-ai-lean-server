//! JSON-RPC `Content-Length` framing, URI encoding/decoding, notification dispatch, and request loop.

use super::session::LeanLspSession;
use super::types::SessionInner;
use lean_kernel::lsp_diff::{is_setup_failure_diagnostic, normalize_lsp_diagnostic};
use lean_kernel::types::{ApiError, Blame, LspDiagnostic};
use percent_encoding::{AsciiSet, CONTROLS, percent_decode_str, utf8_percent_encode};
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;
use tokio::io::{AsyncReadExt, AsyncWriteExt};

pub const MAX_LSP_CONTENT_LENGTH: usize = 64 * 1024 * 1024;
const MAX_LSP_HEADER_BYTES: usize = 64 * 1024;

const PATH_ENCODE_SET: &AsciiSet = &CONTROLS
    .add(b' ')
    .add(b'"')
    .add(b'#')
    .add(b'%')
    .add(b'<')
    .add(b'>')
    .add(b'?')
    .add(b'`')
    .add(b'{')
    .add(b'}');

pub fn path_to_file_uri(path: &Path) -> String {
    let raw = path.to_string_lossy();
    let encoded: String = utf8_percent_encode(&raw, PATH_ENCODE_SET).collect();
    format!("file://{encoded}")
}

pub fn file_uri_to_path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    let path_part = if let Some(after_host) = rest.strip_prefix("localhost/") {
        format!("/{after_host}")
    } else if rest.starts_with('/') {
        rest.to_owned()
    } else {
        return None;
    };
    let decoded = percent_decode_str(&path_part).decode_utf8().ok()?;
    if decoded.contains('\0') {
        return None;
    }
    Some(PathBuf::from(decoded.into_owned()))
}

impl LeanLspSession {
    pub(super) async fn write_message_locked(
        &self,
        inner: &mut SessionInner,
        payload: &Value,
    ) -> Result<(), ApiError> {
        let body = serde_json::to_vec(payload)
            .map_err(|e| ApiError::server_error(500, "lsp_encode_error", false, format!("{e}")))?;
        let header = format!("Content-Length: {}\r\n\r\n", body.len());
        let Some(stdin) = inner.stdin.as_mut() else {
            self.needs_recycle.store(true, Ordering::Release);
            self.alive_atomic.store(false, Ordering::Release);
            return Err(ApiError::server_error(
                503,
                "lsp_not_running",
                true,
                format!("LSP process is not running: {}", self.stderr_snippet()),
            ));
        };
        if let Err(e) = stdin.write_all(header.as_bytes()).await {
            self.needs_recycle.store(true, Ordering::Release);
            self.alive_atomic.store(false, Ordering::Release);
            return Err(ApiError::server_error(
                503,
                "lsp_write_error",
                true,
                format!("failed writing to LSP stdin: {e}"),
            ));
        }
        if let Err(e) = stdin.write_all(&body).await {
            self.needs_recycle.store(true, Ordering::Release);
            self.alive_atomic.store(false, Ordering::Release);
            return Err(ApiError::server_error(
                503,
                "lsp_write_error",
                true,
                format!("failed writing body to LSP stdin: {e}"),
            ));
        }
        if let Err(e) = stdin.flush().await {
            self.needs_recycle.store(true, Ordering::Release);
            self.alive_atomic.store(false, Ordering::Release);
            return Err(ApiError::server_error(
                503,
                "lsp_write_error",
                true,
                format!("failed flushing LSP stdin: {e}"),
            ));
        }
        Ok(())
    }

    pub(super) async fn send_notification_locked(
        &self,
        inner: &mut SessionInner,
        method: &str,
        params: Option<Value>,
    ) -> Result<(), ApiError> {
        let mut msg = json!({ "jsonrpc": "2.0", "method": method });
        if let Some(p) = params
            && let Some(obj) = msg.as_object_mut()
        {
            obj.insert("params".to_owned(), p);
        }
        self.write_message_locked(inner, &msg).await
    }

    fn try_parse_message_locked(
        &self,
        inner: &mut SessionInner,
    ) -> Result<Option<Value>, ApiError> {
        let Some(sep_idx) = inner.read_buf.windows(4).position(|w| w == b"\r\n\r\n") else {
            if inner.read_buf.len() > MAX_LSP_HEADER_BYTES {
                self.needs_recycle.store(true, Ordering::Release);
                return Err(ApiError::new(
                    502,
                    "lsp_protocol_error",
                    Blame::Upstream,
                    false,
                    "LSP header section exceeds maximum size",
                ));
            }
            return Ok(None);
        };

        let header_bytes = &inner.read_buf[..sep_idx];
        let mut content_length: Option<usize> = None;
        for line in header_bytes.split(|&b| b == b'\n') {
            let line = line.strip_suffix(b"\r").unwrap_or(line);
            if let Some(colon) = line.iter().position(|&b| b == b':') {
                let key = String::from_utf8_lossy(&line[..colon])
                    .trim()
                    .to_ascii_lowercase();
                if key == "content-length" {
                    let val_s = String::from_utf8_lossy(&line[colon + 1..])
                        .trim()
                        .to_owned();
                    let parsed = val_s.parse::<usize>().map_err(|_| {
                        self.needs_recycle.store(true, Ordering::Release);
                        ApiError::new(
                            502,
                            "lsp_protocol_error",
                            Blame::Upstream,
                            false,
                            format!("invalid Content-Length header: {val_s:?}"),
                        )
                    })?;
                    content_length = Some(parsed);
                }
            }
        }

        let Some(cl) = content_length else {
            self.needs_recycle.store(true, Ordering::Release);
            return Err(ApiError::new(
                502,
                "lsp_protocol_error",
                Blame::Upstream,
                false,
                "missing Content-Length header in LSP frame",
            ));
        };
        if cl > MAX_LSP_CONTENT_LENGTH {
            self.needs_recycle.store(true, Ordering::Release);
            return Err(ApiError::new(
                502,
                "lsp_protocol_error",
                Blame::Upstream,
                false,
                format!("oversized LSP Content-Length: {cl}"),
            ));
        }

        let body_end = sep_idx + 4 + cl;
        if inner.read_buf.len() < body_end {
            return Ok(None);
        }

        let body = inner.read_buf[sep_idx + 4..body_end].to_vec();
        inner.read_buf.drain(..body_end);

        let parsed: Value = serde_json::from_slice(&body).map_err(|e| {
            self.needs_recycle.store(true, Ordering::Release);
            ApiError::new(
                502,
                "lsp_protocol_error",
                Blame::Upstream,
                false,
                format!("invalid JSON in LSP frame: {e}"),
            )
        })?;
        if !parsed.is_object() {
            self.needs_recycle.store(true, Ordering::Release);
            return Err(ApiError::new(
                502,
                "lsp_protocol_error",
                Blame::Upstream,
                false,
                "LSP payload must be a JSON object",
            ));
        }
        Ok(Some(parsed))
    }

    async fn read_message_locked(
        &self,
        inner: &mut SessionInner,
        deadline: Instant,
    ) -> Result<Value, ApiError> {
        let mut chunk = vec![0u8; 65536];
        loop {
            if let Some(msg) = self.try_parse_message_locked(inner)? {
                return Ok(msg);
            }
            let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
                return Err(ApiError::timeout(
                    "lsp_timeout",
                    "timed out waiting for Lean LSP response",
                ));
            };
            let Some(stdout) = inner.stdout.as_mut() else {
                self.needs_recycle.store(true, Ordering::Release);
                self.alive_atomic.store(false, Ordering::Release);
                return Err(ApiError::server_error(
                    503,
                    "lsp_not_running",
                    true,
                    "LSP process is not started",
                ));
            };
            match tokio::time::timeout(rem, stdout.read(&mut chunk)).await {
                Ok(Ok(0)) => {
                    self.needs_recycle.store(true, Ordering::Release);
                    self.alive_atomic.store(false, Ordering::Release);
                    let rc = inner
                        .child
                        .as_mut()
                        .and_then(|c| c.try_wait().ok().flatten())
                        .and_then(|s| s.code());
                    return Err(ApiError::server_error(
                        503,
                        "lsp_exited",
                        true,
                        format!(
                            "LSP server exited unexpectedly (rc={rc:?}): {}",
                            self.stderr_snippet()
                        ),
                    ));
                }
                Ok(Ok(n)) => {
                    inner.read_buf.extend_from_slice(&chunk[..n]);
                }
                Ok(Err(e)) => {
                    self.needs_recycle.store(true, Ordering::Release);
                    self.alive_atomic.store(false, Ordering::Release);
                    return Err(ApiError::server_error(
                        503,
                        "lsp_read_error",
                        true,
                        format!("LSP stdout read error: {e}"),
                    ));
                }
                Err(_) => {
                    return Err(ApiError::timeout(
                        "lsp_timeout",
                        "timed out waiting for Lean LSP response",
                    ));
                }
            }
        }
    }

    async fn handle_incoming_locked(&self, inner: &mut SessionInner, msg: &Value) {
        let Some(method) = msg.get("method").and_then(Value::as_str) else {
            return;
        };
        if let Some(id) = msg.get("id") {
            let reply = json!({ "jsonrpc": "2.0", "id": id, "result": Value::Null });
            let _ = self.write_message_locked(inner, &reply).await;
            return;
        }
        let params = msg.get("params").and_then(Value::as_object);
        match method {
            "textDocument/publishDiagnostics" => {
                if let Some(p) = params
                    && let Some(uri) = p.get("uri").and_then(Value::as_str)
                {
                    let rel = self.relpath_from_uri(inner, uri);
                    if let Some(doc) = inner.open_files.get_mut(uri) {
                        let ver_ok = p
                            .get("version")
                            .and_then(Value::as_u64)
                            .is_none_or(|v| v == doc.version);
                        if ver_ok {
                            let raw_diags = p
                                .get("diagnostics")
                                .and_then(Value::as_array)
                                .map(Vec::as_slice)
                                .unwrap_or(&[]);
                            let parsed: Vec<LspDiagnostic> = raw_diags
                                .iter()
                                .map(|d| normalize_lsp_diagnostic(&rel, d))
                                .collect();
                            let has_setup_fail = parsed
                                .iter()
                                .any(|d| is_setup_failure_diagnostic(&d.message));
                            doc.diagnostics = parsed;
                            if has_setup_fail {
                                inner.setup_failed_uris.insert(uri.to_owned());
                            } else if !doc.fatal_error {
                                inner.setup_failed_uris.remove(uri);
                            }
                        }
                    }
                }
            }
            "$/lean/fileProgress" => {
                if let Some(p) = params
                    && let Some(td) = p.get("textDocument").and_then(Value::as_object)
                    && let Some(uri) = td.get("uri").and_then(Value::as_str)
                    && let Some(doc) = inner.open_files.get_mut(uri)
                {
                    let ver_ok = td
                        .get("version")
                        .and_then(Value::as_u64)
                        .is_none_or(|v| v == doc.version);
                    if ver_ok
                        && let Some(proc_arr) = p.get("processing").and_then(Value::as_array)
                        && proc_arr
                            .iter()
                            .any(|item| item.get("kind").and_then(Value::as_i64) == Some(2))
                    {
                        // Record fatal progress and force reopen on the next check, but let
                        // `textDocument/waitForDiagnostics` complete so `publishDiagnostics`
                        // arrives and caller can distinguish header/import errors from worker crashes.
                        doc.fatal_error = true;
                        inner.setup_failed_uris.insert(uri.to_owned());
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) async fn send_request_locked(
        &self,
        inner: &mut SessionInner,
        method: &str,
        params: Option<Value>,
        deadline: Instant,
        doc_uri: Option<&str>,
    ) -> Result<Value, ApiError> {
        let req_id = inner.next_id;
        inner.next_id += 1;
        let mut payload = json!({
            "jsonrpc": "2.0",
            "id": req_id,
            "method": method,
        });
        if let Some(p) = params
            && let Some(obj) = payload.as_object_mut()
        {
            obj.insert("params".to_owned(), p);
        }

        // Guard against external future cancellation/drop mid-request so session is recycled cleanly.
        struct InflightGuard<'a> {
            needs_recycle: &'a AtomicBool,
            armed: bool,
        }
        impl Drop for InflightGuard<'_> {
            fn drop(&mut self) {
                if self.armed {
                    self.needs_recycle.store(true, Ordering::Release);
                }
            }
        }
        let mut drop_guard = InflightGuard {
            needs_recycle: &self.needs_recycle,
            armed: true,
        };

        inner.inflight_dirty = true;
        self.write_message_locked(inner, &payload).await?;

        let result = loop {
            match self.read_message_locked(inner, deadline).await {
                Ok(msg) => {
                    if msg.get("id").is_some() && msg.get("method").is_none() {
                        if msg.get("id").and_then(Value::as_u64) != Some(req_id) {
                            continue;
                        }
                        if let Some(err) = msg.get("error") {
                            let code = err.get("code").and_then(Value::as_i64).unwrap_or(-1);
                            let emsg = err
                                .get("message")
                                .and_then(Value::as_str)
                                .unwrap_or("unknown LSP error");
                            break Err(ApiError::server_error(
                                503,
                                "lsp_request_error",
                                true,
                                format!("LSP error for {method}: code={code} message={emsg}"),
                            ));
                        }
                        break Ok(msg.get("result").cloned().unwrap_or(Value::Null));
                    }
                    self.handle_incoming_locked(inner, &msg).await;
                }
                Err(e) => break Err(e),
            }
        };

        drop_guard.armed = false;
        inner.inflight_dirty = false;
        if let Err(ref e) = result
            && e.code == "lsp_timeout"
        {
            let _ = self
                .send_notification_locked(inner, "$/cancelRequest", Some(json!({ "id": req_id })))
                .await;
            if let Some(uri) = doc_uri {
                self.close_uri_locked(inner, uri).await;
            }
        }
        result
    }
}
