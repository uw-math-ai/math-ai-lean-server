//! Persistent Lean 4 LSP session lifecycle, UTF-16 prefix-preserving `didChange`,
//! JSON-RPC framing, `--old` Lake shims, and `check`/`goal` queries.

use crate::lean::{
    ApiError, Blame, DiagnosticSeverity, LspDiagnostic, OneBasedCol, OneBasedLine, RelPath,
    SessionGen, Sha256Hex, sha256_hex,
};
use crate::overlay::resolve_readable_within_roots;
use crate::sandbox::{Access, MountPlan, Sandbox, monotonic_ms, terminate_tokio_child};
use nix::sys::signal::{Signal, killpg};
use nix::unistd::Pid;
use percent_encoding::{AsciiSet, CONTROLS, percent_decode_str, utf8_percent_encode};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::sync::{Arc, Mutex as StdMutex};
use std::time::{Duration, Instant};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::process::{Child, ChildStdin, ChildStdout};
use tokio::sync::Mutex;

pub const WATCHED_FILE_CREATED: u32 = 1;
pub const WATCHED_FILE_CHANGED: u32 = 2;
pub const WATCHED_FILE_DELETED: u32 = 3;

const MAX_STDERR_RING_BYTES: usize = 512 * 1024;
const MAX_LSP_CONTENT_LENGTH: usize = 64 * 1024 * 1024;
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

pub type OnCloseCallback = Arc<dyn Fn(SessionGen, String) + Send + Sync>;

// ── UTF-16 incremental LSP diff & diagnostic normalization ──────────────────

pub fn utf16_len(s: &str) -> u32 {
    s.encode_utf16().count() as u32
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct LspPosition {
    pub line: u32,
    pub character: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct LspRange {
    pub start: LspPosition,
    pub end: LspPosition,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IncrementalChange {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub range: Option<LspRange>,
    pub text: String,
}

fn split_lsp_lines_keepends(s: &str) -> Vec<&str> {
    let bytes = s.as_bytes();
    let (mut lines, mut start, mut i) = (Vec::new(), 0usize, 0usize);
    while i < bytes.len() {
        match bytes[i] {
            b'\n' => {
                lines.push(&s[start..=i]);
                i += 1;
                start = i;
            }
            b'\r' => {
                let step = if i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
                    2
                } else {
                    1
                };
                lines.push(&s[start..i + step]);
                i += step;
                start = i;
            }
            _ => i += 1,
        }
    }
    if start < bytes.len() {
        lines.push(&s[start..]);
    }
    lines
}

fn strip_line_break(line: &str) -> &str {
    line.strip_suffix("\r\n")
        .or_else(|| line.strip_suffix('\n'))
        .or_else(|| line.strip_suffix('\r'))
        .unwrap_or(line)
}

// Note [UTF-16 incremental didChange]
//
// Lean 4's LSP Watchdog restarts the per-file FileWorker (triggering a full 15-60s
// Mathlib re-import) whenever a `didChange` touches the `import` header. Below the
// header, FileWorker reuses its elaborated command SnapshotTree for every unchanged
// prefix line.
//
// Sending a full-document replacement wipes that prefix even if the imports didn't
// change. Instead, we compute the longest line-exact common prefix and replace only
// the trailing suffix using LSP UTF-16 code-unit offsets. When `prefix == 0` (the
// very first line changed), we fall back to a full-document replacement (`range: None`).
pub fn compute_incremental_change(old_text: &str, new_text: &str) -> IncrementalChange {
    let old_lines = split_lsp_lines_keepends(old_text);
    let new_lines = split_lsp_lines_keepends(new_text);
    let mut prefix_lines = 0usize;
    while prefix_lines < old_lines.len()
        && prefix_lines < new_lines.len()
        && old_lines[prefix_lines] == new_lines[prefix_lines]
    {
        prefix_lines += 1;
    }
    if prefix_lines == 0 {
        return IncrementalChange {
            range: None,
            text: new_text.to_owned(),
        };
    }
    let end = match old_lines.last() {
        None => LspPosition {
            line: 0,
            character: 0,
        },
        Some(&last_line) if last_line.ends_with(['\n', '\r']) => LspPosition {
            line: old_lines.len() as u32,
            character: 0,
        },
        Some(&last_line) => LspPosition {
            line: (old_lines.len() - 1) as u32,
            character: utf16_len(last_line),
        },
    };
    // Why: if the last matching line had no trailing newline, the edit starts at the
    // end of that line (which equals `end`), not at column 0 of the next line.
    let start = if !old_lines[prefix_lines - 1].ends_with(['\n', '\r']) {
        end
    } else {
        LspPosition {
            line: prefix_lines as u32,
            character: 0,
        }
    };
    let mut replacement = String::new();
    for line in &new_lines[prefix_lines..] {
        replacement.push_str(line);
    }
    IncrementalChange {
        range: Some(LspRange { start, end }),
        text: replacement,
    }
}

pub fn goal_line_columns(
    text: &str,
    line: OneBasedLine,
) -> Result<(OneBasedCol, OneBasedCol), ApiError> {
    let lines = split_lsp_lines_keepends(text);
    let line_idx = line.to_zero_based() as usize;
    if line_idx >= lines.len() {
        return Err(ApiError::bad_request(
            "line_out_of_range",
            format!("line {} out of range ({} lines)", line.get(), lines.len()),
        ));
    }
    let content = strip_line_break(lines[line_idx]);
    let trimmed = content.trim_start_matches([' ', '\t']);
    let leading_ws = &content[..content.len() - trimmed.len()];
    Ok((
        OneBasedCol::from_zero_based(utf16_len(leading_ws)),
        OneBasedCol::from_zero_based(utf16_len(content)),
    ))
}

fn json_u32_field(obj: Option<&serde_json::Map<String, Value>>, key: &str, default: u32) -> u32 {
    obj.and_then(|map| map.get(key))
        .and_then(Value::as_u64)
        .map_or(default, |val| val.min(u32::MAX as u64) as u32)
}

pub fn normalize_lsp_diagnostic(rel_path: &str, raw: &Value) -> LspDiagnostic {
    let range = raw.get("range").and_then(Value::as_object);
    let start = range
        .and_then(|obj| obj.get("start"))
        .and_then(Value::as_object);
    let end = range
        .and_then(|obj| obj.get("end"))
        .and_then(Value::as_object)
        .or(start);
    let start_line = json_u32_field(start, "line", 0);
    let start_col = json_u32_field(start, "character", 0);
    LspDiagnostic {
        file: rel_path.to_owned(),
        line: OneBasedLine::from_zero_based(start_line),
        col: OneBasedCol::from_zero_based(start_col),
        end_line: OneBasedLine::from_zero_based(json_u32_field(end, "line", start_line)),
        end_col: OneBasedCol::from_zero_based(json_u32_field(end, "character", start_col)),
        severity: DiagnosticSeverity::from_lsp_code(
            raw.get("severity").and_then(Value::as_i64).unwrap_or(1),
        ),
        message: raw
            .get("message")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_owned(),
    }
}

pub fn is_setup_failure_diagnostic(msg: &str) -> bool {
    let lower = msg.to_ascii_lowercase();
    lower.contains("unknown module prefix")
        || lower.contains("lake setup-file")
        || (lower.contains("object file") && lower.contains("does not exist"))
        || lower.contains("failed to read file")
}

pub fn is_worker_crash_diagnostic(msg: &str) -> bool {
    let lower = msg.to_ascii_lowercase();
    lower.contains("lean server exited")
        || lower.contains("server process for")
        || lower.contains("worker crashed")
        || lower.contains("file worker crashed")
        || lower.contains("internal server error")
        || (lower.contains("process") && lower.contains("exited with code"))
}

pub fn path_to_file_uri(path: &Path) -> String {
    let raw = path.to_string_lossy();
    let encoded: String = utf8_percent_encode(&raw, PATH_ENCODE_SET).collect();
    format!("file://{encoded}")
}

pub fn file_uri_to_path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    let path_part = if let Some(after) = rest.strip_prefix("localhost/") {
        format!("/{after}")
    } else if rest.starts_with('/') {
        rest.to_owned()
    } else {
        return None;
    };
    let decoded = percent_decode_str(&path_part).decode_utf8().ok()?;
    (!decoded.contains('\0')).then(|| PathBuf::from(decoded.into_owned()))
}

// ── Public wire types ───────────────────────────────────────────────────────

#[derive(Clone)]
pub struct LspSessionConfig {
    pub session_gen: SessionGen,
    pub project_name: String,
    pub workspace_dir: PathBuf,
    pub toolchain_dir: PathBuf,
    pub mount_plan: MountPlan,
    pub sandbox: Sandbox,
    pub lean_threads: usize,
    pub max_open_files: usize,
    pub init_timeout: Duration,
    pub max_memory_mb: Option<u64>,
    pub max_heartbeats: Option<u64>,
    pub dependency_build_mode: String,
    pub shims_dir: Option<PathBuf>,
    pub server_argv: Option<Vec<String>>,
    pub on_close: Option<OnCloseCallback>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ErrorGoalEntry {
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub message: String,
    pub goals_before: Vec<String>,
    pub goals_after: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LspCheckResult {
    pub file: String,
    pub ok: bool,
    pub diagnostics: Vec<LspDiagnostic>,
    pub elapsed_s: f64,
    pub recovered: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error_goals: Option<Vec<ErrorGoalEntry>>,
}

impl LspCheckResult {
    pub fn to_wire_json(&self) -> Value {
        let errors = self
            .diagnostics
            .iter()
            .filter(|d| d.severity == DiagnosticSeverity::Error)
            .count();
        let warnings = self
            .diagnostics
            .iter()
            .filter(|d| d.severity == DiagnosticSeverity::Warning)
            .count();
        let mut obj = json!({
            "file": self.file,
            "ok": self.ok,
            "error_count": errors,
            "warning_count": warnings,
            "elapsed_s": (self.elapsed_s * 10_000.0).round() / 10_000.0,
            "lsp_elapsed_ms": (self.elapsed_s * 1000.0 * 100.0).round() / 100.0,
            "recovered": self.recovered,
            "diagnostics": self.diagnostics,
        });
        if let Some(ref eg) = self.error_goals
            && let Some(map) = obj.as_object_mut()
        {
            map.insert("error_goals".to_owned(), json!(eg));
        }
        obj
    }
}

pub fn summarize_check_results(results: &[LspCheckResult], elapsed_s: f64) -> Value {
    let flat: Vec<&LspDiagnostic> = results.iter().flat_map(|r| r.diagnostics.iter()).collect();
    let errors = flat
        .iter()
        .filter(|d| d.severity == DiagnosticSeverity::Error)
        .count();
    let warnings = flat
        .iter()
        .filter(|d| d.severity == DiagnosticSeverity::Warning)
        .count();
    let lsp_ms: f64 = results.iter().map(|r| r.elapsed_s * 1000.0).sum();
    let mut obj = json!({
        "ok": results.iter().all(|r| r.ok),
        "error_count": errors,
        "warning_count": warnings,
        "elapsed_ms": (elapsed_s * 1000.0 * 100.0).round() / 100.0,
        "lsp_elapsed_ms": (lsp_ms * 100.0).round() / 100.0,
        "diagnostics": flat,
        "results": results.iter().map(LspCheckResult::to_wire_json).collect::<Vec<_>>(),
    });
    if results.iter().any(|r| r.error_goals.is_some())
        && let Some(map) = obj.as_object_mut()
    {
        let egs: Vec<&ErrorGoalEntry> = results
            .iter()
            .filter_map(|r| r.error_goals.as_ref())
            .flat_map(|v| v.iter())
            .collect();
        map.insert("error_goals".to_owned(), json!(egs));
    }
    obj
}

// ── Internal session state ──────────────────────────────────────────────────

#[derive(Debug, Clone)]
struct OpenDoc {
    rel_path: String,
    version: u64,
    text: String,
    sha256: Sha256Hex,
    diagnostics: Vec<LspDiagnostic>,
    elaborated: bool,
    fatal_error: bool,
    last_used_ms: u64,
    cold_import_ms: u64,
    hit_count: u64,
    is_primary: bool,
}

#[derive(Debug, Clone)]
struct DocMetaSnapshot {
    uri: String,
    rel_path: String,
    cold_import_ms: u64,
    hit_count: u64,
    last_used_ms: u64,
    is_primary: bool,
}

#[derive(Default)]
struct StderrRing {
    buf: VecDeque<u8>,
}

impl StderrRing {
    fn push_slice(&mut self, data: &[u8]) {
        for &b in data {
            if self.buf.len() >= MAX_STDERR_RING_BYTES {
                self.buf.pop_front();
            }
            self.buf.push_back(b);
        }
    }

    fn tail_snippet(&self, max_bytes: usize) -> String {
        let skip = self.buf.len().saturating_sub(max_bytes);
        let bytes: Vec<u8> = self.buf.iter().skip(skip).copied().collect();
        String::from_utf8_lossy(&bytes).trim().to_owned()
    }
}

struct SessionInner {
    child: Option<Child>,
    stdin: Option<ChildStdin>,
    stdout: Option<ChildStdout>,
    stderr_task: Option<tokio::task::JoinHandle<()>>,
    read_buf: Vec<u8>,
    next_id: u64,
    open_order: VecDeque<String>,
    open_files: HashMap<String, OpenDoc>,
    setup_failed_uris: HashSet<String>,
    started: bool,
    force_killed: bool,
    inflight_dirty: bool,
}

impl SessionInner {
    fn new() -> Self {
        Self {
            child: None,
            stdin: None,
            stdout: None,
            stderr_task: None,
            read_buf: Vec::new(),
            next_id: 1,
            open_order: VecDeque::new(),
            open_files: HashMap::new(),
            setup_failed_uris: HashSet::new(),
            started: false,
            force_killed: false,
            inflight_dirty: false,
        }
    }

    fn touch_order(&mut self, uri: &str) {
        self.open_order.retain(|u| u != uri);
        self.open_order.push_back(uri.to_owned());
    }
}

type PendingWatched = (bool, BTreeSet<String>, Vec<(RelPath, u32)>);

pub struct LeanLspSession {
    cfg: LspSessionConfig,
    workspace_canon: PathBuf,
    allowed_ro_roots: Vec<PathBuf>,
    io_lock: Mutex<SessionInner>,
    stderr_ring: Arc<StdMutex<StderrRing>>,
    doc_meta_cache: StdMutex<Vec<DocMetaSnapshot>>,
    pending_watched: StdMutex<PendingWatched>,
    pid_atomic: AtomicU32,
    alive_atomic: AtomicBool,
    needs_recycle: AtomicBool,
}

impl LeanLspSession {
    pub fn new(cfg: LspSessionConfig) -> Self {
        let workspace_canon =
            fs::canonicalize(&cfg.workspace_dir).unwrap_or_else(|_| cfg.workspace_dir.clone());
        let allowed_ro_roots = cfg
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

    fn sync_doc_meta_cache(&self, inner: &SessionInner) {
        let snaps = inner
            .open_files
            .iter()
            .map(|(uri, d)| DocMetaSnapshot {
                uri: uri.clone(),
                rel_path: d.rel_path.clone(),
                cold_import_ms: d.cold_import_ms,
                hit_count: d.hit_count,
                last_used_ms: d.last_used_ms,
                is_primary: d.is_primary,
            })
            .collect();
        *self
            .doc_meta_cache
            .lock()
            .unwrap_or_else(|e| e.into_inner()) = snaps;
    }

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

    pub fn enqueue_watched_files(&self, changes: &[(RelPath, u32)], close_open_files: bool) {
        let mut p = self
            .pending_watched
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        p.0 |= close_open_files;
        p.2.extend(changes.iter().cloned());
    }

    pub fn enqueue_close_docs(&self, rel_paths: &BTreeSet<String>) {
        if !rel_paths.is_empty() {
            self.pending_watched
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .1
                .extend(rel_paths.iter().cloned());
        }
    }

    fn default_server_argv(&self) -> Vec<String> {
        // Why: `reportDelayMs=0` eliminates Lean's interactive editor debounce so
        // programmatic `check` callers receive diagnostics as soon as elaboration finishes.
        let mut server_args = vec![
            "-j".to_owned(),
            self.cfg.lean_threads.max(1).to_string(),
            "-Dweak.server.reportDelayMs=0".to_owned(),
        ];
        if let Some(mb) = self.cfg.max_memory_mb {
            server_args.extend(["-M".to_owned(), mb.to_string()]);
        }
        if let Some(hb) = self.cfg.max_heartbeats {
            server_args.push(format!("-Dweak.maxHeartbeats={hb}"));
        }
        // See Note [Lake --old shims].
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
        let lake_cand = self.cfg.toolchain_dir.join("bin/lake");
        let lake_exe = if lake_cand.is_file() {
            lake_cand.to_string_lossy().into_owned()
        } else {
            "lake".to_owned()
        };
        let mut argv = vec![lake_exe, "--old".into(), "serve".into(), "--".into()];
        argv.extend(server_args);
        argv
    }

    fn stderr_snippet(&self) -> String {
        self.stderr_ring
            .lock()
            .map(|r| r.tail_snippet(1000))
            .unwrap_or_default()
    }

    fn uri_for_relpath(&self, rel: &RelPath) -> String {
        path_to_file_uri(&self.workspace_canon.join(rel.as_str()))
    }

    fn relpath_from_uri(&self, inner: &SessionInner, uri: &str) -> String {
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

    // ── JSON-RPC transport ──────────────────────────────────────────────────

    async fn write_message_locked(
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
        let write_res = async {
            stdin.write_all(header.as_bytes()).await?;
            stdin.write_all(&body).await?;
            stdin.flush().await
        }
        .await;
        if let Err(e) = write_res {
            self.needs_recycle.store(true, Ordering::Release);
            self.alive_atomic.store(false, Ordering::Release);
            return Err(ApiError::server_error(
                503,
                "lsp_write_error",
                true,
                format!("failed writing to LSP stdin: {e}"),
            ));
        }
        Ok(())
    }

    async fn send_notification_locked(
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
        let proto_err = |msg: String| {
            self.needs_recycle.store(true, Ordering::Release);
            ApiError::new(502, "lsp_protocol_error", Blame::Upstream, false, msg)
        };
        let Some(sep) = inner.read_buf.windows(4).position(|w| w == b"\r\n\r\n") else {
            if inner.read_buf.len() > MAX_LSP_HEADER_BYTES {
                return Err(proto_err("LSP header section exceeds maximum size".into()));
            }
            return Ok(None);
        };
        let mut content_length = None;
        for line in inner.read_buf[..sep].split(|&b| b == b'\n') {
            let line = line.strip_suffix(b"\r").unwrap_or(line);
            if let Some(colon) = line.iter().position(|&b| b == b':')
                && String::from_utf8_lossy(&line[..colon])
                    .trim()
                    .eq_ignore_ascii_case("content-length")
            {
                let val_s = String::from_utf8_lossy(&line[colon + 1..])
                    .trim()
                    .to_owned();
                content_length = Some(
                    val_s
                        .parse::<usize>()
                        .map_err(|_| proto_err(format!("invalid Content-Length: {val_s:?}")))?,
                );
            }
        }
        let cl = content_length.ok_or_else(|| proto_err("missing Content-Length header".into()))?;
        if cl > MAX_LSP_CONTENT_LENGTH {
            return Err(proto_err(format!("oversized LSP Content-Length: {cl}")));
        }
        let body_end = sep + 4 + cl;
        if inner.read_buf.len() < body_end {
            return Ok(None);
        }
        let body = inner.read_buf[sep + 4..body_end].to_vec();
        inner.read_buf.drain(..body_end);
        let parsed: Value = serde_json::from_slice(&body)
            .map_err(|e| proto_err(format!("invalid JSON in LSP frame: {e}")))?;
        if !parsed.is_object() {
            return Err(proto_err("LSP payload must be a JSON object".into()));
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
                Ok(Ok(n)) => inner.read_buf.extend_from_slice(&chunk[..n]),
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
            let _ = self
                .write_message_locked(
                    inner,
                    &json!({ "jsonrpc": "2.0", "id": id, "result": Value::Null }),
                )
                .await;
            return;
        }
        let params = msg.get("params").and_then(Value::as_object);
        match method {
            "textDocument/publishDiagnostics" => {
                if let Some(p) = params
                    && let Some(uri) = p.get("uri").and_then(Value::as_str)
                {
                    let rel = self.relpath_from_uri(inner, uri);
                    if let Some(doc) = inner.open_files.get_mut(uri)
                        && p.get("version")
                            .and_then(Value::as_u64)
                            .is_none_or(|v| v == doc.version)
                    {
                        let parsed: Vec<LspDiagnostic> = p
                            .get("diagnostics")
                            .and_then(Value::as_array)
                            .map(Vec::as_slice)
                            .unwrap_or(&[])
                            .iter()
                            .map(|d| normalize_lsp_diagnostic(&rel, d))
                            .collect();
                        let setup_fail = parsed
                            .iter()
                            .any(|d| is_setup_failure_diagnostic(&d.message));
                        doc.diagnostics = parsed;
                        if setup_fail {
                            inner.setup_failed_uris.insert(uri.to_owned());
                        } else if !doc.fatal_error {
                            inner.setup_failed_uris.remove(uri);
                        }
                    }
                }
            }
            "$/lean/fileProgress" => {
                if let Some(p) = params
                    && let Some(td) = p.get("textDocument").and_then(Value::as_object)
                    && let Some(uri) = td.get("uri").and_then(Value::as_str)
                    && let Some(doc) = inner.open_files.get_mut(uri)
                    && td
                        .get("version")
                        .and_then(Value::as_u64)
                        .is_none_or(|v| v == doc.version)
                    && p.get("processing")
                        .and_then(Value::as_array)
                        .is_some_and(|arr| {
                            arr.iter()
                                .any(|it| it.get("kind").and_then(Value::as_i64) == Some(2))
                        })
                {
                    doc.fatal_error = true;
                    inner.setup_failed_uris.insert(uri.to_owned());
                }
            }
            _ => {}
        }
    }

    async fn send_request_locked(
        &self,
        inner: &mut SessionInner,
        method: &str,
        params: Option<Value>,
        deadline: Instant,
        doc_uri: Option<&str>,
    ) -> Result<Value, ApiError> {
        let req_id = inner.next_id;
        inner.next_id += 1;
        let mut payload = json!({ "jsonrpc": "2.0", "id": req_id, "method": method });
        if let Some(p) = params
            && let Some(obj) = payload.as_object_mut()
        {
            obj.insert("params".to_owned(), p);
        }

        struct InflightGuard<'a>(&'a AtomicBool, bool);
        impl Drop for InflightGuard<'_> {
            fn drop(&mut self) {
                if self.1 {
                    self.0.store(true, Ordering::Release);
                }
            }
        }
        let mut guard = InflightGuard(&self.needs_recycle, true);
        inner.inflight_dirty = true;
        self.write_message_locked(inner, &payload).await?;

        let result = loop {
            match self.read_message_locked(inner, deadline).await {
                Ok(msg) if msg.get("id").is_some() && msg.get("method").is_none() => {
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
                Ok(msg) => self.handle_incoming_locked(inner, &msg).await,
                Err(e) => break Err(e),
            }
        };

        guard.1 = false;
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

    // ── Process & document lifecycle ────────────────────────────────────────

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
        }
        self.needs_recycle.store(false, Ordering::Release);
        inner.force_killed = false;
        inner.inflight_dirty = false;

        let argv = self
            .cfg
            .server_argv
            .clone()
            .unwrap_or_else(|| self.default_server_argv());
        let extra_env = BTreeMap::from([(
            "LEAN_NUM_THREADS".to_owned(),
            self.cfg.lean_threads.max(1).to_string(),
        )]);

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

        self.pid_atomic
            .store(child.id().unwrap_or(0), Ordering::Release);
        let (stdin, stdout, stderr) =
            (child.stdin.take(), child.stdout.take(), child.stderr.take());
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

        let mut init_opts = json!({ "editDelay": 0, "hasWidgets": false });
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
                "textDocument": { "publishDiagnostics": { "relatedInformation": true } },
                "workspace": { "didChangeWatchedFiles": { "dynamicRegistration": false } }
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

    pub fn force_kill(&self) {
        self.needs_recycle.store(true, Ordering::Release);
        self.alive_atomic.store(false, Ordering::Release);
        let pid = self.pid_atomic.swap(0, Ordering::AcqRel);
        if pid > 1 && pid <= i32::MAX as u32 {
            let _ = killpg(Pid::from_raw(pid as i32), Signal::SIGKILL);
        }
    }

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
        let closed: Vec<String> = inner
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
            let grace = if force {
                Duration::ZERO
            } else {
                Duration::from_secs(1)
            };
            terminate_tokio_child(&mut child, grace).await;
        }
        if let Some(task) = inner.stderr_task.take() {
            task.abort();
        }
        if let Some(ref cb) = self.cfg.on_close {
            for rel in closed {
                if skip_on_close_rel != Some(rel.as_str()) {
                    cb(self.cfg.session_gen, rel);
                }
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

    async fn close_uri_locked(&self, inner: &mut SessionInner, uri: &str) -> bool {
        self.close_uri_inner(inner, uri, true).await
    }

    async fn open_or_update_locked(
        &self,
        inner: &mut SessionInner,
        rel: &RelPath,
    ) -> Result<String, ApiError> {
        let readable =
            resolve_readable_within_roots(&self.workspace_canon, rel, &self.allowed_ro_roots)?;
        let raw = fs::read(&readable).map_err(|e| {
            ApiError::not_found(
                "file_not_found",
                format!("cannot read {}: {e}", rel.as_str()),
            )
        })?;
        let digest = sha256_hex(&raw);
        let text = String::from_utf8_lossy(&raw).into_owned();
        let uri = self.uri_for_relpath(rel);
        let now = monotonic_ms();

        if inner.setup_failed_uris.contains(&uri) {
            self.close_uri_inner(inner, &uri, false).await;
        }

        if inner.open_files.contains_key(&uri) {
            for (u, d) in &mut inner.open_files {
                d.is_primary = u == &uri;
            }
            let changed = {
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
            if let Some((ver, change)) = changed {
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
        inner.open_files.insert(
            uri.clone(),
            OpenDoc {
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
            },
        );
        inner.touch_order(&uri);
        self.sync_doc_meta_cache(inner);

        let mut did_open = json!({
            "textDocument": { "uri": uri, "languageId": "lean4", "version": 1, "text": text }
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

    async fn ensure_open_locked(
        &self,
        inner: &mut SessionInner,
        rel: &RelPath,
        deadline: Instant,
    ) -> Result<(String, bool), ApiError> {
        let active_rel = Some(rel.as_str());
        self.start_locked(inner, active_rel).await?;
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
                let d = inner.open_files.get(&uri).expect("just inserted");
                (d.elaborated, d.version)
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
                    let fatal = match inner.open_files.get(&uri) {
                        Some(doc) if doc.fatal_error => {
                            let has_err = doc
                                .diagnostics
                                .iter()
                                .any(|d| d.severity == DiagnosticSeverity::Error);
                            let crash = doc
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
                            Some((!has_err || crash, summary))
                        }
                        _ => None,
                    };
                    if let Some((is_crash, summary)) = fatal {
                        inner.setup_failed_uris.insert(uri.clone());
                        if is_crash {
                            if attempt == 1 {
                                self.close_uri_locked(inner, &uri).await;
                                self.needs_recycle.store(true, Ordering::Release);
                                let mut detail = format!(
                                    "Lean worker fatal error persisted after reopen: {}",
                                    rel.as_str()
                                );
                                if !summary.is_empty() {
                                    detail.push_str(&format!(" | diagnostics: {summary}"));
                                }
                                let stderr = self.stderr_snippet();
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
                            self.close_uri_inner(inner, &uri, false).await;
                            continue;
                        }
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
        match uri {
            Some(u) => self.close_uri_inner(inner, &u, invoke_cb).await,
            None => false,
        }
    }

    pub async fn close_doc(&self, rel_path: &str) -> bool {
        let mut inner = self.io_lock.lock().await;
        self.close_doc_inner(&mut inner, rel_path, true).await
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
        self.io_lock.lock().await.open_files.contains_key(&uri)
    }

    async fn drain_pending_watched_locked(
        &self,
        inner: &mut SessionInner,
        skip_on_close_rel: Option<&str>,
    ) {
        let (close_all, close_docs, changes) = {
            let mut p = self
                .pending_watched
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let c = p.0;
            p.0 = false;
            (c, std::mem::take(&mut p.1), std::mem::take(&mut p.2))
        };
        if !close_all && !close_docs.is_empty() && inner.started && !inner.inflight_dirty {
            for rel in &close_docs {
                self.close_doc_inner(inner, rel, skip_on_close_rel != Some(rel.as_str()))
                    .await;
            }
        }
        if close_all || !changes.is_empty() {
            self.apply_watched_files_locked(inner, &changes, close_all, skip_on_close_rel)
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
                    self.close_uri_inner(inner, &uri, skip_on_close_rel != Some(p.as_str()))
                        .await;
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

    // ── High-level queries: check & goal ────────────────────────────────────

    pub async fn check(
        &self,
        rel_path: &RelPath,
        timeout: Duration,
        include_error_goals: bool,
        max_error_goals: usize,
    ) -> Result<LspCheckResult, ApiError> {
        let t0 = Instant::now();
        let deadline = t0 + timeout;
        let mut inner = self.io_lock.lock().await;
        let (uri, recovered) = self
            .ensure_open_locked(&mut inner, rel_path, deadline)
            .await?;
        let diags = inner
            .open_files
            .get(&uri)
            .map(|d| d.diagnostics.clone())
            .unwrap_or_default();
        let ok = !diags
            .iter()
            .any(|d| d.severity == DiagnosticSeverity::Error);
        let error_goals = if include_error_goals {
            Some(
                self.collect_error_goals_locked(
                    &mut inner,
                    &uri,
                    &diags,
                    max_error_goals.clamp(1, 10),
                    deadline,
                )
                .await,
            )
        } else {
            None
        };
        Ok(LspCheckResult {
            file: rel_path.as_str().to_owned(),
            ok,
            diagnostics: diags,
            elapsed_s: t0.elapsed().as_secs_f64(),
            recovered,
            error_goals,
        })
    }

    async fn plain_goal_locked(
        &self,
        inner: &mut SessionInner,
        uri: &str,
        lsp_line: u32,
        lsp_col: u32,
        deadline: Instant,
    ) -> Result<Vec<String>, ApiError> {
        let res = self
            .send_request_locked(
                inner,
                "$/lean/plainGoal",
                Some(json!({
                    "textDocument": { "uri": uri },
                    "position": { "line": lsp_line, "character": lsp_col },
                })),
                deadline,
                Some(uri),
            )
            .await?;
        Ok(res
            .get("goals")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(|v| v.as_str().map(ToOwned::to_owned))
                    .collect()
            })
            .unwrap_or_default())
    }

    async fn collect_error_goals_locked(
        &self,
        inner: &mut SessionInner,
        uri: &str,
        diags: &[LspDiagnostic],
        max_error_goals: usize,
        deadline: Instant,
    ) -> Vec<ErrorGoalEntry> {
        if !inner.started
            || inner.setup_failed_uris.contains(uri)
            || inner
                .open_files
                .get(uri)
                .is_none_or(|d| !d.elaborated || d.fatal_error)
        {
            return Vec::new();
        }
        let text = inner
            .open_files
            .get(uri)
            .map(|d| d.text.clone())
            .unwrap_or_default();
        let (mut seen_lines, mut out) = (HashSet::new(), Vec::new());
        for diag in diags {
            if diag.severity != DiagnosticSeverity::Error || !seen_lines.insert(diag.line.get()) {
                continue;
            }
            if out.len() >= max_error_goals {
                break;
            }
            let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
                break;
            };
            if rem < Duration::from_millis(50) {
                break;
            }
            let goal_dl = Instant::now() + rem.min(Duration::from_secs(10));
            let Ok((b_col, a_col)) = goal_line_columns(&text, diag.line) else {
                continue;
            };
            let line0 = diag.line.to_zero_based();
            let Ok(goals_before) = self
                .plain_goal_locked(inner, uri, line0, b_col.to_zero_based(), goal_dl)
                .await
            else {
                continue;
            };
            let Ok(goals_after) = self
                .plain_goal_locked(inner, uri, line0, a_col.to_zero_based(), goal_dl)
                .await
            else {
                continue;
            };
            out.push(ErrorGoalEntry {
                file: diag.file.clone(),
                line: diag.line.get(),
                col: diag.col.get(),
                message: diag.message.clone(),
                goals_before,
                goals_after,
            });
        }
        out
    }

    pub async fn goal(
        &self,
        rel_path: &RelPath,
        line: OneBasedLine,
        col: OneBasedCol,
        timeout: Duration,
    ) -> Result<Vec<String>, ApiError> {
        let deadline = Instant::now() + timeout;
        let mut inner = self.io_lock.lock().await;
        let (uri, _) = self
            .ensure_open_locked(&mut inner, rel_path, deadline)
            .await?;
        self.plain_goal_locked(
            &mut inner,
            &uri,
            line.to_zero_based(),
            col.to_zero_based(),
            deadline,
        )
        .await
    }

    pub async fn goal_for_line(
        &self,
        rel_path: &RelPath,
        line: OneBasedLine,
        timeout: Duration,
    ) -> Result<(Vec<String>, Vec<String>), ApiError> {
        let deadline = Instant::now() + timeout;
        let mut inner = self.io_lock.lock().await;
        let (uri, _) = self
            .ensure_open_locked(&mut inner, rel_path, deadline)
            .await?;
        let text = inner
            .open_files
            .get(&uri)
            .map(|d| d.text.clone())
            .unwrap_or_default();
        let (start_col, end_col) = goal_line_columns(&text, line)?;
        let line0 = line.to_zero_based();
        let before = self
            .plain_goal_locked(&mut inner, &uri, line0, start_col.to_zero_based(), deadline)
            .await?;
        let after = self
            .plain_goal_locked(&mut inner, &uri, line0, end_col.to_zero_based(), deadline)
            .await?;
        Ok((before, after))
    }
}

fn posix_single_quote(raw: &str) -> String {
    format!("'{}'", raw.replace('\'', "'\\''"))
}

fn write_exec_shim_atomic(path: &Path, content: &str) -> std::io::Result<()> {
    if fs::read_to_string(path).is_ok_and(|s| s == content) {
        return Ok(());
    }
    let parent = path
        .parent()
        .ok_or_else(|| std::io::Error::other("shim missing parent"))?;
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

// Note [Lake --old shims]
//
// Launching `lake --old serve` is not enough when `.lake/packages` and `.lake/build`
// are mounted read-only or symlinked across CoW layers: when `lean --server` opens a
// file, it spawns `"$LAKE" setup-file` without forwarding `--old`. If Lake detects a
// trace/mtime mismatch on a prebuilt Mathlib `.olean`, `setup-file` tries to rebuild
// Mathlib inside the read-only mount and fails.
//
// We materialize two tiny `0555` POSIX shims keyed by toolchain path:
//   - `lake-old`: forwards every invocation to `<real-lake> --old "$@"`
//   - `serve-old`: exports `LAKE=<lake-old>` and execs `<real-lean> --server "$@"`
// Launching `lake --old env serve-old ...` guarantees `--old` reaches every nested
// `lake setup-file` call without touching the user's toolchain installation.
pub fn ensure_lake_old_shims(
    shims_dir: &Path,
    toolchain_dir: &Path,
) -> std::io::Result<(PathBuf, PathBuf)> {
    let toolchain_canon = fs::canonicalize(toolchain_dir)?;
    let real_lake = toolchain_canon.join("bin/lake");
    let real_lean = toolchain_canon.join("bin/lean");
    if !real_lake.is_file() || !real_lean.is_file() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::NotFound,
            "toolchain missing bin/lake or bin/lean",
        ));
    }
    let toolchain_hash = sha256_hex(toolchain_canon.to_string_lossy().as_bytes());
    let shim_subdir = shims_dir.join(&toolchain_hash.as_str()[..16]);
    fs::create_dir_all(&shim_subdir)?;
    let shim_dir_canon = fs::canonicalize(&shim_subdir)?;
    let lake_old = shim_dir_canon.join("lake-old");
    let serve_old = shim_dir_canon.join("serve-old");

    write_exec_shim_atomic(
        &lake_old,
        &format!(
            "#!/bin/sh\nexec {} --old \"$@\"\n",
            posix_single_quote(&real_lake.to_string_lossy())
        ),
    )?;
    write_exec_shim_atomic(
        &serve_old,
        &format!(
            "#!/bin/sh\nexport LAKE={}\nexec {} --server \"$@\"\n",
            posix_single_quote(&lake_old.to_string_lossy()),
            posix_single_quote(&real_lean.to_string_lossy())
        ),
    )?;
    Ok((real_lake, serve_old))
}
