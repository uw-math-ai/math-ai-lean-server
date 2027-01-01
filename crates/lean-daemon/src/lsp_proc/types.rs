//! Public wire/configuration types and internal session state structs for [`super::LeanLspSession`].

use crate::sandbox::Sandbox;
use lean_kernel::mount::MountPlan;
use lean_kernel::types::{DiagnosticSeverity, LspDiagnostic, SessionGen, Sha256Hex};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{HashMap, HashSet, VecDeque};
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Duration;
use tokio::process::{Child, ChildStdin, ChildStdout};

pub const WATCHED_FILE_CREATED: u32 = 1;
pub const WATCHED_FILE_CHANGED: u32 = 2;
pub const WATCHED_FILE_DELETED: u32 = 3;

const MAX_STDERR_RING_BYTES: usize = 1024 * 1024;

/// Callback invoked whenever an open file is closed by this LSP session, tagged with its `SessionGen`.
pub type OnCloseCallback = Arc<dyn Fn(SessionGen, String) + Send + Sync>;

/// Construction parameters for [`super::LeanLspSession`].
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

/// Result of checking a single Lean file via LSP.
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

/// Goal enrichment attached to an error diagnostic line.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ErrorGoalEntry {
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub message: String,
    pub goals_before: Vec<String>,
    pub goals_after: Vec<String>,
}

/// Normalized 1-based LSP range.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WireRange {
    pub line: u32,
    pub col: u32,
    pub end_line: u32,
    pub end_col: u32,
}

/// Normalized `textDocument/hover` response.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HoverResult {
    pub found: bool,
    pub contents: Option<String>,
    pub range: Option<WireRange>,
}

/// Normalized `textDocument/definition` location with bounded preview.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DefinitionLocation {
    pub package: String,
    pub module: Option<String>,
    pub rel_path: String,
    pub line: u32,
    pub col: u32,
    pub end_line: u32,
    pub end_col: u32,
    pub preview_start_line: u32,
    pub preview: String,
}

/// Normalized `textDocument/definition` response.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DefinitionResult {
    pub found: bool,
    pub locations: Vec<DefinitionLocation>,
}

/// Summary helper producing the canonical check response JSON.
pub fn summarize_check_results(results: &[LspCheckResult], elapsed_s: f64) -> Value {
    let flat_diags: Vec<&LspDiagnostic> =
        results.iter().flat_map(|r| r.diagnostics.iter()).collect();
    let errors = flat_diags
        .iter()
        .filter(|d| d.severity == DiagnosticSeverity::Error)
        .count();
    let warnings = flat_diags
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
        "diagnostics": flat_diags,
        "results": results.iter().map(LspCheckResult::to_wire_json).collect::<Vec<_>>(),
    });
    let all_eg: Vec<&ErrorGoalEntry> = results
        .iter()
        .filter_map(|r| r.error_goals.as_ref())
        .flat_map(|v| v.iter())
        .collect();
    if results.iter().any(|r| r.error_goals.is_some())
        && let Some(map) = obj.as_object_mut()
    {
        map.insert("error_goals".to_owned(), json!(all_eg));
    }
    obj
}

#[derive(Debug, Clone)]
pub(super) struct OpenDoc {
    pub(super) rel_path: String,
    pub(super) version: u64,
    pub(super) text: String,
    pub(super) sha256: Sha256Hex,
    pub(super) diagnostics: Vec<LspDiagnostic>,
    pub(super) elaborated: bool,
    pub(super) fatal_error: bool,
    pub(super) last_used_ms: u64,
    pub(super) cold_import_ms: u64,
    pub(super) hit_count: u64,
    pub(super) is_primary: bool,
}

#[derive(Default)]
pub(super) struct StderrRing {
    pub(super) buf: VecDeque<u8>,
    pub(super) truncated: bool,
}

impl StderrRing {
    pub(super) fn push_slice(&mut self, data: &[u8]) {
        for &b in data {
            if self.buf.len() >= MAX_STDERR_RING_BYTES {
                self.buf.pop_front();
                self.truncated = true;
            }
            self.buf.push_back(b);
        }
    }

    pub(super) fn tail_snippet(&self, max_bytes: usize) -> String {
        let len = self.buf.len();
        let skip = len.saturating_sub(max_bytes);
        let bytes: Vec<u8> = self.buf.iter().skip(skip).copied().collect();
        String::from_utf8_lossy(&bytes).trim().to_owned()
    }
}

pub(super) struct SessionInner {
    pub(super) child: Option<Child>,
    pub(super) stdin: Option<ChildStdin>,
    pub(super) stdout: Option<ChildStdout>,
    pub(super) stderr_task: Option<tokio::task::JoinHandle<()>>,
    pub(super) read_buf: Vec<u8>,
    pub(super) next_id: u64,
    pub(super) open_order: VecDeque<String>,
    pub(super) open_files: HashMap<String, OpenDoc>,
    pub(super) setup_failed_uris: HashSet<String>,
    pub(super) started: bool,
    pub(super) force_killed: bool,
    pub(super) inflight_dirty: bool,
}

impl SessionInner {
    pub(super) fn new() -> Self {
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

    pub(super) fn touch_order(&mut self, uri: &str) {
        self.open_order.retain(|u| u != uri);
        self.open_order.push_back(uri.to_owned());
    }
}
