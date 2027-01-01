//! Native stdio JSON-RPC 2.0 MCP server (`lean-server mcp`) exposing Lean 4 workspace
//! diagnostics, goals, hover, definition, builds, layer promotion/rebase, and kernel axioms.
//!
//! Transport strictly follows MCP stdio framing: newline-delimited JSON on stdin/stdout,
//! with all logs routed exclusively to stderr.

use crate::cli_client::LeanClient;
use crate::sandbox::resolve_within_root_no_symlinks;
use lean_kernel::types::{ApiError, RelPath, Sha256Hex, sha256_hex};
use serde_json::{Value, json};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use tokio::io::{AsyncBufRead, AsyncBufReadExt, AsyncWrite, AsyncWriteExt, BufReader};

const SUPPORTED_PROTOCOL_VERSIONS: &[&str] = &["2024-11-05", "2025-03-26", "2025-06-18"];
const PROTOCOL_VERSION_LATEST: &str = "2025-06-18";
const MAX_MCP_LINE_BYTES: usize = 64 * 1024 * 1024;

enum ReadLineStatus {
    Eof,
    Line(String),
    TooLarge,
}

async fn read_line_bounded<R: AsyncBufRead + Unpin>(
    reader: &mut R,
    max_bytes: usize,
) -> std::io::Result<ReadLineStatus> {
    let mut buf = Vec::new();
    let mut overflowed = false;
    loop {
        let available = reader.fill_buf().await?;
        if available.is_empty() {
            if buf.is_empty() && !overflowed {
                return Ok(ReadLineStatus::Eof);
            }
            break;
        }
        if let Some(nl_pos) = available.iter().position(|&b| b == b'\n') {
            let take = nl_pos + 1;
            if !overflowed {
                if buf.len().saturating_add(take) > max_bytes {
                    overflowed = true;
                } else {
                    buf.extend_from_slice(&available[..take]);
                }
            }
            reader.consume(take);
            break;
        }
        let len = available.len();
        if !overflowed {
            if buf.len().saturating_add(len) > max_bytes {
                overflowed = true;
                buf.clear();
            } else {
                buf.extend_from_slice(available);
            }
        }
        reader.consume(len);
    }
    if overflowed {
        return Ok(ReadLineStatus::TooLarge);
    }
    String::from_utf8(buf)
        .map(ReadLineStatus::Line)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
}

fn jsonrpc_error(id: Value, code: i64, message: impl Into<String>) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": { "code": code, "message": message.into() }
    })
}

/// Stateful MCP stdio adapter bound to one `(project, workspace, local_dir)` tuple.
pub struct McpServer {
    client: LeanClient,
    project: String,
    workspace: String,
    dir: PathBuf,
    dir_canon: PathBuf,
    workspace_synced: bool,
    last_synced_sha: HashMap<String, Sha256Hex>,
}

impl McpServer {
    pub fn new(client: LeanClient, project: String, workspace: String, dir: PathBuf) -> Self {
        let dir_canon = fs::canonicalize(&dir).unwrap_or_else(|_| dir.clone());
        Self {
            client,
            project,
            workspace,
            dir,
            dir_canon,
            workspace_synced: false,
            last_synced_sha: HashMap::new(),
        }
    }

    /// Run the MCP stdio event loop over process stdin/stdout until EOF.
    pub async fn run_stdio(self) -> Result<(), ApiError> {
        let stdin = BufReader::new(tokio::io::stdin());
        let stdout = tokio::io::stdout();
        self.serve_io(stdin, stdout).await
    }

    /// Run the MCP JSON-RPC 2.0 loop over arbitrary async buffered reader & writer streams.
    pub async fn serve_io<R, W>(mut self, mut reader: R, mut writer: W) -> Result<(), ApiError>
    where
        R: AsyncBufRead + Unpin,
        W: AsyncWrite + Unpin,
    {
        loop {
            let line = match read_line_bounded(&mut reader, MAX_MCP_LINE_BYTES)
                .await
                .map_err(|e| {
                    ApiError::server_error(500, "mcp_read_failed", false, format!("{e}"))
                })? {
                ReadLineStatus::Eof => break,
                ReadLineStatus::TooLarge => {
                    let err_resp = jsonrpc_error(
                        Value::Null,
                        -32600,
                        format!("Invalid Request: line exceeds {MAX_MCP_LINE_BYTES} byte limit"),
                    );
                    write_json_line(&mut writer, &err_resp).await?;
                    continue;
                }
                ReadLineStatus::Line(s) => s,
            };
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }

            let msg: Value = match serde_json::from_str(trimmed) {
                Ok(v) => v,
                Err(e) => {
                    let err_resp = jsonrpc_error(Value::Null, -32700, format!("Parse error: {e}"));
                    write_json_line(&mut writer, &err_resp).await?;
                    continue;
                }
            };

            if let Some(resp) = self.handle_message(&msg).await {
                write_json_line(&mut writer, &resp).await?;
            }
        }
        Ok(())
    }

    /// Process one parsed JSON-RPC 2.0 message. Returns `None` for notifications and incoming
    /// response objects.
    pub async fn handle_message(&mut self, msg: &Value) -> Option<Value> {
        let Some(obj) = msg.as_object() else {
            return Some(jsonrpc_error(
                Value::Null,
                -32600,
                "Invalid Request: expected JSON object",
            ));
        };

        // Ignore incoming JSON-RPC response objects (having `result`/`error` without `method`).
        if !obj.contains_key("method") && (obj.contains_key("result") || obj.contains_key("error"))
        {
            return None;
        }

        // Validate `id` type (`string | number | null`) if present.
        let id_opt = if let Some(id_val) = obj.get("id") {
            if !matches!(id_val, Value::String(_) | Value::Number(_) | Value::Null) {
                return Some(jsonrpc_error(
                    Value::Null,
                    -32600,
                    "Invalid Request: 'id' must be a string, number, or null",
                ));
            }
            Some(id_val.clone())
        } else {
            None
        };

        if obj.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
            return Some(jsonrpc_error(
                id_opt.unwrap_or(Value::Null),
                -32600,
                "Invalid Request: 'jsonrpc' must be \"2.0\"",
            ));
        }

        let Some(method) = obj.get("method").and_then(Value::as_str) else {
            return Some(jsonrpc_error(
                id_opt.unwrap_or(Value::Null),
                -32600,
                "Invalid Request: missing or non-string 'method'",
            ));
        };

        // Validate `params` (if present and non-null, must be a JSON object).
        let params = match obj.get("params") {
            None | Some(Value::Null) => json!({}),
            Some(v @ Value::Object(_)) => v.clone(),
            Some(_) => {
                let req_id = id_opt?;
                return Some(jsonrpc_error(
                    req_id,
                    -32602,
                    "Invalid params: 'params' must be a JSON object",
                ));
            }
        };

        // JSON-RPC notifications omit `id` and expect no response.
        let req_id = id_opt?;

        match method {
            "initialize" => {
                let negotiated = params
                    .get("protocolVersion")
                    .and_then(Value::as_str)
                    .filter(|v| SUPPORTED_PROTOCOL_VERSIONS.contains(v))
                    .unwrap_or(PROTOCOL_VERSION_LATEST);
                Some(json!({
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": {
                        "protocolVersion": negotiated,
                        "capabilities": {
                            "tools": {}
                        },
                        "serverInfo": {
                            "name": "lean-server",
                            "version": env!("CARGO_PKG_VERSION"),
                        }
                    }
                }))
            }
            "ping" => Some(json!({
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {}
            })),
            "tools/list" => Some(json!({
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "tools": tool_definitions()
                }
            })),
            "tools/call" => {
                let Some(tool_name) = params.get("name").and_then(Value::as_str) else {
                    return Some(jsonrpc_error(
                        req_id,
                        -32602,
                        "tools/call requires string 'name'",
                    ));
                };
                let args = match params.get("arguments") {
                    None | Some(Value::Null) => json!({}),
                    Some(v @ Value::Object(_)) => v.clone(),
                    Some(_) => {
                        return Some(jsonrpc_error(
                            req_id,
                            -32602,
                            "tools/call 'arguments' must be a JSON object",
                        ));
                    }
                };
                let result = match self.call_tool(tool_name, &args).await {
                    Ok(val) => {
                        let text =
                            serde_json::to_string_pretty(&val).unwrap_or_else(|_| val.to_string());
                        json!({
                            "content": [{ "type": "text", "text": text }],
                            "isError": false,
                        })
                    }
                    Err(e) => {
                        let text = serde_json::to_string_pretty(&e.to_wire_json())
                            .unwrap_or_else(|_| e.to_string());
                        json!({
                            "content": [{ "type": "text", "text": text }],
                            "isError": true,
                        })
                    }
                };
                Some(json!({
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": result,
                }))
            }
            _ => Some(jsonrpc_error(
                req_id,
                -32601,
                format!("Method not found: {method}"),
            )),
        }
    }

    fn resolve_local_relpath(&self, raw_path: &str) -> Result<(RelPath, PathBuf), ApiError> {
        let p = Path::new(raw_path);
        let rel_str = if p.is_absolute() {
            if let Ok(stripped) = p.strip_prefix(&self.dir) {
                stripped.to_string_lossy().replace('\\', "/")
            } else if let Ok(stripped) = p.strip_prefix(&self.dir_canon) {
                stripped.to_string_lossy().replace('\\', "/")
            } else {
                return Err(ApiError::bad_request(
                    "path_outside_dir",
                    format!(
                        "file_path {raw_path:?} is outside MCP workspace dir {}",
                        self.dir.display()
                    ),
                ));
            }
        } else {
            raw_path.trim_start_matches("./").replace('\\', "/")
        };
        let rel = RelPath::parse_writable(&rel_str)?;
        // Reject any symlink component (including leaf symlinks escaping `--dir`)!
        let local = resolve_within_root_no_symlinks(&self.dir_canon, &rel, true)?;
        Ok((rel, local))
    }

    fn collect_deleted_synced_files(&self) -> Vec<String> {
        let mut deleted: Vec<String> = self
            .last_synced_sha
            .keys()
            .filter(|rel| {
                let p = self.dir_canon.join(rel);
                p.symlink_metadata().is_err()
            })
            .cloned()
            .collect();
        deleted.sort();
        deleted
    }

    async fn sync_single_local_file(&mut self, raw_path: &str) -> Result<String, ApiError> {
        let (rel, local) = self.resolve_local_relpath(raw_path)?;
        let rel_str = rel.as_str().to_owned();
        let mut deleted = self.collect_deleted_synced_files();
        if local
            .symlink_metadata()
            .is_ok_and(|m| m.file_type().is_file())
        {
            let safe_path = resolve_within_root_no_symlinks(&self.dir_canon, &rel, false)?;
            let content = fs::read_to_string(&safe_path).map_err(|e| {
                ApiError::bad_request(
                    "read_failed",
                    format!("failed reading local file {}: {e}", safe_path.display()),
                )
            })?;
            let digest = sha256_hex(content.as_bytes());
            let unchanged =
                self.workspace_synced && self.last_synced_sha.get(&rel_str) == Some(&digest);
            deleted.retain(|d| d != &rel_str);
            if !unchanged || !deleted.is_empty() {
                let mut files = BTreeMap::new();
                if !unchanged {
                    files.insert(rel_str.clone(), content);
                }
                self.post_sync(&files, &deleted).await?;
                if !unchanged {
                    self.last_synced_sha.insert(rel_str.clone(), digest);
                }
                for d in &deleted {
                    self.last_synced_sha.remove(d);
                }
            }
        } else if !self.workspace_synced || !deleted.is_empty() {
            self.post_sync(&BTreeMap::new(), &deleted).await?;
            for d in &deleted {
                self.last_synced_sha.remove(d);
            }
        }
        Ok(rel_str)
    }

    async fn sync_modified_lean_files_from_dir(&mut self) -> Result<(), ApiError> {
        let mut to_sync = BTreeMap::new();
        let mut new_shas = Vec::new();
        let mut seen_on_disk = HashSet::new();
        let mut it = walkdir::WalkDir::new(&self.dir_canon)
            .follow_links(false)
            .sort_by_file_name()
            .into_iter();
        while let Some(entry_res) = it.next() {
            let entry =
                entry_res.map_err(|e| ApiError::bad_request("dir_scan_failed", format!("{e}")))?;
            let depth = entry.depth();
            if depth == 0 {
                continue;
            }
            if depth == 1 && matches!(entry.file_name().to_str(), Some(".lake" | ".git")) {
                if entry.file_type().is_dir() {
                    it.skip_current_dir();
                }
                continue;
            }
            if entry.file_type().is_symlink() {
                continue;
            }
            if entry.file_type().is_file()
                && entry
                    .file_name()
                    .to_str()
                    .is_some_and(|n| n.ends_with(".lean") && n != "lakefile.lean")
                && let Ok(rel_os) = entry.path().strip_prefix(&self.dir_canon)
            {
                let rel_str = rel_os.to_string_lossy().replace('\\', "/");
                let Ok(rel_parsed) = RelPath::parse_writable(&rel_str) else {
                    continue;
                };
                let safe_path =
                    resolve_within_root_no_symlinks(&self.dir_canon, &rel_parsed, false)?;
                seen_on_disk.insert(rel_str.clone());
                let content = fs::read_to_string(&safe_path).map_err(|e| {
                    ApiError::bad_request(
                        "read_failed",
                        format!("failed reading {}: {e}", safe_path.display()),
                    )
                })?;
                let digest = sha256_hex(content.as_bytes());
                if !self.workspace_synced || self.last_synced_sha.get(&rel_str) != Some(&digest) {
                    to_sync.insert(rel_str.clone(), content);
                    new_shas.push((rel_str, digest));
                }
            }
        }

        let mut deleted: Vec<String> = self
            .last_synced_sha
            .keys()
            .filter(|k| !seen_on_disk.contains(*k))
            .cloned()
            .collect();
        deleted.sort();

        if !self.workspace_synced || !to_sync.is_empty() || !deleted.is_empty() {
            self.post_sync(&to_sync, &deleted).await?;
            for (k, v) in new_shas {
                self.last_synced_sha.insert(k, v);
            }
            for d in &deleted {
                self.last_synced_sha.remove(d);
            }
        }
        Ok(())
    }

    async fn post_sync(
        &mut self,
        files: &BTreeMap<String, String>,
        deleted_files: &[String],
    ) -> Result<(), ApiError> {
        let mut body = json!({
            "files": files,
            "full": false,
        });
        if let Some(map) = body.as_object_mut() {
            if !self.workspace_synced {
                map.insert("project".to_owned(), json!(self.project));
            }
            if !deleted_files.is_empty() {
                map.insert("deleted_files".to_owned(), json!(deleted_files));
            }
        }
        self.client
            .post(&format!("/v1/workspaces/{}/sync", self.workspace), &body)
            .await?;
        self.workspace_synced = true;
        Ok(())
    }

    async fn call_tool(&mut self, name: &str, args: &Value) -> Result<Value, ApiError> {
        match name {
            "lean_diagnostic_messages" => {
                let fp = req_str(args, "file_path")?;
                let rel = self.sync_single_local_file(fp).await?;
                let timeout_s = opt_f64(args, "timeout_s").unwrap_or(120.0);
                self.client
                    .post(
                        &format!("/v1/workspaces/{}/check", self.workspace),
                        &json!({
                            "files": [rel],
                            "timeout_s": timeout_s,
                            "include_error_goals": true,
                            "max_error_goals": 3,
                        }),
                    )
                    .await
            }
            "lean_goal" => {
                let fp = req_str(args, "file_path")?;
                let line = req_u32(args, "line")?;
                let col = opt_u32(args, "column").or_else(|| opt_u32(args, "col"));
                let timeout_s = opt_f64(args, "timeout_s").unwrap_or(30.0);
                let rel = self.sync_single_local_file(fp).await?;
                let mut body = json!({
                    "file": rel,
                    "line": line,
                    "timeout_s": timeout_s,
                });
                if let (Some(c), Some(map)) = (col, body.as_object_mut()) {
                    map.insert("col".to_owned(), json!(c));
                }
                self.client
                    .post(&format!("/v1/workspaces/{}/goal", self.workspace), &body)
                    .await
            }
            "lean_hover_info" => {
                let fp = req_str(args, "file_path")?;
                let line = req_u32(args, "line")?;
                let col = req_u32_any(args, &["column", "col"])?;
                let timeout_s = opt_f64(args, "timeout_s").unwrap_or(30.0);
                let rel = self.sync_single_local_file(fp).await?;
                self.client
                    .post(
                        &format!("/v1/workspaces/{}/hover", self.workspace),
                        &json!({
                            "file": rel,
                            "line": line,
                            "col": col,
                            "timeout_s": timeout_s,
                        }),
                    )
                    .await
            }
            "lean_definition" => {
                let fp = req_str(args, "file_path")?;
                let line = req_u32(args, "line")?;
                let col = req_u32_any(args, &["column", "col"])?;
                let preview_lines = opt_u32(args, "preview_lines").unwrap_or(15);
                let timeout_s = opt_f64(args, "timeout_s").unwrap_or(30.0);
                let rel = self.sync_single_local_file(fp).await?;
                self.client
                    .post(
                        &format!("/v1/workspaces/{}/definition", self.workspace),
                        &json!({
                            "file": rel,
                            "line": line,
                            "col": col,
                            "preview_lines": preview_lines,
                            "timeout_s": timeout_s,
                        }),
                    )
                    .await
            }
            "lean_build" => {
                self.sync_modified_lean_files_from_dir().await?;
                let targets = opt_str_vec(args, "targets")?;
                let invalidate = opt_str_vec(args, "invalidate")?;
                let mut body = json!({
                    "targets": targets,
                    "old": true,
                    "invalidate_dependents_of": invalidate,
                });
                if let (Some(to), Some(map)) = (opt_f64(args, "timeout_s"), body.as_object_mut()) {
                    map.insert("timeout_s".to_owned(), json!(to));
                }
                self.client
                    .post(&format!("/v1/workspaces/{}/build", self.workspace), &body)
                    .await
            }
            "lean_promote" => {
                let body = match args.get("name").and_then(Value::as_str) {
                    Some(n) if !n.is_empty() => json!({ "name": n }),
                    _ => json!({}),
                };
                self.client
                    .post(&format!("/v1/workspaces/{}/promote", self.workspace), &body)
                    .await
            }
            "lean_rebase" => {
                let layer = req_str(args, "layer")?;
                let resp = self
                    .client
                    .post(
                        &format!("/v1/workspaces/{}/rebase", self.workspace),
                        &json!({ "layer": layer }),
                    )
                    .await?;
                self.last_synced_sha.clear();
                Ok(resp)
            }
            "lean_axioms" => {
                let module = req_str(args, "module")?;
                let declarations = req_str_vec(args, "declarations")?;
                let timeout_s = opt_f64(args, "timeout_s").unwrap_or(60.0);
                self.client
                    .post(
                        &format!("/v1/workspaces/{}/axioms", self.workspace),
                        &json!({
                            "module": module,
                            "declarations": declarations,
                            "timeout_s": timeout_s,
                        }),
                    )
                    .await
            }
            other => Err(ApiError::bad_request(
                "unknown_tool",
                format!("unknown MCP tool: {other}"),
            )),
        }
    }
}

async fn write_json_line<W: AsyncWrite + Unpin>(
    writer: &mut W,
    val: &Value,
) -> Result<(), ApiError> {
    let mut bytes = serde_json::to_vec(val)
        .map_err(|e| ApiError::server_error(500, "mcp_encode_failed", false, format!("{e}")))?;
    bytes.push(b'\n');
    writer
        .write_all(&bytes)
        .await
        .map_err(|e| ApiError::server_error(500, "mcp_write_failed", false, format!("{e}")))?;
    writer
        .flush()
        .await
        .map_err(|e| ApiError::server_error(500, "mcp_write_failed", false, format!("{e}")))?;
    Ok(())
}

fn req_str<'a>(args: &'a Value, key: &str) -> Result<&'a str, ApiError> {
    args.get(key)
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| {
            ApiError::bad_request(
                "invalid_arguments",
                format!("missing required string argument '{key}'"),
            )
        })
}

fn opt_u32(args: &Value, key: &str) -> Option<u32> {
    args.get(key)
        .and_then(Value::as_u64)
        .and_then(|v| u32::try_from(v).ok())
}

fn req_u32(args: &Value, key: &str) -> Result<u32, ApiError> {
    opt_u32(args, key).ok_or_else(|| {
        ApiError::bad_request(
            "invalid_arguments",
            format!("missing required positive integer argument '{key}'"),
        )
    })
}

fn req_u32_any(args: &Value, keys: &[&str]) -> Result<u32, ApiError> {
    for k in keys {
        if let Some(v) = opt_u32(args, k) {
            return Ok(v);
        }
    }
    Err(ApiError::bad_request(
        "invalid_arguments",
        format!("missing required positive integer argument '{}'", keys[0]),
    ))
}

fn opt_f64(args: &Value, key: &str) -> Option<f64> {
    args.get(key)
        .and_then(Value::as_f64)
        .filter(|v| v.is_finite() && *v > 0.0)
}

fn opt_str_vec(args: &Value, key: &str) -> Result<Vec<String>, ApiError> {
    match args.get(key) {
        None | Some(Value::Null) => Ok(Vec::new()),
        Some(Value::Array(arr)) => arr
            .iter()
            .map(|v| {
                v.as_str().map(ToOwned::to_owned).ok_or_else(|| {
                    ApiError::bad_request(
                        "invalid_arguments",
                        format!("argument '{key}' must be an array of strings"),
                    )
                })
            })
            .collect(),
        Some(_) => Err(ApiError::bad_request(
            "invalid_arguments",
            format!("argument '{key}' must be an array of strings"),
        )),
    }
}

fn req_str_vec(args: &Value, key: &str) -> Result<Vec<String>, ApiError> {
    let list = opt_str_vec(args, key)?;
    if list.is_empty() {
        return Err(ApiError::bad_request(
            "invalid_arguments",
            format!("argument '{key}' must be a non-empty array of strings"),
        ));
    }
    Ok(list)
}

/// JSON Schema descriptors for the 8 native `lean-server` MCP tools.
pub fn tool_definitions() -> Value {
    json!([
        {
            "name": "lean_diagnostic_messages",
            "description": "Auto-sync a local Lean file into the persistent workspace and return LSP diagnostics plus error-line tactic goals.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "file_path": { "type": "string", "description": "Path to the Lean file (relative to workspace dir or absolute inside it)." },
                    "timeout_s": { "type": "number", "description": "Optional timeout in seconds (default 120)." }
                },
                "required": ["file_path"]
            }
        },
        {
            "name": "lean_goal",
            "description": "Auto-sync a local Lean file and inspect tactic proof goals at a 1-based line (and optional 1-based column).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "file_path": { "type": "string", "description": "Path to the Lean file." },
                    "line": { "type": "integer", "minimum": 1, "description": "1-based line number." },
                    "column": { "type": "integer", "minimum": 1, "description": "Optional 1-based UTF-16 column number." },
                    "timeout_s": { "type": "number", "description": "Optional timeout in seconds (default 30)." }
                },
                "required": ["file_path", "line"]
            }
        },
        {
            "name": "lean_hover_info",
            "description": "Auto-sync a local Lean file and return type/docstring hover info at a 1-based (line, column).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "file_path": { "type": "string", "description": "Path to the Lean file." },
                    "line": { "type": "integer", "minimum": 1, "description": "1-based line number." },
                    "column": { "type": "integer", "minimum": 1, "description": "1-based UTF-16 column number." },
                    "timeout_s": { "type": "number", "description": "Optional timeout in seconds (default 30)." }
                },
                "required": ["file_path", "line", "column"]
            }
        },
        {
            "name": "lean_definition",
            "description": "Auto-sync a local Lean file and return go-to-definition location(s) with bounded source previews.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "file_path": { "type": "string", "description": "Path to the Lean file." },
                    "line": { "type": "integer", "minimum": 1, "description": "1-based line number." },
                    "column": { "type": "integer", "minimum": 1, "description": "1-based UTF-16 column number." },
                    "preview_lines": { "type": "integer", "minimum": 0, "description": "Optional preview line count (default 15)." },
                    "timeout_s": { "type": "number", "description": "Optional timeout in seconds (default 30)." }
                },
                "required": ["file_path", "line", "column"]
            }
        },
        {
            "name": "lean_build",
            "description": "Auto-sync modified local Lean files and run a Lake build in the persistent workspace.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "targets": { "type": "array", "items": { "type": "string" }, "description": "Lake module/target names to build." },
                    "invalidate": { "type": "array", "items": { "type": "string" }, "description": "Optional modules/files whose reverse-import dependents should be invalidated and rebuilt." },
                    "timeout_s": { "type": "number", "description": "Optional timeout in seconds." }
                }
            }
        },
        {
            "name": "lean_promote",
            "description": "Promote the current workspace into a reusable immutable snapshot layer for other agents to rebase onto.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "name": { "type": "string", "description": "Optional explicit layer name." }
                }
            }
        },
        {
            "name": "lean_rebase",
            "description": "In-place rebase the workspace onto a base or promoted layer while preserving unrelated local overlays and warm FileWorkers.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "layer": { "type": "string", "description": "Target project or promoted layer name." }
                },
                "required": ["layer"]
            }
        },
        {
            "name": "lean_axioms",
            "description": "Inspect kernel axioms used by compiled declarations in a workspace module.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "module": { "type": "string", "description": "Compiled Lean module name." },
                    "declarations": { "type": "array", "items": { "type": "string" }, "minItems": 1, "description": "Declaration names to inspect." },
                    "timeout_s": { "type": "number", "description": "Optional timeout in seconds (default 60)." }
                },
                "required": ["module", "declarations"]
            }
        }
    ])
}
