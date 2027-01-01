//! Native stdio JSON-RPC 2.0 MCP server (`lean-server mcp`) exposing 6 Lean workspace tools:
//! `lean_diagnostic_messages`, `lean_goal`, `lean_build`, `lean_promote`, `lean_rebase`, `lean_axioms`.

use crate::http::LeanClient;
use crate::lean::{ApiError, RelPath, Sha256Hex, sha256_hex};
use crate::overlay::resolve_within_root_no_symlinks;
use serde_json::{Value, json};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use tokio::io::{AsyncBufRead, AsyncBufReadExt, AsyncWrite, AsyncWriteExt, BufReader};

const SUPPORTED_VERSIONS: &[&str] = &["2024-11-05", "2025-03-26", "2025-06-18"];
const LATEST_VERSION: &str = "2025-06-18";
const MAX_LINE_BYTES: usize = 64 * 1024 * 1024;

fn rpc_err(id: Value, code: i64, msg: impl Into<String>) -> Value {
    json!({ "jsonrpc": "2.0", "id": id, "error": { "code": code, "message": msg.into() } })
}

pub struct McpServer {
    client: LeanClient,
    project: String,
    workspace: String,
    dir: PathBuf,
    dir_canon: PathBuf,
    synced: bool,
    last_sha: HashMap<String, Sha256Hex>,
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
            synced: false,
            last_sha: HashMap::new(),
        }
    }

    pub async fn run_stdio(self) -> Result<(), ApiError> {
        self.serve_io(BufReader::new(tokio::io::stdin()), tokio::io::stdout())
            .await
    }

    pub async fn serve_io<R: AsyncBufRead + Unpin, W: AsyncWrite + Unpin>(
        mut self,
        mut reader: R,
        mut writer: W,
    ) -> Result<(), ApiError> {
        let mut line = String::new();
        loop {
            line.clear();
            let n = reader.read_line(&mut line).await.map_err(|e| {
                ApiError::server_error(500, "mcp_read_failed", false, format!("{e}"))
            })?;
            if n == 0 {
                break;
            }
            if line.len() > MAX_LINE_BYTES {
                write_line(&mut writer, &rpc_err(Value::Null, -32600, "line too large")).await?;
                continue;
            }
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            let msg: Value = match serde_json::from_str(trimmed) {
                Ok(v) => v,
                Err(e) => {
                    write_line(
                        &mut writer,
                        &rpc_err(Value::Null, -32700, format!("Parse error: {e}")),
                    )
                    .await?;
                    continue;
                }
            };
            if let Some(resp) = self.handle_message(&msg).await {
                write_line(&mut writer, &resp).await?;
            }
        }
        Ok(())
    }

    pub async fn handle_message(&mut self, msg: &Value) -> Option<Value> {
        let Some(obj) = msg.as_object() else {
            return Some(rpc_err(Value::Null, -32600, "expected JSON object"));
        };
        if !obj.contains_key("method") && (obj.contains_key("result") || obj.contains_key("error"))
        {
            return None;
        }
        let id_opt = obj.get("id").cloned();
        if obj.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
            return Some(rpc_err(
                id_opt.unwrap_or(Value::Null),
                -32600,
                "jsonrpc must be 2.0",
            ));
        }
        let Some(method) = obj.get("method").and_then(Value::as_str) else {
            return Some(rpc_err(
                id_opt.unwrap_or(Value::Null),
                -32600,
                "missing method",
            ));
        };
        let params = obj.get("params").cloned().unwrap_or_else(|| json!({}));
        let req_id = id_opt?;

        match method {
            "initialize" => {
                let ver = params
                    .get("protocolVersion")
                    .and_then(Value::as_str)
                    .filter(|v| SUPPORTED_VERSIONS.contains(v))
                    .unwrap_or(LATEST_VERSION);
                Some(json!({
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": {
                        "protocolVersion": ver,
                        "capabilities": { "tools": {} },
                        "serverInfo": { "name": "lean-server", "version": env!("CARGO_PKG_VERSION") }
                    }
                }))
            }
            "ping" => Some(json!({ "jsonrpc": "2.0", "id": req_id, "result": {} })),
            "tools/list" => Some(json!({
                "jsonrpc": "2.0",
                "id": req_id,
                "result": { "tools": tool_definitions() }
            })),
            "tools/call" => {
                let Some(tool) = params.get("name").and_then(Value::as_str) else {
                    return Some(rpc_err(req_id, -32602, "tools/call requires string 'name'"));
                };
                let args = params
                    .get("arguments")
                    .cloned()
                    .unwrap_or_else(|| json!({}));
                let result = match self.call_tool(tool, &args).await {
                    Ok(v) => json!({
                        "content": [{ "type": "text", "text": serde_json::to_string_pretty(&v).unwrap_or_else(|_| v.to_string()) }],
                        "isError": false,
                    }),
                    Err(e) => json!({
                        "content": [{ "type": "text", "text": serde_json::to_string_pretty(&e.to_wire_json()).unwrap_or_else(|_| e.to_string()) }],
                        "isError": true,
                    }),
                };
                Some(json!({ "jsonrpc": "2.0", "id": req_id, "result": result }))
            }
            _ => Some(rpc_err(
                req_id,
                -32601,
                format!("Method not found: {method}"),
            )),
        }
    }

    fn resolve_local(&self, raw: &str) -> Result<(RelPath, PathBuf), ApiError> {
        let p = Path::new(raw);
        let rel_str = if p.is_absolute() {
            p.strip_prefix(&self.dir)
                .or_else(|_| p.strip_prefix(&self.dir_canon))
                .map_err(|_| {
                    ApiError::bad_request(
                        "path_outside_dir",
                        format!("{raw:?} is outside {}", self.dir.display()),
                    )
                })?
                .to_string_lossy()
                .replace('\\', "/")
        } else {
            raw.trim_start_matches("./").replace('\\', "/")
        };
        let rel = RelPath::parse_writable(&rel_str)?;
        let local = resolve_within_root_no_symlinks(&self.dir_canon, &rel, true)?;
        Ok((rel, local))
    }

    async fn post_sync(
        &mut self,
        files: &BTreeMap<String, String>,
        deleted: &[String],
    ) -> Result<(), ApiError> {
        let mut body = json!({ "files": files, "full": false });
        if let Some(m) = body.as_object_mut() {
            if !self.synced {
                m.insert("project".into(), json!(self.project));
            }
            if !deleted.is_empty() {
                m.insert("deleted_files".into(), json!(deleted));
            }
        }
        self.client
            .post(&format!("/v1/workspaces/{}/sync", self.workspace), &body)
            .await?;
        self.synced = true;
        Ok(())
    }

    async fn sync_single(&mut self, raw: &str) -> Result<String, ApiError> {
        let (rel, local) = self.resolve_local(raw)?;
        let rel_str = rel.as_str().to_owned();
        let mut deleted: Vec<String> = self
            .last_sha
            .keys()
            .filter(|r| self.dir_canon.join(r).symlink_metadata().is_err())
            .cloned()
            .collect();
        deleted.sort();

        if local
            .symlink_metadata()
            .is_ok_and(|m| m.file_type().is_file())
        {
            let safe = resolve_within_root_no_symlinks(&self.dir_canon, &rel, false)?;
            let content = fs::read_to_string(&safe).map_err(|e| {
                ApiError::bad_request(
                    "read_failed",
                    format!("cannot read {}: {e}", safe.display()),
                )
            })?;
            let digest = sha256_hex(content.as_bytes());
            let unchanged = self.synced && self.last_sha.get(&rel_str) == Some(&digest);
            deleted.retain(|d| d != &rel_str);
            if !unchanged || !deleted.is_empty() {
                let mut files = BTreeMap::new();
                if !unchanged {
                    files.insert(rel_str.clone(), content);
                }
                self.post_sync(&files, &deleted).await?;
                if !unchanged {
                    self.last_sha.insert(rel_str.clone(), digest);
                }
                for d in &deleted {
                    self.last_sha.remove(d);
                }
            }
        } else if !self.synced || !deleted.is_empty() {
            self.post_sync(&BTreeMap::new(), &deleted).await?;
            for d in &deleted {
                self.last_sha.remove(d);
            }
        }
        Ok(rel_str)
    }

    async fn sync_dir(&mut self) -> Result<(), ApiError> {
        let (mut to_sync, mut new_shas, mut seen) = (BTreeMap::new(), Vec::new(), HashSet::new());
        let mut it = walkdir::WalkDir::new(&self.dir_canon)
            .follow_links(false)
            .sort_by_file_name()
            .into_iter();
        while let Some(res) = it.next() {
            let e = res.map_err(|e| ApiError::bad_request("dir_scan_failed", format!("{e}")))?;
            if e.depth() == 0 {
                continue;
            }
            if e.depth() == 1 && matches!(e.file_name().to_str(), Some(".lake" | ".git")) {
                if e.file_type().is_dir() {
                    it.skip_current_dir();
                }
                continue;
            }
            if e.file_type().is_file()
                && e.file_name()
                    .to_str()
                    .is_some_and(|n| n.ends_with(".lean") && n != "lakefile.lean")
                && let Ok(rel_os) = e.path().strip_prefix(&self.dir_canon)
            {
                let rel_str = rel_os.to_string_lossy().replace('\\', "/");
                let Ok(rp) = RelPath::parse_writable(&rel_str) else {
                    continue;
                };
                let safe = resolve_within_root_no_symlinks(&self.dir_canon, &rp, false)?;
                seen.insert(rel_str.clone());
                let content = fs::read_to_string(&safe).map_err(|e| {
                    ApiError::bad_request("read_failed", format!("{}: {e}", safe.display()))
                })?;
                let d = sha256_hex(content.as_bytes());
                if !self.synced || self.last_sha.get(&rel_str) != Some(&d) {
                    to_sync.insert(rel_str.clone(), content);
                    new_shas.push((rel_str, d));
                }
            }
        }
        let mut deleted: Vec<String> = self
            .last_sha
            .keys()
            .filter(|k| !seen.contains(*k))
            .cloned()
            .collect();
        deleted.sort();
        if !self.synced || !to_sync.is_empty() || !deleted.is_empty() {
            self.post_sync(&to_sync, &deleted).await?;
            for (k, v) in new_shas {
                self.last_sha.insert(k, v);
            }
            for d in &deleted {
                self.last_sha.remove(d);
            }
        }
        Ok(())
    }

    async fn call_tool(&mut self, name: &str, args: &Value) -> Result<Value, ApiError> {
        let req_str = |k: &str| {
            args.get(k)
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| ApiError::bad_request("invalid_arguments", format!("missing '{k}'")))
        };
        let opt_f64 = |k: &str| {
            args.get(k)
                .and_then(Value::as_f64)
                .filter(|v| v.is_finite() && *v > 0.0)
        };
        let opt_strs = |k: &str| -> Result<Vec<String>, ApiError> {
            match args.get(k) {
                None | Some(Value::Null) => Ok(Vec::new()),
                Some(Value::Array(a)) => a
                    .iter()
                    .map(|v| {
                        v.as_str().map(ToOwned::to_owned).ok_or_else(|| {
                            ApiError::bad_request(
                                "invalid_arguments",
                                format!("'{k}' must be string[]"),
                            )
                        })
                    })
                    .collect(),
                _ => Err(ApiError::bad_request(
                    "invalid_arguments",
                    format!("'{k}' must be string[]"),
                )),
            }
        };

        match name {
            "lean_diagnostic_messages" => {
                let rel = self.sync_single(req_str("file_path")?).await?;
                self.client
                    .post(
                        &format!("/v1/workspaces/{}/check", self.workspace),
                        &json!({
                            "files": [rel],
                            "timeout_s": opt_f64("timeout_s").unwrap_or(120.0),
                            "include_error_goals": true,
                            "max_error_goals": 3,
                        }),
                    )
                    .await
            }
            "lean_goal" => {
                let rel = self.sync_single(req_str("file_path")?).await?;
                let line = args
                    .get("line")
                    .and_then(Value::as_u64)
                    .and_then(|v| u32::try_from(v).ok())
                    .ok_or_else(|| ApiError::bad_request("invalid_arguments", "missing 'line'"))?;
                let col = args
                    .get("column")
                    .or_else(|| args.get("col"))
                    .and_then(Value::as_u64)
                    .and_then(|v| u32::try_from(v).ok());
                let mut body = json!({
                    "file": rel,
                    "line": line,
                    "timeout_s": opt_f64("timeout_s").unwrap_or(30.0),
                });
                if let (Some(c), Some(m)) = (col, body.as_object_mut()) {
                    m.insert("col".into(), json!(c));
                }
                self.client
                    .post(&format!("/v1/workspaces/{}/goal", self.workspace), &body)
                    .await
            }
            "lean_build" => {
                self.sync_dir().await?;
                let mut body = json!({
                    "targets": opt_strs("targets")?,
                    "old": true,
                    "invalidate_dependents_of": opt_strs("invalidate")?,
                });
                if let (Some(to), Some(m)) = (opt_f64("timeout_s"), body.as_object_mut()) {
                    m.insert("timeout_s".into(), json!(to));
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
                let layer = req_str("layer")?;
                let resp = self
                    .client
                    .post(
                        &format!("/v1/workspaces/{}/rebase", self.workspace),
                        &json!({ "layer": layer }),
                    )
                    .await?;
                self.last_sha.clear();
                Ok(resp)
            }
            "lean_axioms" => {
                let decls = opt_strs("declarations")?;
                if decls.is_empty() {
                    return Err(ApiError::bad_request(
                        "invalid_arguments",
                        "'declarations' must be non-empty",
                    ));
                }
                self.client
                    .post(
                        &format!("/v1/workspaces/{}/axioms", self.workspace),
                        &json!({
                            "module": req_str("module")?,
                            "declarations": decls,
                            "timeout_s": opt_f64("timeout_s").unwrap_or(60.0),
                        }),
                    )
                    .await
            }
            other => Err(ApiError::bad_request(
                "unknown_tool",
                format!("unknown tool: {other}"),
            )),
        }
    }
}

async fn write_line<W: AsyncWrite + Unpin>(w: &mut W, v: &Value) -> Result<(), ApiError> {
    let mut b = serde_json::to_vec(v)
        .map_err(|e| ApiError::server_error(500, "mcp_encode_failed", false, format!("{e}")))?;
    b.push(b'\n');
    w.write_all(&b)
        .await
        .map_err(|e| ApiError::server_error(500, "mcp_write_failed", false, format!("{e}")))?;
    w.flush()
        .await
        .map_err(|e| ApiError::server_error(500, "mcp_write_failed", false, format!("{e}")))
}

pub fn tool_definitions() -> Value {
    json!([
        {
            "name": "lean_diagnostic_messages",
            "description": "Auto-sync a local Lean file and return LSP diagnostics plus error-line tactic goals.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "file_path": { "type": "string" },
                    "timeout_s": { "type": "number" }
                },
                "required": ["file_path"]
            }
        },
        {
            "name": "lean_goal",
            "description": "Auto-sync a local Lean file and inspect tactic proof goals at a 1-based line (and optional column).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "file_path": { "type": "string" },
                    "line": { "type": "integer", "minimum": 1 },
                    "column": { "type": "integer", "minimum": 1 },
                    "timeout_s": { "type": "number" }
                },
                "required": ["file_path", "line"]
            }
        },
        {
            "name": "lean_build",
            "description": "Auto-sync modified Lean files and run a Lake build in the persistent workspace.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "targets": { "type": "array", "items": { "type": "string" } },
                    "invalidate": { "type": "array", "items": { "type": "string" } },
                    "timeout_s": { "type": "number" }
                }
            }
        },
        {
            "name": "lean_promote",
            "description": "Promote the workspace into a reusable immutable layer.",
            "inputSchema": {
                "type": "object",
                "properties": { "name": { "type": "string" } }
            }
        },
        {
            "name": "lean_rebase",
            "description": "In-place rebase the workspace onto a base or promoted layer.",
            "inputSchema": {
                "type": "object",
                "properties": { "layer": { "type": "string" } },
                "required": ["layer"]
            }
        },
        {
            "name": "lean_axioms",
            "description": "Inspect kernel axioms for declarations in a compiled module.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "module": { "type": "string" },
                    "declarations": { "type": "array", "items": { "type": "string" } },
                    "timeout_s": { "type": "number" }
                },
                "required": ["module", "declarations"]
            }
        }
    ])
}
