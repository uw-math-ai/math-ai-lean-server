//! Built-in async HTTP/HTTPS & Unix-socket client (`reqwest`) and benchmark runner
//! powering all `lean-server` CLI subcommands.

use crate::config::{ConnArgs, read_token_file, resolve_token_opt};
use crate::host::utc_now_iso8601;
use crate::sandbox::resolve_within_root_no_symlinks;
use lean_kernel::types::{ApiError, RelPath};
use reqwest::Method;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;
use tokio::sync::Semaphore;

fn env_nonempty(key: &str) -> Option<String> {
    std::env::var(key).ok().filter(|v| !v.is_empty())
}

/// Async HTTP client supporting TCP (`http://`/`https://`) and Unix domain sockets via `reqwest`.
#[derive(Debug, Clone)]
pub struct LeanClient {
    pub url: String,
    pub socket_path: Option<PathBuf>,
    pub token: Option<String>,
    http: reqwest::Client,
}

impl LeanClient {
    pub fn new(
        url: impl Into<String>,
        socket_path: Option<PathBuf>,
        token: Option<String>,
    ) -> Result<Self, ApiError> {
        let mut builder = reqwest::Client::builder();
        if let Some(ref sock) = socket_path {
            builder = builder.unix_socket(sock.clone());
        }
        let http = builder.build().map_err(|e| {
            ApiError::server_error(500, "http_client_init_failed", false, format!("{e}"))
        })?;
        Ok(Self {
            url: url.into().trim_end_matches('/').to_owned(),
            socket_path,
            token,
            http,
        })
    }

    pub fn from_conn(conn: &ConnArgs) -> Result<Self, ApiError> {
        let explicit_token = resolve_token_opt(conn.token.as_deref(), conn.token_file.as_deref())?;
        let token = match explicit_token {
            Some(t) => Some(t),
            None => {
                if let Some(t) = env_nonempty("LEAN_SERVER_TOKEN") {
                    Some(t)
                } else if let Some(path) = env_nonempty("LEAN_SERVER_TOKEN_FILE") {
                    Some(read_token_file(Path::new(&path))?)
                } else {
                    None
                }
            }
        };
        let socket_path = if conn.socket.is_some() {
            conn.socket.clone()
        } else if conn.url.is_some() {
            None
        } else {
            env_nonempty("LEAN_SERVER_SOCKET").map(PathBuf::from)
        };
        let url = conn
            .url
            .clone()
            .or_else(|| env_nonempty("LEAN_SERVER_URL"))
            .unwrap_or_else(|| "http://127.0.0.1:8765".to_owned());

        Self::new(url, socket_path, token)
    }

    pub async fn request_json(
        &self,
        method: Method,
        path: &str,
        body: Option<&Value>,
    ) -> Result<(u16, Value), ApiError> {
        let base = if self.socket_path.is_some() {
            "http://localhost"
        } else {
            self.url.as_str()
        };
        let full_url = format!("{base}{path}");
        let mut req = self.http.request(method, &full_url);
        if let Some(ref tok) = self.token {
            req = req.bearer_auth(tok);
        }
        if let Some(v) = body {
            req = req.json(v);
        }

        let resp = req
            .send()
            .await
            .map_err(|e| ApiError::server_error(503, "request_failed", true, format!("{e}")))?;
        let status = resp.status().as_u16();
        let bytes = resp
            .bytes()
            .await
            .map_err(|e| ApiError::server_error(502, "read_body_failed", true, format!("{e}")))?;
        let json_val: Value = if bytes.is_empty() {
            json!({})
        } else {
            serde_json::from_slice(&bytes)
                .unwrap_or_else(|_| json!({ "raw": String::from_utf8_lossy(&bytes).into_owned() }))
        };

        if status >= 400 {
            let err_obj = json_val.get("error");
            let code = err_obj
                .and_then(|e| e.get("code"))
                .and_then(Value::as_str)
                .unwrap_or("http_error");
            let msg = err_obj
                .and_then(|e| e.get("message"))
                .and_then(Value::as_str)
                .unwrap_or("request failed");
            return Err(ApiError::new(
                status,
                code,
                lean_kernel::types::Blame::Upstream,
                status >= 500,
                msg,
            )
            .with_details(json_val));
        }

        Ok((status, json_val))
    }

    pub async fn get(&self, path: &str) -> Result<Value, ApiError> {
        self.request_json(Method::GET, path, None)
            .await
            .map(|(_, v)| v)
    }

    pub async fn post(&self, path: &str, body: &Value) -> Result<Value, ApiError> {
        self.request_json(Method::POST, path, Some(body))
            .await
            .map(|(_, v)| v)
    }

    pub async fn delete(&self, path: &str) -> Result<Value, ApiError> {
        self.request_json(Method::DELETE, path, None)
            .await
            .map(|(_, v)| v)
    }

    /// Auto-sync any of `rel_files` that currently exist locally on disk into `workspace_id`.
    /// When `project` is `Some`, it is passed along so a brand-new workspace can be created.
    pub async fn sync_local_files(
        &self,
        workspace_id: &str,
        project: Option<&str>,
        rel_files: &[String],
    ) -> Result<usize, ApiError> {
        self.sync_local_files_in_dir(workspace_id, project, None, rel_files)
            .await
    }

    /// Same as [`Self::sync_local_files`], resolving relative paths against `base_dir` if provided.
    /// Rejects any symlink or traversal escaping `base_dir` (or current working directory) via
    /// `resolve_within_root_no_symlinks`.
    pub async fn sync_local_files_in_dir(
        &self,
        workspace_id: &str,
        project: Option<&str>,
        base_dir: Option<&Path>,
        rel_files: &[String],
    ) -> Result<usize, ApiError> {
        let root_raw = match base_dir {
            Some(dir) => dir.to_path_buf(),
            None => std::env::current_dir().map_err(|e| {
                ApiError::bad_request("invalid_dir", format!("cannot resolve current dir: {e}"))
            })?,
        };
        let root_canon = fs::canonicalize(&root_raw).unwrap_or(root_raw);
        let mut files = BTreeMap::new();
        for raw_rel in rel_files {
            let rp = RelPath::parse_writable(raw_rel)?;
            let resolved = resolve_within_root_no_symlinks(&root_canon, &rp, true)?;
            if resolved
                .symlink_metadata()
                .is_ok_and(|m| m.file_type().is_file())
            {
                let content = fs::read_to_string(&resolved).map_err(|e| {
                    ApiError::bad_request(
                        "read_failed",
                        format!("cannot read local file {}: {e}", rp.as_str()),
                    )
                })?;
                files.insert(rp.as_str().to_owned(), content);
            }
        }
        if files.is_empty() {
            return Ok(0);
        }
        let count = files.len();
        let mut body = json!({
            "files": files,
            "full": false,
        });
        if let (Some(proj), Some(map)) = (project, body.as_object_mut()) {
            map.insert("project".to_owned(), json!(proj));
        }
        self.post(&format!("/v1/workspaces/{workspace_id}/sync"), &body)
            .await?;
        Ok(count)
    }
}

/// Returns `true` when `--sync-local` was passed or `LEAN_SERVER_AUTO_SYNC` is truthy (`1`/`true`/`yes`).
pub fn auto_sync_enabled(flag: bool) -> bool {
    if flag {
        return true;
    }
    env_nonempty("LEAN_SERVER_AUTO_SYNC")
        .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true" | "yes"))
}

fn normalize_import_header(raw: &str) -> String {
    let lines: Vec<String> = raw
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|line| {
            if line == "module"
                || line.starts_with("import ")
                || line.starts_with("public import ")
                || line.starts_with("private import ")
                || line.starts_with("meta import ")
            {
                line.to_owned()
            } else {
                format!("import {line}")
            }
        })
        .collect();
    if lines.is_empty() {
        String::new()
    } else {
        format!("{}\n\n", lines.join("\n"))
    }
}

fn make_snippet(header: &str, name: &str, idx: usize) -> String {
    format!("{header}theorem {name} (a b : Nat) : a + b + {idx} = a + b + {idx} := rfl\n")
}

fn percentile(vals: &[f64], pct: f64) -> Option<f64> {
    if vals.is_empty() {
        return None;
    }
    let mut ordered = vals.to_vec();
    ordered.sort_by(f64::total_cmp);
    let rank = ((pct / 100.0) * ordered.len() as f64).ceil() as usize;
    let idx = rank.saturating_sub(1).min(ordered.len() - 1);
    Some((ordered[idx] * 100.0).round() / 100.0)
}

async fn run_probe(client: &LeanClient, project: &str, content: &str, timeout_s: f64) -> Value {
    let t0 = Instant::now();
    let payload = json!({ "project": project, "content": content, "timeout_s": timeout_s });
    match client.post("/v1/check", &payload).await {
        Ok(resp) => json!({
            "ok": resp.get("ok").and_then(Value::as_bool).unwrap_or(false),
            "cached": resp.get("cached").and_then(Value::as_bool).unwrap_or(false),
            "wall_ms": (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0,
            "lsp_ms": resp.get("lsp_elapsed_ms").or_else(|| resp.get("elapsed_ms")).and_then(Value::as_f64),
            "status": 200,
            "error": Value::Null,
        }),
        Err(e) => json!({
            "ok": false,
            "cached": false,
            "wall_ms": (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0,
            "lsp_ms": Value::Null,
            "status": e.status,
            "error": e.message,
        }),
    }
}

/// Run single-stream latency probes + multi-concurrency sweep against a running server.
pub async fn run_benchmark(
    client: &LeanClient,
    project: &str,
    import_header: &str,
    levels: &[usize],
    checks_per_level: usize,
    timeout_s: f64,
) -> Result<Value, ApiError> {
    if levels.is_empty() || levels.contains(&0) || checks_per_level == 0 {
        return Err(ApiError::bad_request(
            "invalid_benchmark_args",
            "concurrency levels and checks_per_level must be positive",
        ));
    }
    let header = normalize_import_header(import_header);
    let nonce = &uuid::Uuid::new_v4().simple().to_string()[..8];
    let health_snapshot = client.get("/v1/health").await.unwrap_or_else(|_| json!({}));

    let cold_src = make_snippet(&header, &format!("bench_cold_{nonce}"), 1);
    let inc_src = make_snippet(&header, &format!("bench_inc_{nonce}"), 2);
    let probes = json!({
        "cold": run_probe(client, project, &cold_src, timeout_s).await,
        "incremental": run_probe(client, project, &inc_src, timeout_s).await,
        "cache_hit": run_probe(client, project, &inc_src, timeout_s).await,
    });

    let mut sweep = Vec::with_capacity(levels.len());
    for &conc in levels {
        let sem = Arc::new(Semaphore::new(conc));
        let t_start = Instant::now();
        let mut handles = Vec::with_capacity(checks_per_level);
        for i in 0..checks_per_level {
            let c = client.clone();
            let proj = project.to_owned();
            let src = make_snippet(&header, &format!("bench_c{conc}_{i}_{nonce}"), i + 10);
            let s = Arc::clone(&sem);
            handles.push(tokio::spawn(async move {
                let _p = s.acquire_owned().await.ok();
                run_probe(&c, &proj, &src, timeout_s).await
            }));
        }
        let (mut wall_ms, mut lsp_ms) = (Vec::new(), Vec::new());
        let (mut ok_count, mut err_count, mut c503) = (0usize, 0usize, 0usize);
        for h in handles {
            if let Ok(res) = h.await {
                if let Some(w) = res.get("wall_ms").and_then(Value::as_f64) {
                    wall_ms.push(w);
                }
                if let Some(l) = res.get("lsp_ms").and_then(Value::as_f64) {
                    lsp_ms.push(l);
                }
                if res.get("ok").and_then(Value::as_bool).unwrap_or(false) {
                    ok_count += 1;
                } else {
                    err_count += 1;
                    if res.get("status").and_then(Value::as_u64) == Some(503) {
                        c503 += 1;
                    }
                }
            }
        }
        let wall_total_s = t_start.elapsed().as_secs_f64().max(1e-6);
        let post_health = client.get("/v1/health").await.unwrap_or_else(|_| json!({}));
        sweep.push(json!({
            "concurrency": conc,
            "total_checks": checks_per_level,
            "ok_count": ok_count,
            "error_count": err_count,
            "http_503_count": c503,
            "wall_total_s": (wall_total_s * 1000.0).round() / 1000.0,
            "throughput_checks_per_min": (((ok_count as f64 / wall_total_s) * 60.0) * 100.0).round() / 100.0,
            "wall_ms_p50": percentile(&wall_ms, 50.0),
            "wall_ms_p95": percentile(&wall_ms, 95.0),
            "lsp_ms_p50": percentile(&lsp_ms, 50.0),
            "lsp_ms_p95": percentile(&lsp_ms, 95.0),
            "peak_process_pss_gb": post_health.get("process_pss_gb"),
        }));
    }

    Ok(json!({
        "timestamp": utc_now_iso8601(),
        "project": project,
        "import_header": header.trim(),
        "checks_per_level": checks_per_level,
        "concurrency_levels": levels,
        "health_snapshot": health_snapshot,
        "probes": probes,
        "sweep": sweep,
    }))
}

pub fn format_benchmark_markdown(report: &Value) -> String {
    let mut out = String::new();
    let proj = report
        .get("project")
        .and_then(Value::as_str)
        .unwrap_or("unknown");
    out.push_str(&format!("## `lean-server` Benchmark — `{proj}`\n\n"));
    out.push_str(&format!(
        "- **Timestamp:** {}\n",
        report
            .get("timestamp")
            .and_then(Value::as_str)
            .unwrap_or("-")
    ));
    out.push_str("\n| Probe | OK | Cached | Wall (ms) | LSP (ms) |\n");
    out.push_str("| :--- | :---: | :---: | ---: | ---: |\n");
    for (key, label) in [
        ("cold", "Cold"),
        ("incremental", "Incremental"),
        ("cache_hit", "Cache hit"),
    ] {
        if let Some(p) = report.get("probes").and_then(|v| v.get(key)) {
            let yn = |k| {
                if p.get(k).and_then(Value::as_bool).unwrap_or(false) {
                    "yes"
                } else {
                    "no"
                }
            };
            out.push_str(&format!(
                "| {label} | {} | {} | {} | {} |\n",
                yn("ok"),
                yn("cached"),
                p.get("wall_ms")
                    .map(Value::to_string)
                    .unwrap_or_else(|| "-".to_owned()),
                p.get("lsp_ms")
                    .map(Value::to_string)
                    .unwrap_or_else(|| "-".to_owned()),
            ));
        }
    }
    out.push_str(
        "\n| Concurrency | OK / Total | Throughput (checks/min) | Wall p50 / p95 (ms) |\n",
    );
    out.push_str("| ---: | :---: | ---: | ---: |\n");
    if let Some(arr) = report.get("sweep").and_then(Value::as_array) {
        for row in arr {
            out.push_str(&format!(
                "| {} | {}/{} | {} | {} / {} |\n",
                row.get("concurrency").unwrap_or(&json!("-")),
                row.get("ok_count").unwrap_or(&json!(0)),
                row.get("total_checks").unwrap_or(&json!(0)),
                row.get("throughput_checks_per_min").unwrap_or(&json!("-")),
                row.get("wall_ms_p50").unwrap_or(&json!("-")),
                row.get("wall_ms_p95").unwrap_or(&json!("-")),
            ));
        }
    }
    out
}
