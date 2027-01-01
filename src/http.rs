//! Axum HTTP/1.1 router over TCP + Unix domain socket, constant-time Bearer auth,
//! and built-in `LeanClient` + `bench` runner.

use crate::engine::LeanEngine;
use crate::lean::{ApiError, Blame, OneBasedCol, OneBasedLine, RelPath, WorkspaceId};
use crate::overlay::resolve_within_root_no_symlinks;
use crate::sandbox::utc_now_iso8601;
use crate::{read_token_file, resolve_token_opt};
use axum::body::Body;
use axum::extract::rejection::JsonRejection;
use axum::extract::{
    DefaultBodyLimit, FromRequest, Path as AxumPath, Request as AxumRequest, State,
};
use axum::http::{HeaderValue, Request, StatusCode, header};
use axum::middleware::{self, Next};
use axum::response::{IntoResponse, Response};
use axum::routing::{delete, get, post};
use axum::{Json, Router};
use reqwest::Method;
use serde::Deserialize;
use serde::de::DeserializeOwned;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::net::SocketAddr;
use std::os::unix::fs::{FileTypeExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant};
use tokio::net::{TcpListener, UnixListener};
use tokio::sync::{Semaphore, watch};
use tokio::task::JoinSet;

pub const MAX_HTTP_BODY_BYTES: usize = 64 * 1024 * 1024;
const HTTP_SHUTDOWN_TIMEOUT: Duration = Duration::from_secs(10);

#[derive(Clone)]
pub struct AppState {
    pub engine: Arc<LeanEngine>,
    pub bearer_token: Option<Arc<Vec<u8>>>,
    pub shutdown_tx: watch::Sender<bool>,
}

fn ct_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

pub fn api_error_response(err: ApiError) -> Response {
    let status = StatusCode::from_u16(err.status).unwrap_or(StatusCode::INTERNAL_SERVER_ERROR);
    let mut resp = (status, Json(err.to_wire_json())).into_response();
    if status == StatusCode::UNAUTHORIZED {
        resp.headers_mut()
            .insert(header::WWW_AUTHENTICATE, HeaderValue::from_static("Bearer"));
    }
    resp
}

struct HttpErr(ApiError);
impl From<ApiError> for HttpErr {
    fn from(e: ApiError) -> Self {
        Self(e)
    }
}
impl IntoResponse for HttpErr {
    fn into_response(self) -> Response {
        api_error_response(self.0)
    }
}

type ApiResult = Result<(StatusCode, Json<Value>), HttpErr>;
fn ok_json(v: Value) -> ApiResult {
    Ok((StatusCode::OK, Json(v)))
}

struct ApiJson<T>(T);

impl<S: Send + Sync, T: DeserializeOwned> FromRequest<S> for ApiJson<T> {
    type Rejection = HttpErr;
    async fn from_request(req: AxumRequest, state: &S) -> Result<Self, Self::Rejection> {
        match Json::<T>::from_request(req, state).await {
            Ok(Json(val)) => Ok(Self(val)),
            Err(rej) => {
                let (status, code) = match &rej {
                    JsonRejection::BytesRejection(b)
                        if b.status() == StatusCode::PAYLOAD_TOO_LARGE =>
                    {
                        (413, "payload_too_large")
                    }
                    JsonRejection::JsonDataError(_) => (400, "invalid_request"),
                    _ => (rej.status().as_u16(), "invalid_json"),
                };
                Err(ApiError::new(status, code, Blame::Client, false, rej.body_text()).into())
            }
        }
    }
}

#[derive(Debug, Default, Deserialize)]
struct ProjectRef {
    project: Option<String>,
    base_layer: Option<String>,
    layer: Option<String>,
}

impl ProjectRef {
    fn resolve_optional(&self) -> Result<Option<String>, ApiError> {
        let vals: Vec<&str> = [
            self.project.as_deref(),
            self.base_layer.as_deref(),
            self.layer.as_deref(),
        ]
        .into_iter()
        .flatten()
        .collect();
        if vals.is_empty() {
            return Ok(None);
        }
        if vals.iter().any(|&v| v != vals[0]) {
            return Err(ApiError::bad_request(
                "invalid_request",
                "conflicting 'project'/'base_layer'/'layer' fields",
            ));
        }
        Ok(Some(vals[0].to_owned()))
    }

    fn resolve_required(&self) -> Result<String, ApiError> {
        self.resolve_optional()?.ok_or_else(|| {
            ApiError::bad_request("invalid_request", "missing required field 'project'")
        })
    }
}

fn check_pos_timeout(val: Option<f64>, default: f64) -> Result<f64, ApiError> {
    let n = val.unwrap_or(default);
    if !n.is_finite() || n <= 0.0 {
        return Err(ApiError::bad_request(
            "invalid_request",
            "timeout_s must be positive",
        ));
    }
    Ok(n)
}

async fn bearer_auth_middleware(
    State(state): State<AppState>,
    req: Request<Body>,
    next: Next,
) -> Response {
    if let Some(ref expected) = state.bearer_token {
        let supplied = req
            .headers()
            .get(header::AUTHORIZATION)
            .and_then(|h| h.to_str().ok())
            .and_then(|s| {
                let (scheme, tok) = s.split_once(' ')?;
                scheme
                    .eq_ignore_ascii_case("bearer")
                    .then(|| tok.trim().as_bytes())
            });
        let ok = supplied.is_some_and(|got| {
            ct_eq_bytes(&Sha256::digest(got), &Sha256::digest(expected.as_slice()))
        });
        if !ok {
            return api_error_response(ApiError::new(
                401,
                "unauthorized",
                Blame::Client,
                false,
                "missing or invalid bearer token",
            ));
        }
    }
    next.run(req).await
}

// ── Request payloads & handlers ─────────────────────────────────────────────

#[derive(Deserialize)]
struct EphemeralCheckReq {
    #[serde(flatten)]
    project: ProjectRef,
    content: String,
    file: Option<String>,
    timeout_s: Option<f64>,
    include_error_goals: Option<bool>,
    max_error_goals: Option<u32>,
}

#[derive(Deserialize)]
struct EphemeralGoalReq {
    #[serde(flatten)]
    project: ProjectRef,
    content: String,
    file: Option<String>,
    line: u32,
    col: Option<u32>,
    timeout_s: Option<f64>,
}

#[derive(Deserialize)]
struct WsSyncReq {
    #[serde(flatten)]
    project: ProjectRef,
    files: Option<BTreeMap<String, String>>,
    deleted_files: Option<Vec<String>>,
    restore_to_base: Option<Vec<String>>,
    full: Option<bool>,
}

#[derive(Deserialize)]
struct WsCheckReq {
    files: Option<Vec<String>>,
    timeout_s: Option<f64>,
    include_error_goals: Option<bool>,
    max_error_goals: Option<u32>,
}

#[derive(Deserialize)]
struct WsGoalReq {
    file: String,
    line: u32,
    col: Option<u32>,
    timeout_s: Option<f64>,
}

#[derive(Deserialize)]
struct WsBuildReq {
    targets: Option<Vec<String>>,
    old: Option<bool>,
    timeout_s: Option<f64>,
    invalidate_dependents_of: Option<Vec<String>>,
}

#[derive(Deserialize)]
struct WsAxiomsReq {
    module: String,
    declarations: Vec<String>,
    timeout_s: Option<f64>,
}

#[derive(Deserialize)]
struct WsPromoteReq {
    name: Option<String>,
}

async fn h_health(State(st): State<AppState>) -> ApiResult {
    ok_json(st.engine.health().await)
}

async fn h_projects(State(st): State<AppState>) -> ApiResult {
    ok_json(st.engine.list_projects())
}

async fn h_workspaces(State(st): State<AppState>) -> ApiResult {
    ok_json(st.engine.list_workspaces())
}

async fn h_ephemeral_check(
    State(st): State<AppState>,
    ApiJson(req): ApiJson<EphemeralCheckReq>,
) -> ApiResult {
    let project = req.project.resolve_required()?;
    let timeout = check_pos_timeout(req.timeout_s, 120.0)?;
    ok_json(
        st.engine
            .check_ephemeral(
                &project,
                &req.content,
                req.file.as_deref().unwrap_or("Scratch.lean"),
                timeout,
                req.include_error_goals.unwrap_or(false),
                req.max_error_goals.unwrap_or(3) as usize,
            )
            .await?,
    )
}

async fn h_ephemeral_goal(
    State(st): State<AppState>,
    ApiJson(req): ApiJson<EphemeralGoalReq>,
) -> ApiResult {
    let project = req.project.resolve_required()?;
    let line = OneBasedLine::new(req.line)?;
    let col = req.col.map(OneBasedCol::new).transpose()?;
    let timeout = check_pos_timeout(req.timeout_s, 30.0)?;
    ok_json(
        st.engine
            .goal_ephemeral(
                &project,
                &req.content,
                req.file.as_deref().unwrap_or("Scratch.lean"),
                line,
                col,
                timeout,
            )
            .await?,
    )
}

async fn h_ws_sync(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<WsSyncReq>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let project = req.project.resolve_optional()?;
    ok_json(
        st.engine
            .sync_workspace_inline(
                &ws_id,
                project.as_deref(),
                &req.files.unwrap_or_default(),
                &req.deleted_files.unwrap_or_default(),
                &req.restore_to_base.unwrap_or_default(),
                req.full.unwrap_or(false),
            )
            .await?,
    )
}

async fn h_ws_rebase(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<ProjectRef>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let target = req.resolve_required()?;
    ok_json(st.engine.rebase_workspace(ws_id.as_str(), &target).await?)
}

async fn h_ws_check(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<WsCheckReq>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let timeout = check_pos_timeout(req.timeout_s, 120.0)?;
    ok_json(
        st.engine
            .check_workspace(
                ws_id.as_str(),
                &req.files.unwrap_or_default(),
                timeout,
                req.include_error_goals.unwrap_or(false),
                req.max_error_goals.unwrap_or(3) as usize,
            )
            .await?,
    )
}

async fn h_ws_goal(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<WsGoalReq>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let line = OneBasedLine::new(req.line)?;
    let col = req.col.map(OneBasedCol::new).transpose()?;
    let timeout = check_pos_timeout(req.timeout_s, 30.0)?;
    ok_json(
        st.engine
            .goal_workspace(ws_id.as_str(), &req.file, line, col, timeout)
            .await?,
    )
}

async fn h_ws_build(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<WsBuildReq>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let timeout = req
        .timeout_s
        .map(|t| check_pos_timeout(Some(t), t))
        .transpose()?;
    ok_json(
        st.engine
            .build_workspace(
                ws_id.as_str(),
                req.targets.unwrap_or_default(),
                req.old.unwrap_or(true),
                timeout,
                req.invalidate_dependents_of,
            )
            .await?,
    )
}

async fn h_ws_axioms(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<WsAxiomsReq>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let timeout = check_pos_timeout(req.timeout_s, 60.0)?;
    ok_json(
        st.engine
            .axioms_workspace(ws_id.as_str(), &req.module, &req.declarations, timeout)
            .await?,
    )
}

async fn h_ws_promote(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<WsPromoteReq>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    ok_json(
        st.engine
            .promote_workspace(ws_id.as_str(), req.name.as_deref())
            .await?,
    )
}

async fn h_ws_delete(State(st): State<AppState>, AxumPath(id): AxumPath<String>) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    ok_json(st.engine.delete_workspace(ws_id.as_str()).await?)
}

async fn h_layer_delete(State(st): State<AppState>, AxumPath(name): AxumPath<String>) -> ApiResult {
    ok_json(st.engine.delete_layer(&name).await?)
}

async fn h_admin_shutdown(State(st): State<AppState>) -> ApiResult {
    st.engine.begin_drain();
    let _ = st.shutdown_tx.send(true);
    ok_json(json!({ "ok": true, "shutting_down": true }))
}

pub fn build_router(state: AppState) -> Router {
    Router::new()
        .route("/v1/health", get(h_health))
        .route("/v1/projects", get(h_projects))
        .route("/v1/layers", get(h_projects))
        .route("/v1/workspaces", get(h_workspaces))
        .route("/v1/check", post(h_ephemeral_check))
        .route("/v1/ephemeral/check", post(h_ephemeral_check))
        .route("/v1/goal", post(h_ephemeral_goal))
        .route("/v1/ephemeral/goal", post(h_ephemeral_goal))
        .route("/v1/workspaces/{id}/sync", post(h_ws_sync))
        .route("/v1/workspaces/{id}/rebase", post(h_ws_rebase))
        .route("/v1/workspaces/{id}/check", post(h_ws_check))
        .route("/v1/workspaces/{id}/goal", post(h_ws_goal))
        .route("/v1/workspaces/{id}/build", post(h_ws_build))
        .route("/v1/workspaces/{id}/axioms", post(h_ws_axioms))
        .route("/v1/workspaces/{id}/promote", post(h_ws_promote))
        .route("/v1/workspaces/{id}/promote-layer", post(h_ws_promote))
        .route("/v1/workspaces/{id}", delete(h_ws_delete))
        .route("/v1/layers/{name}", delete(h_layer_delete))
        .route("/v1/admin/shutdown", post(h_admin_shutdown))
        .layer(middleware::from_fn_with_state(
            state.clone(),
            bearer_auth_middleware,
        ))
        .layer(DefaultBodyLimit::max(MAX_HTTP_BODY_BYTES))
        .with_state(state)
}

pub async fn serve_http(
    engine: Arc<LeanEngine>,
    host: Option<&str>,
    port: Option<u16>,
    socket_path: Option<PathBuf>,
    bearer_token: Option<String>,
) -> Result<(), ApiError> {
    let (shutdown_tx, mut shutdown_rx) = watch::channel(false);
    let router = build_router(AppState {
        engine: Arc::clone(&engine),
        bearer_token: bearer_token.map(|t| Arc::new(t.into_bytes())),
        shutdown_tx: shutdown_tx.clone(),
    });

    let mut endpoints = Vec::new();
    let tcp_listener = if let (Some(h), Some(p)) = (host, port)
        && !(socket_path.is_some() && h.is_empty() && p == 0)
    {
        let addr: SocketAddr = format!("{h}:{p}").parse().map_err(|e| {
            ApiError::bad_request("invalid_bind_addr", format!("invalid {h}:{p}: {e}"))
        })?;
        let l = TcpListener::bind(addr).await.map_err(|e| {
            ApiError::server_error(500, "bind_failed", false, format!("TCP bind failed: {e}"))
        })?;
        if let Ok(la) = l.local_addr() {
            endpoints.push(format!("http://{la}"));
        }
        Some(l)
    } else {
        None
    };

    let unix_listener = if let Some(ref sock_p) = socket_path {
        if let Some(parent) = sock_p.parent() {
            fs::create_dir_all(parent).map_err(|e| {
                ApiError::server_error(500, "socket_bind_failed", false, format!("{e}"))
            })?;
        }
        if let Ok(meta) = fs::symlink_metadata(sock_p) {
            if meta.file_type().is_socket() {
                fs::remove_file(sock_p).map_err(|e| {
                    ApiError::server_error(500, "socket_bind_failed", false, format!("{e}"))
                })?;
            } else {
                return Err(ApiError::bad_request(
                    "socket_path_exists",
                    format!("refusing to unlink non-socket path {}", sock_p.display()),
                ));
            }
        }
        let l = UnixListener::bind(sock_p).map_err(|e| {
            ApiError::server_error(500, "socket_bind_failed", false, format!("{e}"))
        })?;
        let _ = fs::set_permissions(sock_p, fs::Permissions::from_mode(0o600));
        endpoints.push(sock_p.to_string_lossy().into_owned());
        Some(l)
    } else {
        None
    };

    let proj_names: Vec<&str> = engine
        .config
        .projects
        .iter()
        .map(|p| p.name.as_str())
        .collect();
    println!(
        "lean-server listening on {} | projects: {}",
        endpoints.join(" and "),
        if proj_names.is_empty() {
            "(none)".to_owned()
        } else {
            proj_names.join(", ")
        }
    );

    let sig_tx = shutdown_tx.clone();
    let sig_handle = tokio::spawn(async move {
        let ctrl_c = tokio::signal::ctrl_c();
        #[cfg(unix)]
        {
            let mut sigterm =
                tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate())
                    .expect("SIGTERM handler");
            tokio::select! { _ = ctrl_c => {}, _ = sigterm.recv() => {} }
        }
        #[cfg(not(unix))]
        let _ = ctrl_c.await;
        let _ = sig_tx.send(true);
    });

    let mut handles = JoinSet::new();
    if let Some(l) = tcp_listener {
        let (app, mut rx) = (router.clone(), shutdown_rx.clone());
        handles.spawn(async move {
            let _ = axum::serve(l, app)
                .with_graceful_shutdown(async move {
                    while !*rx.borrow() && rx.changed().await.is_ok() {}
                })
                .await;
        });
    }
    if let Some(l) = unix_listener {
        let mut rx = shutdown_rx.clone();
        handles.spawn(async move {
            let _ = axum::serve(l, router)
                .with_graceful_shutdown(async move {
                    while !*rx.borrow() && rx.changed().await.is_ok() {}
                })
                .await;
        });
    }

    while !*shutdown_rx.borrow() && shutdown_rx.changed().await.is_ok() {}
    sig_handle.abort();
    engine.begin_drain();
    if tokio::time::timeout(HTTP_SHUTDOWN_TIMEOUT, async {
        while handles.join_next().await.is_some() {}
    })
    .await
    .is_err()
    {
        handles.abort_all();
        while handles.join_next().await.is_some() {}
    }
    if let Some(ref sock_p) = socket_path
        && fs::symlink_metadata(sock_p).is_ok_and(|m| m.file_type().is_socket())
    {
        let _ = fs::remove_file(sock_p);
    }
    engine.shutdown().await;
    Ok(())
}

// ── Async HTTP/Unix-socket Client & Benchmark ───────────────────────────────

fn env_nonempty(key: &str) -> Option<String> {
    std::env::var(key).ok().filter(|v| !v.is_empty())
}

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

    pub fn from_env_or_args(
        url_arg: Option<String>,
        socket_arg: Option<PathBuf>,
        token_arg: Option<String>,
        token_file_arg: Option<PathBuf>,
    ) -> Result<Self, ApiError> {
        let explicit_tok = resolve_token_opt(token_arg.as_deref(), token_file_arg.as_deref())?;
        let token = match explicit_tok {
            Some(t) => Some(t),
            None => {
                if let Some(t) = env_nonempty("LEAN_SERVER_TOKEN") {
                    Some(t)
                } else if let Some(p) = env_nonempty("LEAN_SERVER_TOKEN_FILE") {
                    Some(read_token_file(Path::new(&p))?)
                } else {
                    None
                }
            }
        };
        let socket_path = if socket_arg.is_some() {
            socket_arg
        } else if url_arg.is_some() {
            None
        } else {
            env_nonempty("LEAN_SERVER_SOCKET").map(PathBuf::from)
        };
        let url = url_arg
            .or_else(|| env_nonempty("LEAN_SERVER_URL"))
            .unwrap_or_else(|| "http://127.0.0.1:8765".to_owned());
        Self::new(url, socket_path, token)
    }

    pub async fn request_json(
        &self,
        method: Method,
        path: &str,
        body: Option<&Value>,
    ) -> Result<Value, ApiError> {
        let base = if self.socket_path.is_some() {
            "http://localhost"
        } else {
            self.url.as_str()
        };
        let mut req = self.http.request(method, format!("{base}{path}"));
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
        let val: Value = if bytes.is_empty() {
            json!({})
        } else {
            serde_json::from_slice(&bytes)
                .unwrap_or_else(|_| json!({ "raw": String::from_utf8_lossy(&bytes).into_owned() }))
        };
        if status >= 400 {
            let e = val.get("error");
            return Err(ApiError::new(
                status,
                e.and_then(|v| v.get("code"))
                    .and_then(Value::as_str)
                    .unwrap_or("http_error"),
                Blame::Upstream,
                status >= 500,
                e.and_then(|v| v.get("message"))
                    .and_then(Value::as_str)
                    .unwrap_or("request failed"),
            )
            .with_details(val));
        }
        Ok(val)
    }

    pub async fn get(&self, path: &str) -> Result<Value, ApiError> {
        self.request_json(Method::GET, path, None).await
    }

    pub async fn post(&self, path: &str, body: &Value) -> Result<Value, ApiError> {
        self.request_json(Method::POST, path, Some(body)).await
    }

    pub async fn delete(&self, path: &str) -> Result<Value, ApiError> {
        self.request_json(Method::DELETE, path, None).await
    }

    pub async fn sync_local_files(
        &self,
        workspace_id: &str,
        project: Option<&str>,
        rel_files: &[String],
    ) -> Result<usize, ApiError> {
        let cwd = std::env::current_dir()
            .map_err(|e| ApiError::bad_request("invalid_dir", format!("{e}")))?;
        let root = fs::canonicalize(&cwd).unwrap_or(cwd);
        let mut files = BTreeMap::new();
        for raw_rel in rel_files {
            let rp = RelPath::parse_writable(raw_rel)?;
            let resolved = resolve_within_root_no_symlinks(&root, &rp, true)?;
            if resolved
                .symlink_metadata()
                .is_ok_and(|m| m.file_type().is_file())
            {
                let content = fs::read_to_string(&resolved).map_err(|e| {
                    ApiError::bad_request(
                        "read_failed",
                        format!("cannot read {}: {e}", rp.as_str()),
                    )
                })?;
                files.insert(rp.as_str().to_owned(), content);
            }
        }
        if files.is_empty() {
            return Ok(0);
        }
        let n = files.len();
        let mut body = json!({ "files": files, "full": false });
        if let (Some(p), Some(m)) = (project, body.as_object_mut()) {
            m.insert("project".into(), json!(p));
        }
        self.post(&format!("/v1/workspaces/{workspace_id}/sync"), &body)
            .await?;
        Ok(n)
    }
}

pub fn auto_sync_enabled(flag: bool) -> bool {
    flag || env_nonempty("LEAN_SERVER_AUTO_SYNC")
        .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true" | "yes"))
}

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
    let header_lines: Vec<String> = import_header
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| {
            if l == "module"
                || l.starts_with("import ")
                || l.starts_with("public import ")
                || l.starts_with("private import ")
                || l.starts_with("meta import ")
            {
                l.to_owned()
            } else {
                format!("import {l}")
            }
        })
        .collect();
    let header = if header_lines.is_empty() {
        String::new()
    } else {
        format!("{}\n\n", header_lines.join("\n"))
    };
    let nonce = &uuid::Uuid::new_v4().simple().to_string()[..8];
    let mk = |name: String, idx: usize| {
        format!("{header}theorem {name} (a b : Nat) : a + b + {idx} = a + b + {idx} := rfl\n")
    };
    let probe = move |c: LeanClient, p: String, src: String| async move {
        let t0 = Instant::now();
        let ms = |t: Instant| (t.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0;
        match c
            .post(
                "/v1/check",
                &json!({ "project": p, "content": src, "timeout_s": timeout_s }),
            )
            .await
        {
            Ok(r) => json!({
                "ok": r.get("ok").and_then(Value::as_bool).unwrap_or(false),
                "cached": r.get("cached").and_then(Value::as_bool).unwrap_or(false),
                "wall_ms": ms(t0),
                "lsp_ms": r.get("lsp_elapsed_ms").or_else(|| r.get("elapsed_ms")).and_then(Value::as_f64),
            }),
            Err(e) => {
                json!({ "ok": false, "cached": false, "wall_ms": ms(t0), "error": e.message })
            }
        }
    };

    let inc_src = mk(format!("bench_inc_{nonce}"), 2);
    let probes = json!({
        "cold": probe(client.clone(), project.to_owned(), mk(format!("bench_cold_{nonce}"), 1)).await,
        "incremental": probe(client.clone(), project.to_owned(), inc_src.clone()).await,
        "cache_hit": probe(client.clone(), project.to_owned(), inc_src).await,
    });

    let mut sweep = Vec::with_capacity(levels.len());
    for &conc in levels {
        let sem = Arc::new(Semaphore::new(conc));
        let t0 = Instant::now();
        let mut handles = Vec::with_capacity(checks_per_level);
        for i in 0..checks_per_level {
            let (c, p, s) = (client.clone(), project.to_owned(), Arc::clone(&sem));
            let src = mk(format!("bench_c{conc}_{i}_{nonce}"), i + 10);
            handles.push(tokio::spawn(async move {
                let _p = s.acquire_owned().await.ok();
                probe(c, p, src).await
            }));
        }
        let (mut walls, mut ok_count) = (Vec::new(), 0usize);
        for h in handles {
            if let Ok(r) = h.await {
                if let Some(w) = r.get("wall_ms").and_then(Value::as_f64) {
                    walls.push(w);
                }
                if r.get("ok").and_then(Value::as_bool).unwrap_or(false) {
                    ok_count += 1;
                }
            }
        }
        walls.sort_by(f64::total_cmp);
        let pct = |p: f64| -> Option<f64> {
            (!walls.is_empty()).then(|| {
                let idx = (((p / 100.0) * walls.len() as f64).ceil() as usize)
                    .saturating_sub(1)
                    .min(walls.len() - 1);
                walls[idx]
            })
        };
        let wall_s = t0.elapsed().as_secs_f64().max(1e-6);
        sweep.push(json!({
            "concurrency": conc,
            "total_checks": checks_per_level,
            "ok_count": ok_count,
            "wall_total_s": (wall_s * 1000.0).round() / 1000.0,
            "throughput_checks_per_min": (((ok_count as f64 / wall_s) * 60.0) * 100.0).round() / 100.0,
            "wall_ms_p50": pct(50.0),
            "wall_ms_p95": pct(95.0),
        }));
    }
    Ok(json!({
        "timestamp": utc_now_iso8601(),
        "project": project,
        "probes": probes,
        "sweep": sweep,
    }))
}
