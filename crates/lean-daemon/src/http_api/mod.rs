//! Axum HTTP/1.1 router over TCP and Unix domain socket with constant-time Bearer auth,
//! 64 MiB `DefaultBodyLimit`, and exact wire parity for all `lean-server` & `lean-klone` routes.

mod handlers_ephemeral;
mod handlers_workspace;
mod middleware;

pub use middleware::{AppState, MAX_HTTP_BODY_BYTES, api_error_response};

use crate::engine::LeanEngine;
use axum::Router;
use axum::extract::DefaultBodyLimit;
use axum::middleware as axum_middleware;
use axum::routing::{delete, get, post};
use handlers_ephemeral::{
    h_admin_drain, h_admin_shutdown, h_batch_check, h_blobs, h_ephemeral_check,
    h_ephemeral_definition, h_ephemeral_goal, h_ephemeral_hover, h_health, h_layer_delete,
    h_layer_warm, h_projects, h_workspaces,
};
use handlers_workspace::{
    h_cancel_build, h_get_build, h_ws_analyze, h_ws_axioms, h_ws_build, h_ws_builds, h_ws_check,
    h_ws_definition, h_ws_delete, h_ws_goal, h_ws_hover, h_ws_promote, h_ws_rebase, h_ws_sync,
};
use lean_kernel::types::ApiError;
use middleware::bearer_auth_middleware;
use std::fs;
use std::net::SocketAddr;
use std::os::unix::fs::{FileTypeExt, PermissionsExt};
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Duration;
use tokio::net::{TcpListener, UnixListener};
use tokio::sync::watch;
use tokio::task::JoinSet;

const HTTP_SHUTDOWN_TIMEOUT: Duration = Duration::from_secs(10);

/// Build the full Axum `Router` with 64 MiB `DefaultBodyLimit` and optional constant-time Bearer auth.
pub fn build_router(state: AppState) -> Router {
    Router::new()
        .route("/v1/health", get(h_health))
        .route("/v1/status", get(h_health))
        .route("/v1/projects", get(h_projects))
        .route("/v1/layers", get(h_projects))
        .route("/v1/workspaces", get(h_workspaces))
        .route("/v1/blobs", post(h_blobs))
        .route("/v1/check", post(h_ephemeral_check))
        .route("/v1/ephemeral/check", post(h_ephemeral_check))
        .route("/v1/goal", post(h_ephemeral_goal))
        .route("/v1/ephemeral/goal", post(h_ephemeral_goal))
        .route("/v1/hover", post(h_ephemeral_hover))
        .route("/v1/ephemeral/hover", post(h_ephemeral_hover))
        .route("/v1/definition", post(h_ephemeral_definition))
        .route("/v1/ephemeral/definition", post(h_ephemeral_definition))
        .route("/v1/batch/check", post(h_batch_check))
        .route("/v1/layers/{name}/warm", post(h_layer_warm))
        .route("/v1/projects/{name}/warm", post(h_layer_warm))
        .route("/v1/workspaces/{id}/sync", post(h_ws_sync))
        .route("/v1/workspaces/{id}/rebase", post(h_ws_rebase))
        .route("/v1/workspaces/{id}/check", post(h_ws_check))
        .route("/v1/workspaces/{id}/goal", post(h_ws_goal))
        .route("/v1/workspaces/{id}/hover", post(h_ws_hover))
        .route("/v1/workspaces/{id}/definition", post(h_ws_definition))
        .route("/v1/workspaces/{id}/analyze", post(h_ws_analyze))
        .route("/v1/workspaces/{id}/build", post(h_ws_build))
        .route("/v1/workspaces/{id}/builds", post(h_ws_builds))
        .route("/v1/workspaces/{id}/axioms", post(h_ws_axioms))
        .route("/v1/workspaces/{id}/promote", post(h_ws_promote))
        .route("/v1/workspaces/{id}/promote-layer", post(h_ws_promote))
        .route("/v1/workspaces/{id}", delete(h_ws_delete))
        .route("/v1/layers/{name}", delete(h_layer_delete))
        .route("/v1/builds/{build_id}", get(h_get_build))
        .route("/v1/builds/{build_id}", delete(h_cancel_build))
        .route("/v1/admin/drain", post(h_admin_drain))
        .route("/v1/admin/shutdown", post(h_admin_shutdown))
        .layer(axum_middleware::from_fn_with_state(
            state.clone(),
            bearer_auth_middleware,
        ))
        .layer(DefaultBodyLimit::max(MAX_HTTP_BODY_BYTES))
        .with_state(state)
}

/// Bind TCP and/or Unix domain socket (`0o600`) listeners and serve until SIGTERM/SIGINT or `/v1/admin/shutdown`.
pub async fn serve_http(
    engine: Arc<LeanEngine>,
    host: Option<&str>,
    port: Option<u16>,
    socket_path: Option<PathBuf>,
    bearer_token: Option<String>,
) -> Result<(), ApiError> {
    let (shutdown_tx, mut shutdown_rx) = watch::channel(false);
    let state = AppState {
        engine: Arc::clone(&engine),
        bearer_token: bearer_token.map(|t| Arc::new(t.into_bytes())),
        shutdown_tx: shutdown_tx.clone(),
    };
    let router = build_router(state);

    let mut endpoints = Vec::new();
    let tcp_listener = if let (Some(h), Some(p)) = (host, port) {
        if !(socket_path.is_some() && h.is_empty() && p == 0) {
            let addr: SocketAddr = format!("{h}:{p}").parse().map_err(|e| {
                ApiError::bad_request(
                    "invalid_bind_addr",
                    format!("invalid host:port {h}:{p}: {e}"),
                )
            })?;
            let listener = TcpListener::bind(addr).await.map_err(|e| {
                ApiError::server_error(500, "bind_failed", false, format!("TCP bind failed: {e}"))
            })?;
            let local = listener.local_addr().ok();
            if let Some(la) = local {
                endpoints.push(format!("http://{la}"));
            }
            Some(listener)
        } else {
            None
        }
    } else {
        None
    };

    let unix_listener = if let Some(ref sock_p) = socket_path {
        if let Some(parent) = sock_p.parent() {
            fs::create_dir_all(parent).map_err(|e| {
                ApiError::server_error(500, "socket_bind_failed", false, format!("{e}"))
            })?;
        }
        match fs::symlink_metadata(sock_p) {
            Ok(meta) => {
                if meta.file_type().is_socket() {
                    fs::remove_file(sock_p).map_err(|e| {
                        ApiError::server_error(
                            500,
                            "socket_bind_failed",
                            false,
                            format!(
                                "failed removing stale Unix socket {}: {e}",
                                sock_p.display()
                            ),
                        )
                    })?;
                } else {
                    return Err(ApiError::bad_request(
                        "socket_path_exists",
                        format!("refusing to unlink non-socket path at {}", sock_p.display()),
                    ));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(ApiError::server_error(
                    500,
                    "socket_bind_failed",
                    false,
                    format!("failed inspecting socket path {}: {e}", sock_p.display()),
                ));
            }
        }
        let listener = UnixListener::bind(sock_p).map_err(|e| {
            ApiError::server_error(
                500,
                "socket_bind_failed",
                false,
                format!("Unix socket bind failed at {}: {e}", sock_p.display()),
            )
        })?;
        let _ = fs::set_permissions(sock_p, fs::Permissions::from_mode(0o600));
        endpoints.push(sock_p.to_string_lossy().into_owned());
        Some(listener)
    } else {
        None
    };

    let proj_names: Vec<String> = engine
        .config
        .projects
        .iter()
        .map(|p| p.name.as_str().to_owned())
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
                    .expect("failed to install SIGTERM handler");
            tokio::select! {
                _ = ctrl_c => {}
                _ = sigterm.recv() => {}
            }
        }
        #[cfg(not(unix))]
        {
            let _ = ctrl_c.await;
        }
        let _ = sig_tx.send(true);
    });

    let mut handles = JoinSet::new();
    if let Some(listener) = tcp_listener {
        let app = router.clone();
        let mut rx = shutdown_rx.clone();
        handles.spawn(async move {
            let _ = axum::serve(listener, app)
                .with_graceful_shutdown(async move {
                    while !*rx.borrow() {
                        if rx.changed().await.is_err() {
                            break;
                        }
                    }
                })
                .await;
        });
    }
    if let Some(listener) = unix_listener {
        let app = router;
        let mut rx = shutdown_rx.clone();
        handles.spawn(async move {
            let _ = axum::serve(listener, app)
                .with_graceful_shutdown(async move {
                    while !*rx.borrow() {
                        if rx.changed().await.is_err() {
                            break;
                        }
                    }
                })
                .await;
        });
    }

    while !*shutdown_rx.borrow() {
        if shutdown_rx.changed().await.is_err() {
            break;
        }
    }
    sig_handle.abort();
    // Immediately mark engine draining so new requests receive 503 while listeners finish.
    let _ = engine.drain();

    // Bound HTTP graceful shutdown so stuck keep-alive/long requests never blow past Slurm/systemd stop windows.
    let drain_res = tokio::time::timeout(HTTP_SHUTDOWN_TIMEOUT, async {
        while handles.join_next().await.is_some() {}
    })
    .await;
    if drain_res.is_err() {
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
