//! Shared HTTP state, constant-time Bearer auth middleware, typed `ApiJson<T>` extractor,
//! and response formatting.

use crate::engine::LeanEngine;
use axum::Json;
use axum::body::Body;
use axum::extract::rejection::JsonRejection;
use axum::extract::{FromRequest, Request as AxumRequest, State};
use axum::http::{HeaderValue, Request, StatusCode, header};
use axum::middleware::Next;
use axum::response::{IntoResponse, Response};
use lean_kernel::types::ApiError;
use serde::Deserialize;
use serde::de::DeserializeOwned;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::sync::Arc;
use subtle::ConstantTimeEq;
use tokio::sync::watch;

/// Maximum HTTP request body size (64 MiB -> `413 Payload Too Large`).
pub const MAX_HTTP_BODY_BYTES: usize = 64 * 1024 * 1024;

#[derive(Clone)]
pub struct AppState {
    pub engine: Arc<LeanEngine>,
    pub bearer_token: Option<Arc<Vec<u8>>>,
    pub shutdown_tx: watch::Sender<bool>,
}

/// Convert `ApiError` into a wire-format Axum JSON response.
pub fn api_error_response(err: ApiError) -> Response {
    let status = StatusCode::from_u16(err.status).unwrap_or(StatusCode::INTERNAL_SERVER_ERROR);
    let mut resp = (status, Json(err.to_wire_json())).into_response();
    if status == StatusCode::UNAUTHORIZED {
        resp.headers_mut()
            .insert(header::WWW_AUTHENTICATE, HeaderValue::from_static("Bearer"));
    }
    resp
}

/// Axum response wrapper around `ApiError` so handlers can use `?` directly.
pub(super) struct HttpErr(pub ApiError);

impl From<ApiError> for HttpErr {
    fn from(err: ApiError) -> Self {
        Self(err)
    }
}

impl IntoResponse for HttpErr {
    fn into_response(self) -> Response {
        api_error_response(self.0)
    }
}

pub(super) type ApiResult = Result<(StatusCode, Json<Value>), HttpErr>;

pub(super) fn ok_json(v: Value) -> ApiResult {
    Ok((StatusCode::OK, Json(v)))
}

pub(super) fn status_json(code: u16, v: Value) -> ApiResult {
    let st = StatusCode::from_u16(code).unwrap_or(StatusCode::OK);
    Ok((st, Json(v)))
}

/// Typed `serde` JSON extractor converting Axum rejections into structured `ApiError` responses.
pub(super) struct ApiJson<T>(pub T);

impl<S, T> FromRequest<S> for ApiJson<T>
where
    S: Send + Sync,
    T: DeserializeOwned,
{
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
                Err(ApiError::new(
                    status,
                    code,
                    lean_kernel::types::Blame::Client,
                    false,
                    rej.body_text(),
                )
                .into())
            }
        }
    }
}

/// Flattened `project` / `base_layer` / `layer` alias fields with conflict detection.
#[derive(Debug, Default, Deserialize)]
pub(super) struct ProjectRef {
    pub project: Option<String>,
    pub base_layer: Option<String>,
    pub layer: Option<String>,
}

impl ProjectRef {
    pub fn resolve_optional(&self) -> Result<Option<String>, ApiError> {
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

    pub fn resolve_required(&self) -> Result<String, ApiError> {
        self.resolve_optional()?.ok_or_else(|| {
            ApiError::bad_request(
                "invalid_request",
                "missing required field 'project' (or 'base_layer')",
            )
        })
    }
}

pub(super) fn check_pos_timeout(val: Option<f64>, default: f64) -> Result<f64, ApiError> {
    let n = val.unwrap_or(default);
    if !n.is_finite() || n <= 0.0 {
        return Err(ApiError::bad_request(
            "invalid_request",
            "field \"timeout_s\" must be a positive number",
        ));
    }
    Ok(n)
}

pub(super) fn check_opt_pos_timeout(val: Option<f64>) -> Result<Option<f64>, ApiError> {
    val.map(|n| check_pos_timeout(Some(n), n)).transpose()
}

pub(super) async fn bearer_auth_middleware(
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
        let authorized = supplied.is_some_and(|got| {
            bool::from(Sha256::digest(got).ct_eq(&Sha256::digest(expected.as_slice())))
        });
        if !authorized {
            return api_error_response(ApiError::new(
                401,
                "unauthorized",
                lean_kernel::types::Blame::Client,
                false,
                "missing or invalid bearer token",
            ));
        }
    }
    next.run(req).await
}
