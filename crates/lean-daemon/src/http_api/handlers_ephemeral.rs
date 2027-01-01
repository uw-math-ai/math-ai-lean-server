//! HTTP handlers for health, listing, blobs, ephemeral checks/queries, batch checks, layers, and admin endpoints.

use super::middleware::{
    ApiJson, ApiResult, AppState, ProjectRef, check_pos_timeout, ok_json, status_json,
};
use axum::extract::{Path as AxumPath, State};
use lean_kernel::types::{OneBasedCol, OneBasedLine};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::BTreeMap;

#[derive(Deserialize)]
pub(super) struct BlobsReq {
    blobs: BTreeMap<String, String>,
}

#[derive(Deserialize)]
pub(super) struct EphemeralCheckReq {
    #[serde(flatten)]
    project: ProjectRef,
    content: String,
    file: Option<String>,
    timeout_s: Option<f64>,
    include_error_goals: Option<bool>,
    max_error_goals: Option<u32>,
}

#[derive(Deserialize)]
pub(super) struct EphemeralGoalReq {
    #[serde(flatten)]
    project: ProjectRef,
    content: String,
    file: Option<String>,
    line: u32,
    col: Option<u32>,
    timeout_s: Option<f64>,
}

#[derive(Deserialize)]
pub(super) struct EphemeralPosReq {
    #[serde(flatten)]
    project: ProjectRef,
    content: String,
    file: Option<String>,
    line: u32,
    col: u32,
    preview_lines: Option<u32>,
    timeout_s: Option<f64>,
}

#[derive(Deserialize)]
pub(super) struct BatchCheckReq {
    #[serde(flatten)]
    project: ProjectRef,
    items: Vec<Value>,
    timeout_s: Option<f64>,
    max_workers: Option<u32>,
}

#[derive(Deserialize)]
pub(super) struct WarmReq {
    imports: Option<Vec<String>>,
    content: Option<String>,
    count: Option<u32>,
    wait: Option<bool>,
    file: Option<String>,
    timeout_s: Option<f64>,
}

pub(super) async fn h_health(State(st): State<AppState>) -> ApiResult {
    ok_json(st.engine.health().await)
}

pub(super) async fn h_projects(State(st): State<AppState>) -> ApiResult {
    ok_json(st.engine.list_projects())
}

pub(super) async fn h_workspaces(State(st): State<AppState>) -> ApiResult {
    ok_json(st.engine.list_workspaces())
}

pub(super) async fn h_blobs(
    State(st): State<AppState>,
    ApiJson(req): ApiJson<BlobsReq>,
) -> ApiResult {
    ok_json(st.engine.store_blobs(&req.blobs)?)
}

pub(super) async fn h_ephemeral_check(
    State(st): State<AppState>,
    ApiJson(req): ApiJson<EphemeralCheckReq>,
) -> ApiResult {
    let project = req.project.resolve_required()?;
    let timeout_s = check_pos_timeout(req.timeout_s, 120.0)?;
    ok_json(
        st.engine
            .check_ephemeral(
                &project,
                &req.content,
                req.file.as_deref().unwrap_or("Scratch.lean"),
                timeout_s,
                req.include_error_goals.unwrap_or(false),
                req.max_error_goals.unwrap_or(3) as usize,
            )
            .await?,
    )
}

pub(super) async fn h_ephemeral_goal(
    State(st): State<AppState>,
    ApiJson(req): ApiJson<EphemeralGoalReq>,
) -> ApiResult {
    let project = req.project.resolve_required()?;
    let line = OneBasedLine::new(req.line)?;
    let col = req.col.map(OneBasedCol::new).transpose()?;
    let timeout_s = check_pos_timeout(req.timeout_s, 30.0)?;
    ok_json(
        st.engine
            .goal_ephemeral(
                &project,
                &req.content,
                req.file.as_deref().unwrap_or("Scratch.lean"),
                line,
                col,
                timeout_s,
            )
            .await?,
    )
}

pub(super) async fn h_ephemeral_hover(
    State(st): State<AppState>,
    ApiJson(req): ApiJson<EphemeralPosReq>,
) -> ApiResult {
    let project = req.project.resolve_required()?;
    let line = OneBasedLine::new(req.line)?;
    let col = OneBasedCol::new(req.col)?;
    let timeout_s = check_pos_timeout(req.timeout_s, 30.0)?;
    ok_json(
        st.engine
            .hover_ephemeral(
                &project,
                &req.content,
                req.file.as_deref().unwrap_or("Scratch.lean"),
                line,
                col,
                timeout_s,
            )
            .await?,
    )
}

pub(super) async fn h_ephemeral_definition(
    State(st): State<AppState>,
    ApiJson(req): ApiJson<EphemeralPosReq>,
) -> ApiResult {
    let project = req.project.resolve_required()?;
    let line = OneBasedLine::new(req.line)?;
    let col = OneBasedCol::new(req.col)?;
    let timeout_s = check_pos_timeout(req.timeout_s, 30.0)?;
    ok_json(
        st.engine
            .definition_ephemeral(
                &project,
                &req.content,
                req.file.as_deref().unwrap_or("Scratch.lean"),
                line,
                col,
                req.preview_lines.unwrap_or(15) as usize,
                timeout_s,
            )
            .await?,
    )
}

pub(super) async fn h_batch_check(
    State(st): State<AppState>,
    ApiJson(req): ApiJson<BatchCheckReq>,
) -> ApiResult {
    let project = req.project.resolve_required()?;
    let timeout_s = check_pos_timeout(req.timeout_s, 120.0)?;
    ok_json(
        st.engine
            .batch_check(
                &project,
                &req.items,
                timeout_s,
                req.max_workers.map(|n| n as usize),
            )
            .await?,
    )
}

pub(super) async fn h_layer_warm(
    State(st): State<AppState>,
    AxumPath(name): AxumPath<String>,
    ApiJson(req): ApiJson<WarmReq>,
) -> ApiResult {
    let timeout_s = check_pos_timeout(req.timeout_s, 120.0)?;
    let (code, payload) = st
        .engine
        .warm_layer(
            &name,
            req.imports.as_deref(),
            req.content.as_deref(),
            req.count.unwrap_or(1) as usize,
            req.wait.unwrap_or(false),
            req.file.as_deref().unwrap_or("Scratch.lean"),
            timeout_s,
        )
        .await?;
    status_json(code, payload)
}

pub(super) async fn h_layer_delete(
    State(st): State<AppState>,
    AxumPath(name): AxumPath<String>,
) -> ApiResult {
    ok_json(st.engine.delete_layer(&name).await?)
}

pub(super) async fn h_admin_drain(State(st): State<AppState>) -> ApiResult {
    ok_json(st.engine.drain())
}

pub(super) async fn h_admin_shutdown(State(st): State<AppState>) -> ApiResult {
    let _ = st.engine.drain();
    let _ = st.shutdown_tx.send(true);
    ok_json(json!({ "ok": true, "shutting_down": true }))
}
