//! HTTP handlers for persistent workspaces and workspace builds.

use super::middleware::{
    ApiJson, ApiResult, AppState, ProjectRef, check_opt_pos_timeout, check_pos_timeout, ok_json,
    status_json,
};
use axum::extract::{Path as AxumPath, Query, State};
use lean_kernel::types::{ApiError, OneBasedCol, OneBasedLine, WorkspaceId};
use serde::Deserialize;
use std::collections::BTreeMap;

#[derive(Deserialize)]
pub(super) struct WsSyncReq {
    #[serde(flatten)]
    project: ProjectRef,
    files: Option<BTreeMap<String, String>>,
    manifest: Option<BTreeMap<String, String>>,
    base_manifest_sha256: Option<String>,
    delta_manifest: Option<BTreeMap<String, String>>,
    blobs: Option<BTreeMap<String, String>>,
    deleted_files: Option<Vec<String>>,
    restore_to_base: Option<Vec<String>>,
    full: Option<bool>,
}

#[derive(Deserialize)]
pub(super) struct WsCheckReq {
    files: Option<Vec<String>>,
    timeout_s: Option<f64>,
    include_error_goals: Option<bool>,
    max_error_goals: Option<u32>,
}

#[derive(Deserialize)]
pub(super) struct WsGoalReq {
    file: String,
    line: u32,
    col: Option<u32>,
    timeout_s: Option<f64>,
}

#[derive(Deserialize)]
pub(super) struct WsPosReq {
    file: String,
    line: u32,
    col: u32,
    preview_lines: Option<u32>,
    timeout_s: Option<f64>,
}

#[derive(Deserialize)]
pub(super) struct WsAnalyzeReq {
    files: Option<Vec<String>>,
    changed_files: Option<Vec<String>>,
}

#[derive(Deserialize)]
pub(super) struct WsBuildReq {
    targets: Option<Vec<String>>,
    old: Option<bool>,
    wait: Option<bool>,
    timeout_s: Option<f64>,
    invalidate_dependents_of: Option<Vec<String>>,
}

#[derive(Deserialize)]
pub(super) struct WsAxiomsReq {
    module: String,
    declarations: Vec<String>,
    timeout_s: Option<f64>,
}

#[derive(Deserialize)]
pub(super) struct WsPromoteReq {
    name: Option<String>,
}

#[derive(Deserialize)]
pub(super) struct BuildLogQuery {
    #[serde(default, alias = "offset")]
    log_offset: u64,
    #[serde(default = "default_max_log_bytes", alias = "max_bytes")]
    max_log_bytes: usize,
}

fn default_max_log_bytes() -> usize {
    65536
}

pub(super) async fn h_ws_sync(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<WsSyncReq>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let has_manifest = req.manifest.is_some();
    let has_base_sha = req.base_manifest_sha256.is_some();
    let has_inline = req.files.is_some()
        || req.restore_to_base.is_some()
        || (!has_manifest && !has_base_sha && req.deleted_files.is_some());

    if has_inline && (has_manifest || has_base_sha) {
        return Err(ApiError::bad_request(
            "invalid_request",
            "cannot combine inline 'files' with 'manifest' or 'base_manifest_sha256'",
        )
        .into());
    }

    if has_inline {
        let project = req.project.resolve_optional()?;
        return ok_json(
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
        );
    }

    if has_manifest || has_base_sha {
        let project = req.project.resolve_required()?;
        return ok_json(
            st.engine
                .sync_workspace_manifest(
                    &ws_id,
                    &project,
                    req.manifest.as_ref(),
                    req.base_manifest_sha256.as_deref(),
                    req.delta_manifest.as_ref(),
                    &req.deleted_files.unwrap_or_default(),
                    req.blobs.as_ref(),
                )
                .await?,
        );
    }

    Err(ApiError::bad_request(
        "invalid_request",
        "sync requires 'files', 'manifest', or 'base_manifest_sha256'",
    )
    .into())
}

pub(super) async fn h_ws_rebase(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<ProjectRef>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let target = req.resolve_required()?;
    ok_json(st.engine.rebase_workspace(ws_id.as_str(), &target).await?)
}

pub(super) async fn h_ws_check(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<WsCheckReq>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let timeout_s = check_pos_timeout(req.timeout_s, 120.0)?;
    ok_json(
        st.engine
            .check_workspace(
                ws_id.as_str(),
                &req.files.unwrap_or_default(),
                timeout_s,
                req.include_error_goals.unwrap_or(false),
                req.max_error_goals.unwrap_or(3) as usize,
            )
            .await?,
    )
}

pub(super) async fn h_ws_goal(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<WsGoalReq>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let line = OneBasedLine::new(req.line)?;
    let col = req.col.map(OneBasedCol::new).transpose()?;
    let timeout_s = check_pos_timeout(req.timeout_s, 30.0)?;
    ok_json(
        st.engine
            .goal_workspace(ws_id.as_str(), &req.file, line, col, timeout_s)
            .await?,
    )
}

pub(super) async fn h_ws_hover(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<WsPosReq>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let line = OneBasedLine::new(req.line)?;
    let col = OneBasedCol::new(req.col)?;
    let timeout_s = check_pos_timeout(req.timeout_s, 30.0)?;
    ok_json(
        st.engine
            .hover_workspace(ws_id.as_str(), &req.file, line, col, timeout_s)
            .await?,
    )
}

pub(super) async fn h_ws_definition(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<WsPosReq>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let line = OneBasedLine::new(req.line)?;
    let col = OneBasedCol::new(req.col)?;
    let timeout_s = check_pos_timeout(req.timeout_s, 30.0)?;
    ok_json(
        st.engine
            .definition_workspace(
                ws_id.as_str(),
                &req.file,
                line,
                col,
                req.preview_lines.unwrap_or(15) as usize,
                timeout_s,
            )
            .await?,
    )
}

pub(super) async fn h_ws_analyze(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<WsAnalyzeReq>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let files = req.files.or(req.changed_files);
    ok_json(
        st.engine
            .analyze_workspace(ws_id.as_str(), files.as_deref())
            .await?,
    )
}

pub(super) async fn h_ws_build(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<WsBuildReq>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let timeout_s = check_opt_pos_timeout(req.timeout_s)?;
    ok_json(
        st.engine
            .build_workspace_blocking(
                ws_id.as_str(),
                req.targets.unwrap_or_default(),
                req.old.unwrap_or(true),
                timeout_s,
                req.invalidate_dependents_of,
            )
            .await?,
    )
}

pub(super) async fn h_ws_builds(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<WsBuildReq>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let timeout_s = check_opt_pos_timeout(req.timeout_s)?;
    let (code, payload) = st
        .engine
        .submit_workspace_build(
            ws_id.as_str(),
            req.targets.unwrap_or_default(),
            req.old.unwrap_or(true),
            timeout_s,
            req.invalidate_dependents_of,
            req.wait.unwrap_or(false),
        )
        .await?;
    status_json(code, payload)
}

pub(super) async fn h_get_build(
    State(st): State<AppState>,
    AxumPath(build_id): AxumPath<String>,
    Query(q): Query<BuildLogQuery>,
) -> ApiResult {
    ok_json(
        st.engine
            .get_build(&build_id, q.log_offset, q.max_log_bytes)?,
    )
}

pub(super) async fn h_cancel_build(
    State(st): State<AppState>,
    AxumPath(build_id): AxumPath<String>,
) -> ApiResult {
    ok_json(st.engine.cancel_build(&build_id)?)
}

pub(super) async fn h_ws_axioms(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
    ApiJson(req): ApiJson<WsAxiomsReq>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    let timeout_s = check_pos_timeout(req.timeout_s, 60.0)?;
    ok_json(
        st.engine
            .axioms_workspace(ws_id.as_str(), &req.module, &req.declarations, timeout_s)
            .await?,
    )
}

pub(super) async fn h_ws_promote(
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

pub(super) async fn h_ws_delete(
    State(st): State<AppState>,
    AxumPath(id): AxumPath<String>,
) -> ApiResult {
    let ws_id = WorkspaceId::parse(&id)?;
    ok_json(st.engine.delete_workspace(ws_id.as_str()).await?)
}
