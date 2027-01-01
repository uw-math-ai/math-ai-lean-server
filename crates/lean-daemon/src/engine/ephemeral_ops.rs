//! Ephemeral check/goal/hover/definition, batch check, and layer warming operations on [`LeanEngine`].

use super::LeanEngine;
use lean_kernel::types::{ApiError, OneBasedCol, OneBasedLine};
use serde_json::{Value, json};
use std::sync::Arc;
use std::time::{Duration, Instant};
use tokio::sync::Semaphore;

impl LeanEngine {
    pub async fn check_ephemeral(
        &self,
        project_name: &str,
        content: &str,
        file_name: &str,
        timeout_s: f64,
        include_error_goals: bool,
        max_error_goals: usize,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let (project, _pin) = self.project_manager.get_project_pinned(project_name)?;
        self.ephemeral_manager
            .check(
                &project,
                content,
                file_name,
                Duration::from_secs_f64(timeout_s.max(0.1)),
                include_error_goals,
                max_error_goals,
                &self.check_gate,
                &self.lsp_pool,
            )
            .await
    }

    pub async fn goal_ephemeral(
        &self,
        project_name: &str,
        content: &str,
        file_name: &str,
        line: OneBasedLine,
        col: Option<OneBasedCol>,
        timeout_s: f64,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let (project, _pin) = self.project_manager.get_project_pinned(project_name)?;
        self.ephemeral_manager
            .goal(
                &project,
                content,
                file_name,
                line,
                col,
                Duration::from_secs_f64(timeout_s.max(0.1)),
                &self.check_gate,
                &self.lsp_pool,
            )
            .await
    }

    pub async fn hover_ephemeral(
        &self,
        project_name: &str,
        content: &str,
        file_name: &str,
        line: OneBasedLine,
        col: OneBasedCol,
        timeout_s: f64,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let (project, _pin) = self.project_manager.get_project_pinned(project_name)?;
        self.ephemeral_manager
            .hover(
                &project,
                content,
                file_name,
                line,
                col,
                Duration::from_secs_f64(timeout_s.max(0.1)),
                &self.check_gate,
                &self.lsp_pool,
            )
            .await
    }

    #[allow(clippy::too_many_arguments)]
    pub async fn definition_ephemeral(
        &self,
        project_name: &str,
        content: &str,
        file_name: &str,
        line: OneBasedLine,
        col: OneBasedCol,
        preview_lines: usize,
        timeout_s: f64,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let (project, _pin) = self.project_manager.get_project_pinned(project_name)?;
        self.ephemeral_manager
            .definition(
                &project,
                content,
                file_name,
                line,
                col,
                preview_lines,
                Duration::from_secs_f64(timeout_s.max(0.1)),
                &self.check_gate,
                &self.lsp_pool,
            )
            .await
    }

    pub async fn batch_check(
        self: &Arc<Self>,
        project_name: &str,
        items: &[Value],
        timeout_s: f64,
        max_workers: Option<usize>,
    ) -> Result<Value, ApiError> {
        self.ensure_ready()?;
        let (project, _pin) = self.project_manager.get_project_pinned(project_name)?;
        let t0 = Instant::now();
        if items.is_empty() {
            return Ok(json!({
                "ok": true,
                "project": project.name.as_str(),
                "base_layer": project.name.as_str(),
                "toolchain": project.toolchain,
                "count": 0,
                "passed": 0,
                "failed": 0,
                "elapsed_ms": 0.0,
                "results": [],
            }));
        }
        if let Some(mw) = max_workers
            && mw == 0
        {
            return Err(ApiError::bad_request(
                "invalid_request",
                "max_workers must be >= 1",
            ));
        }
        let cap = max_workers
            .map(|w| w.min(self.max_concurrent_checks))
            .unwrap_or(self.max_concurrent_checks)
            .max(1);
        let sem = Arc::new(Semaphore::new(cap));
        let mut handles = Vec::with_capacity(items.len());

        for item in items {
            let eng = Arc::clone(self);
            let proj_name = project.name.as_str().to_owned();
            let item_clone = item.clone();
            let sem_clone = Arc::clone(&sem);
            handles.push(tokio::spawn(async move {
                let _permit = sem_clone.acquire_owned().await.ok();
                let Some(obj) = item_clone.as_object() else {
                    return ApiError::bad_request(
                        "invalid_item",
                        "batch item must be an object with string 'content'",
                    )
                    .to_wire_json();
                };
                let Some(content) = obj.get("content").and_then(Value::as_str) else {
                    return ApiError::bad_request(
                        "invalid_item",
                        "batch item must have string 'content'",
                    )
                    .to_wire_json();
                };
                let fname = obj
                    .get("file")
                    .or_else(|| obj.get("file_name"))
                    .and_then(Value::as_str)
                    .unwrap_or("Scratch.lean");
                let item_to = obj
                    .get("timeout_s")
                    .and_then(Value::as_f64)
                    .filter(|t| *t > 0.0 && t.is_finite())
                    .unwrap_or(timeout_s);
                let include_eg = match obj.get("include_error_goals") {
                    None | Some(Value::Null) => false,
                    Some(Value::Bool(b)) => *b,
                    Some(_) => {
                        return ApiError::bad_request(
                            "invalid_request",
                            "field \"include_error_goals\" must be a boolean",
                        )
                        .to_wire_json();
                    }
                };
                let max_eg = obj
                    .get("max_error_goals")
                    .and_then(Value::as_u64)
                    .map(|n| n as usize)
                    .unwrap_or(3);
                let mut res = match eng
                    .check_ephemeral(&proj_name, content, fname, item_to, include_eg, max_eg)
                    .await
                {
                    Ok(v) => v,
                    Err(e) => e.to_wire_json(),
                };
                if let Some(id_val) = obj.get("id")
                    && let Some(map) = res.as_object_mut()
                {
                    map.insert("id".to_owned(), id_val.clone());
                }
                res
            }));
        }

        let mut results = Vec::with_capacity(handles.len());
        for h in handles {
            match h.await {
                Ok(v) => results.push(v),
                Err(e) => results.push(
                    ApiError::server_error(500, "batch_task_error", false, format!("{e}"))
                        .to_wire_json(),
                ),
            }
        }
        let passed = results
            .iter()
            .filter(|r| r.get("ok").and_then(Value::as_bool).unwrap_or(false))
            .count();
        let failed = results.len() - passed;
        Ok(json!({
            "ok": failed == 0,
            "project": project.name.as_str(),
            "base_layer": project.name.as_str(),
            "toolchain": project.toolchain,
            "count": results.len(),
            "passed": passed,
            "failed": failed,
            "elapsed_ms": (t0.elapsed().as_secs_f64() * 1000.0 * 100.0).round() / 100.0,
            "results": results,
        }))
    }

    #[allow(clippy::too_many_arguments)]
    pub async fn warm_layer(
        &self,
        layer_name: &str,
        imports: Option<&[String]>,
        content: Option<&str>,
        count: usize,
        wait: bool,
        file_name: &str,
        timeout_s: f64,
    ) -> Result<(u16, Value), ApiError> {
        self.ensure_ready()?;
        let (project, pin) = self.project_manager.get_project_pinned(layer_name)?;
        self.ephemeral_manager
            .warm_layer(
                &project,
                Some(pin),
                imports,
                content,
                count,
                wait,
                file_name,
                Duration::from_secs_f64(timeout_s.max(0.1)),
                &self.check_gate,
                &self.lsp_pool,
            )
            .await
    }
}
