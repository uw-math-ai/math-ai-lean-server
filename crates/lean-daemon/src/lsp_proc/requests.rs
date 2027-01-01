//! High-level LSP query methods (`check`, `goal`, `goal_for_line`, `hover`, `definition`)
//! and response payload normalization.

use super::preview::{MAX_PREVIEW_LINES, classify_resolved_location, read_bounded_preview};
use super::protocol::file_uri_to_path;
use super::session::LeanLspSession;
use super::types::{
    DefinitionLocation, DefinitionResult, ErrorGoalEntry, HoverResult, LspCheckResult,
    SessionInner, WireRange,
};
use crate::host::monotonic_ms;
use lean_kernel::lsp_diff::goal_line_columns;
use lean_kernel::types::{
    ApiError, DiagnosticSeverity, LspDiagnostic, OneBasedCol, OneBasedLine, RelPath,
};
use serde_json::{Value, json};
use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

impl LeanLspSession {
    /// Check `rel_path` (0 ms fast-path when already elaborated with identical SHA-256).
    pub async fn check(
        &self,
        rel_path: &RelPath,
        timeout: Duration,
        include_error_goals: bool,
        max_error_goals: usize,
    ) -> Result<LspCheckResult, ApiError> {
        let t0 = Instant::now();
        let deadline = t0 + timeout;
        let mut inner = self.io_lock.lock().await;
        let (uri, recovered) = self
            .ensure_open_locked(&mut inner, rel_path, deadline)
            .await?;
        let diags = inner
            .open_files
            .get(&uri)
            .map(|d| d.diagnostics.clone())
            .unwrap_or_default();
        let ok = !diags
            .iter()
            .any(|d| d.severity == DiagnosticSeverity::Error);

        let error_goals = if include_error_goals {
            let cap = max_error_goals.clamp(1, 10);
            let eg = self
                .collect_error_goals_locked(&mut inner, &uri, &diags, cap, deadline)
                .await;
            Some(eg)
        } else {
            None
        };

        Ok(LspCheckResult {
            file: rel_path.as_str().to_owned(),
            ok,
            diagnostics: diags,
            elapsed_s: t0.elapsed().as_secs_f64(),
            recovered,
            error_goals,
        })
    }

    async fn plain_goal_locked(
        &self,
        inner: &mut SessionInner,
        uri: &str,
        lsp_line: u32,
        lsp_col: u32,
        deadline: Instant,
    ) -> Result<Vec<String>, ApiError> {
        let res = self
            .send_request_locked(
                inner,
                "$/lean/plainGoal",
                Some(json!({
                    "textDocument": { "uri": uri },
                    "position": { "line": lsp_line, "character": lsp_col },
                })),
                deadline,
                Some(uri),
            )
            .await?;
        let goals = res
            .get("goals")
            .and_then(Value::as_array)
            .map(|arr| {
                arr.iter()
                    .filter_map(|v| v.as_str().map(ToOwned::to_owned))
                    .collect()
            })
            .unwrap_or_default();
        Ok(goals)
    }

    async fn collect_error_goals_locked(
        &self,
        inner: &mut SessionInner,
        uri: &str,
        diags: &[LspDiagnostic],
        max_error_goals: usize,
        deadline: Instant,
    ) -> Vec<ErrorGoalEntry> {
        if !inner.started
            || inner.setup_failed_uris.contains(uri)
            || inner
                .open_files
                .get(uri)
                .is_none_or(|d| !d.elaborated || d.fatal_error)
        {
            return Vec::new();
        }
        let text = inner
            .open_files
            .get(uri)
            .map(|d| d.text.clone())
            .unwrap_or_default();
        let mut seen_lines = HashSet::new();
        let mut out = Vec::new();

        for diag in diags {
            if diag.severity != DiagnosticSeverity::Error {
                continue;
            }
            if !seen_lines.insert(diag.line.get()) {
                continue;
            }
            if out.len() >= max_error_goals {
                break;
            }
            let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
                break;
            };
            if rem < Duration::from_millis(50) {
                break;
            }
            let goal_deadline = Instant::now() + rem.min(Duration::from_secs(10));
            let Ok((before_col, after_col)) = goal_line_columns(&text, diag.line) else {
                continue;
            };
            let (lsp_line, b_col) = diag.line.to_lsp_zero_based(before_col);
            let (_, a_col) = diag.line.to_lsp_zero_based(after_col);
            let Ok(goals_before) = self
                .plain_goal_locked(inner, uri, lsp_line, b_col, goal_deadline)
                .await
            else {
                continue;
            };
            let Ok(goals_after) = self
                .plain_goal_locked(inner, uri, lsp_line, a_col, goal_deadline)
                .await
            else {
                continue;
            };
            out.push(ErrorGoalEntry {
                file: diag.file.clone(),
                line: diag.line.get(),
                col: diag.col.get(),
                message: diag.message.clone(),
                goals_before,
                goals_after,
            });
        }
        out
    }

    /// Query `$/lean/plainGoal` at 1-based `line` and 1-based UTF-16 `col`.
    pub async fn goal(
        &self,
        rel_path: &RelPath,
        line: OneBasedLine,
        col: OneBasedCol,
        timeout: Duration,
    ) -> Result<Vec<String>, ApiError> {
        let deadline = Instant::now() + timeout;
        let mut inner = self.io_lock.lock().await;
        let (uri, _) = self
            .ensure_open_locked(&mut inner, rel_path, deadline)
            .await?;
        let (lsp_line, lsp_col) = line.to_lsp_zero_based(col);
        self.plain_goal_locked(&mut inner, &uri, lsp_line, lsp_col, deadline)
            .await
    }

    /// Query `(goals_before, goals_after)` at 1-based `line`.
    pub async fn goal_for_line(
        &self,
        rel_path: &RelPath,
        line: OneBasedLine,
        timeout: Duration,
    ) -> Result<(Vec<String>, Vec<String>), ApiError> {
        let deadline = Instant::now() + timeout;
        let mut inner = self.io_lock.lock().await;
        let (uri, _) = self
            .ensure_open_locked(&mut inner, rel_path, deadline)
            .await?;
        let text = inner
            .open_files
            .get(&uri)
            .map(|d| d.text.clone())
            .unwrap_or_default();
        let (start_col, end_col) = goal_line_columns(&text, line)?;
        let (lsp_line, sc) = line.to_lsp_zero_based(start_col);
        let (_, ec) = line.to_lsp_zero_based(end_col);
        let before = self
            .plain_goal_locked(&mut inner, &uri, lsp_line, sc, deadline)
            .await?;
        let after = self
            .plain_goal_locked(&mut inner, &uri, lsp_line, ec, deadline)
            .await?;
        Ok((before, after))
    }

    /// Query `textDocument/hover` at 1-based `(line, col)`.
    pub async fn hover(
        &self,
        rel_path: &RelPath,
        line: OneBasedLine,
        col: OneBasedCol,
        timeout: Duration,
    ) -> Result<HoverResult, ApiError> {
        let deadline = Instant::now() + timeout;
        let mut inner = self.io_lock.lock().await;
        let (uri, _) = self
            .ensure_open_locked(&mut inner, rel_path, deadline)
            .await?;
        let (lsp_line, lsp_col) = line.to_lsp_zero_based(col);
        let res = self
            .send_request_locked(
                &mut inner,
                "textDocument/hover",
                Some(json!({
                    "textDocument": { "uri": uri },
                    "position": { "line": lsp_line, "character": lsp_col },
                })),
                deadline,
                Some(&uri),
            )
            .await?;
        if let Some(doc) = inner.open_files.get_mut(&uri) {
            doc.last_used_ms = monotonic_ms();
        }
        let contents = res.get("contents").and_then(parse_hover_contents);
        let range = res.get("range").and_then(parse_wire_range);
        Ok(HoverResult {
            found: contents.is_some(),
            contents,
            range,
        })
    }

    /// Query `textDocument/definition` at 1-based `(line, col)` with strict canonicalized
    /// `allowed_roots` containment and bounded previews (`<= 2 MiB`, `<= 512` chars/line, `<= 16 KiB`).
    #[allow(clippy::too_many_arguments)]
    pub async fn definition(
        &self,
        rel_path: &RelPath,
        line: OneBasedLine,
        col: OneBasedCol,
        allowed_roots: &[PathBuf],
        package_root: &Path,
        toolchain_dir: Option<&Path>,
        base_root: Option<&Path>,
        preview_lines: usize,
        timeout: Duration,
    ) -> Result<DefinitionResult, ApiError> {
        let eff_preview = preview_lines.min(MAX_PREVIEW_LINES);
        let deadline = Instant::now() + timeout;
        let mut inner = self.io_lock.lock().await;
        let (uri, _) = self
            .ensure_open_locked(&mut inner, rel_path, deadline)
            .await?;
        let (lsp_line, lsp_col) = line.to_lsp_zero_based(col);
        let res = self
            .send_request_locked(
                &mut inner,
                "textDocument/definition",
                Some(json!({
                    "textDocument": { "uri": uri },
                    "position": { "line": lsp_line, "character": lsp_col },
                })),
                deadline,
                Some(&uri),
            )
            .await?;
        if let Some(doc) = inner.open_files.get_mut(&uri) {
            doc.last_used_ms = monotonic_ms();
        }
        drop(inner);

        let canon_allowed: Vec<PathBuf> = allowed_roots
            .iter()
            .filter_map(|r| fs::canonicalize(r).ok())
            .collect();
        let pkg_root =
            fs::canonicalize(package_root).unwrap_or_else(|_| package_root.to_path_buf());
        let tc_root = toolchain_dir.and_then(|p| fs::canonicalize(p).ok());
        let b_root = base_root.and_then(|p| fs::canonicalize(p).ok());

        let mut packages_dirs = Vec::new();
        for cand in [
            Some(pkg_root.join(".lake/packages")),
            b_root.as_ref().map(|b| b.join(".lake/packages")),
        ]
        .into_iter()
        .flatten()
        {
            if let Ok(rc) = fs::canonicalize(&cand)
                && rc.is_dir()
                && !packages_dirs.contains(&rc)
            {
                packages_dirs.push(rc);
            }
        }

        let mut locations = Vec::new();
        for (target_uri, target_range) in normalize_definition_items(&res) {
            let Some(raw_path) = file_uri_to_path(&target_uri) else {
                continue;
            };
            let Ok(resolved) = fs::canonicalize(&raw_path) else {
                continue;
            };
            if !canon_allowed.iter().any(|root| resolved.starts_with(root)) {
                continue;
            }
            if !resolved.is_file() {
                continue;
            }
            let rng = parse_wire_range(&target_range).unwrap_or(WireRange {
                line: 1,
                col: 1,
                end_line: 1,
                end_col: 1,
            });
            let (package, module, rel) = classify_resolved_location(
                &resolved,
                &pkg_root,
                &packages_dirs,
                tc_root.as_deref(),
                b_root.as_deref(),
            );
            let (preview_start_line, preview) =
                read_bounded_preview(&resolved, rng.line, eff_preview);
            locations.push(DefinitionLocation {
                package,
                module,
                rel_path: rel,
                line: rng.line,
                col: rng.col,
                end_line: rng.end_line,
                end_col: rng.end_col,
                preview_start_line,
                preview,
            });
        }

        Ok(DefinitionResult {
            found: !locations.is_empty(),
            locations,
        })
    }
}

fn parse_hover_contents(raw: &Value) -> Option<String> {
    match raw {
        Value::Null => None,
        Value::String(s) if !s.is_empty() => Some(s.clone()),
        Value::Object(map) => map
            .get("value")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .map(ToOwned::to_owned),
        Value::Array(arr) => {
            let parts: Vec<String> = arr.iter().filter_map(parse_hover_contents).collect();
            (!parts.is_empty()).then(|| parts.join("\n\n"))
        }
        _ => None,
    }
}

fn parse_wire_range(raw: &Value) -> Option<WireRange> {
    let obj = raw.as_object()?;
    let start = obj.get("start")?.as_object()?;
    let end = obj.get("end").and_then(Value::as_object).unwrap_or(start);
    let sl = start.get("line").and_then(Value::as_u64).unwrap_or(0) as u32;
    let sc = start.get("character").and_then(Value::as_u64).unwrap_or(0) as u32;
    let el = end.get("line").and_then(Value::as_u64).unwrap_or(sl as u64) as u32;
    let ec = end
        .get("character")
        .and_then(Value::as_u64)
        .unwrap_or(sc as u64) as u32;
    Some(WireRange {
        line: sl.saturating_add(1),
        col: sc.saturating_add(1),
        end_line: el.saturating_add(1),
        end_col: ec.saturating_add(1),
    })
}

fn normalize_definition_items(raw: &Value) -> Vec<(String, Value)> {
    let entries: Vec<&Value> = match raw {
        Value::Null => return Vec::new(),
        Value::Array(arr) => arr.iter().collect(),
        other => vec![other],
    };
    let mut out = Vec::new();
    for item in entries {
        let Some(obj) = item.as_object() else {
            continue;
        };
        let (uri_val, rng_val) = if let Some(t_uri) = obj.get("targetUri") {
            let rng = obj
                .get("targetSelectionRange")
                .or_else(|| obj.get("targetRange"))
                .cloned()
                .unwrap_or(Value::Null);
            (t_uri, rng)
        } else if let Some(u) = obj.get("uri") {
            let rng = obj.get("range").cloned().unwrap_or(Value::Null);
            (u, rng)
        } else {
            continue;
        };
        if let Some(u) = uri_val.as_str() {
            out.push((u.to_owned(), rng_val));
        }
    }
    out
}
