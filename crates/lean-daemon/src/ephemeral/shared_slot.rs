//! Shared-header slot coalescing (multiplexing workspaces with identical imports)
//! and parallel layer warming (`/warm`).

use super::{EphemeralManager, SlotLease, remaining_or_min, round_elapsed_ms};
use crate::config::ProjectSpec;
use crate::lsp_proc::{DefinitionResult, HoverResult, LspCheckResult};
use crate::pool::{CheckGate, LspPool};
use crate::projects::LayerPin;
use lean_kernel::imports::extract_import_header_sha256;
use lean_kernel::pool_state::extract_heavy_body_prefix_sha256;
use lean_kernel::routing::shared_slot_relpath;
use lean_kernel::types::{ApiError, OneBasedCol, OneBasedLine, RelPath, Sha256Hex, sha256_hex};
use lean_kernel::validation::validate_warm_imports;
use serde_json::{Value, json};
use std::fs;
use std::sync::Arc;
use std::time::{Duration, Instant};

impl EphemeralManager {
    /// Acquire a shared header slot for `(project, lib_root, exact header_sha256)` using
    /// single-flight + warm-header coalescing (`pick_shared_slot_coalesced`) so concurrent
    /// agents sharing the exact same header coalesce onto one warm `FileWorker` rather than
    /// thundering-herd spawning duplicate multi-GiB cold imports!
    async fn acquire_shared_header_slot(
        &self,
        project: &ProjectSpec,
        lib_root: &str,
        content_sha: &Sha256Hex,
        header_sha: &Sha256Hex,
        heavy_prefix: Option<&Sha256Hex>,
        deadline: Instant,
    ) -> Result<(SlotLease, RelPath), ApiError> {
        // Validate `lib_root` up front before acquiring any slot.
        let _ = shared_slot_relpath(lib_root, 0)?;
        let slot_lease = self
            .acquire_slot_with_picker(
                project,
                deadline,
                Some((lib_root, header_sha, heavy_prefix)),
                |affinity| {
                    affinity.pick_shared_slot_for_file(
                        lib_root,
                        content_sha,
                        header_sha,
                        heavy_prefix,
                    )
                },
            )
            .await?;
        let slot_rel = shared_slot_relpath(lib_root, slot_lease.slot_idx)?;
        Ok((slot_lease, slot_rel))
    }

    /// Phase 2B `SharedHeaderSlot` single-file check multiplexed across workspaces sharing
    /// `(layer_id, lib_root, exact header_sha256)` via `<lib_root>/__ls_slot_<k>.lean`.
    /// Rewrites any virtual slot filename in diagnostics / error_goals back to `caller_rel`.
    #[allow(clippy::too_many_arguments)]
    pub async fn check_shared_slot(
        &self,
        project: &ProjectSpec,
        lib_root: &str,
        caller_rel: &RelPath,
        content: &str,
        sticky_affinity: Option<Sha256Hex>,
        exec_timeout: Duration,
        include_error_goals: bool,
        max_error_goals: usize,
        check_gate: &CheckGate,
        lsp_pool: &LspPool,
    ) -> Result<LspCheckResult, ApiError> {
        let content_sha = sha256_hex(content.as_bytes());
        let header_sha = extract_import_header_sha256(content);
        let heavy_prefix = sticky_affinity.or_else(|| extract_heavy_body_prefix_sha256(content));
        let eff_max_eg = max_error_goals.clamp(1, 10);

        let queue_deadline = Instant::now() + crate::pool::check_queue_budget(exec_timeout);
        // Acquire the coalesced SharedHeaderSlot FIRST so coalesced waiters hold 0 check_gate
        // permits and never starve requests targeting distinct headers!
        let (slot_lease, slot_rel) = self
            .acquire_shared_header_slot(
                project,
                lib_root,
                &content_sha,
                &header_sha,
                heavy_prefix.as_ref(),
                queue_deadline,
            )
            .await?;
        let _permit = check_gate.acquire(queue_deadline).await?;
        let exec_deadline = Instant::now() + exec_timeout;
        let slot_rel_for_op = slot_rel.clone();
        let mut lsp_res: LspCheckResult = self
            .run_in_acquired_slot(
                slot_lease,
                &slot_rel,
                content,
                content_sha,
                header_sha,
                heavy_prefix,
                exec_deadline,
                lsp_pool,
                move |sess, _slot_dir| async move {
                    sess.check(
                        &slot_rel_for_op,
                        remaining_or_min(exec_deadline),
                        include_error_goals,
                        eff_max_eg,
                    )
                    .await
                },
            )
            .await?;

        let slot_str = slot_rel.as_str();
        let caller_str = caller_rel.as_str();
        lsp_res.file = caller_str.to_owned();
        for d in &mut lsp_res.diagnostics {
            if d.file == slot_str || d.file.is_empty() {
                d.file = caller_str.to_owned();
            }
        }
        if let Some(ref mut egs) = lsp_res.error_goals {
            for eg in egs {
                if eg.file == slot_str || eg.file.is_empty() {
                    eg.file = caller_str.to_owned();
                }
            }
        }
        Ok(lsp_res)
    }

    /// Phase 2B `SharedHeaderSlot` interactive goal query multiplexed on `<lib_root>/__ls_slot_<k>.lean`.
    #[allow(clippy::too_many_arguments)]
    pub async fn goal_shared_slot(
        &self,
        project: &ProjectSpec,
        lib_root: &str,
        content: &str,
        sticky_affinity: Option<Sha256Hex>,
        line: OneBasedLine,
        col: Option<OneBasedCol>,
        deadline: Instant,
        _check_gate: &CheckGate,
        lsp_pool: &LspPool,
    ) -> Result<Value, ApiError> {
        let content_sha = sha256_hex(content.as_bytes());
        let header_sha = extract_import_header_sha256(content);
        let heavy_prefix = sticky_affinity.or_else(|| extract_heavy_body_prefix_sha256(content));

        let (slot_lease, slot_rel) = self
            .acquire_shared_header_slot(
                project,
                lib_root,
                &content_sha,
                &header_sha,
                heavy_prefix.as_ref(),
                deadline,
            )
            .await?;
        let slot_rel_for_op = slot_rel.clone();
        self.run_in_acquired_slot(
            slot_lease,
            &slot_rel,
            content,
            content_sha,
            header_sha,
            heavy_prefix,
            deadline,
            lsp_pool,
            move |sess, _slot_dir| async move {
                let rem = remaining_or_min(deadline);
                if let Some(c) = col {
                    let goals = sess.goal(&slot_rel_for_op, line, c, rem).await?;
                    Ok(json!({ "col": c.get(), "goals": goals, "goal_count": goals.len() }))
                } else {
                    let (before, after) = sess.goal_for_line(&slot_rel_for_op, line, rem).await?;
                    Ok(json!({ "goals_before": before, "goals_after": after }))
                }
            },
        )
        .await
    }

    /// Phase 2B `SharedHeaderSlot` hover query multiplexed on `<lib_root>/__ls_slot_<k>.lean`.
    #[allow(clippy::too_many_arguments)]
    pub async fn hover_shared_slot(
        &self,
        project: &ProjectSpec,
        lib_root: &str,
        content: &str,
        sticky_affinity: Option<Sha256Hex>,
        line: OneBasedLine,
        col: OneBasedCol,
        deadline: Instant,
        _check_gate: &CheckGate,
        lsp_pool: &LspPool,
    ) -> Result<HoverResult, ApiError> {
        let content_sha = sha256_hex(content.as_bytes());
        let header_sha = extract_import_header_sha256(content);
        let heavy_prefix = sticky_affinity.or_else(|| extract_heavy_body_prefix_sha256(content));

        let (slot_lease, slot_rel) = self
            .acquire_shared_header_slot(
                project,
                lib_root,
                &content_sha,
                &header_sha,
                heavy_prefix.as_ref(),
                deadline,
            )
            .await?;
        let slot_rel_for_op = slot_rel.clone();
        self.run_in_acquired_slot(
            slot_lease,
            &slot_rel,
            content,
            content_sha,
            header_sha,
            heavy_prefix,
            deadline,
            lsp_pool,
            move |sess, _slot_dir| async move {
                sess.hover(&slot_rel_for_op, line, col, remaining_or_min(deadline))
                    .await
            },
        )
        .await
    }

    /// Phase 2B `SharedHeaderSlot` go-to-definition query multiplexed on `<lib_root>/__ls_slot_<k>.lean`.
    #[allow(clippy::too_many_arguments)]
    pub async fn definition_shared_slot(
        &self,
        project: &ProjectSpec,
        lib_root: &str,
        caller_rel: &RelPath,
        content: &str,
        sticky_affinity: Option<Sha256Hex>,
        line: OneBasedLine,
        col: OneBasedCol,
        preview_lines: usize,
        deadline: Instant,
        _check_gate: &CheckGate,
        lsp_pool: &LspPool,
    ) -> Result<DefinitionResult, ApiError> {
        let content_sha = sha256_hex(content.as_bytes());
        let header_sha = extract_import_header_sha256(content);
        let heavy_prefix = sticky_affinity.or_else(|| extract_heavy_body_prefix_sha256(content));
        let proj_clone = project.clone();
        let allowed_ro_extra = self.allowed_ro_roots_for(&project.path);

        let (slot_lease, slot_rel) = self
            .acquire_shared_header_slot(
                project,
                lib_root,
                &content_sha,
                &header_sha,
                heavy_prefix.as_ref(),
                deadline,
            )
            .await?;
        let slot_rel_for_op = slot_rel.clone();
        let mut res: DefinitionResult = self
            .run_in_acquired_slot(
                slot_lease,
                &slot_rel,
                content,
                content_sha,
                header_sha,
                heavy_prefix,
                deadline,
                lsp_pool,
                move |sess, slot_dir| async move {
                    let mut allowed = vec![
                        slot_dir.clone(),
                        proj_clone.path.clone(),
                        proj_clone.toolchain_dir.clone(),
                    ];
                    for r in allowed_ro_extra {
                        if !allowed.contains(&r) {
                            allowed.push(r);
                        }
                    }
                    for link in [
                        slot_dir.join(".lake/packages"),
                        proj_clone.path.join(".lake/packages"),
                    ] {
                        if let Ok(canon) = fs::canonicalize(&link) {
                            allowed.push(canon);
                        }
                    }
                    sess.definition(
                        &slot_rel_for_op,
                        line,
                        col,
                        &allowed,
                        &slot_dir,
                        Some(&proj_clone.toolchain_dir),
                        Some(&proj_clone.path),
                        preview_lines,
                        remaining_or_min(deadline),
                    )
                    .await
                },
            )
            .await?;

        let slot_str = slot_rel.as_str();
        let caller_str = caller_rel.as_str();
        for loc in &mut res.locations {
            if loc.rel_path == slot_str {
                loc.rel_path = caller_str.to_owned();
            }
        }
        Ok(res)
    }

    /// Acquire up to `target_slots` distinct ephemeral slots up front and warm them in parallel.
    #[allow(clippy::too_many_arguments)]
    async fn warm_slots_parallel(
        self: &Arc<Self>,
        project: &ProjectSpec,
        rel_file: &RelPath,
        warm_src: &str,
        content_sha: &Sha256Hex,
        header_sha: &Sha256Hex,
        target_slots: usize,
        deadline: Instant,
        check_gate: &Arc<CheckGate>,
        lsp_pool: &Arc<LspPool>,
    ) -> (usize, Vec<String>) {
        // P1-5: Acquire distinct SlotLeases up front so parallel warm tasks never collapse onto slot-0!
        let mut leases = Vec::with_capacity(target_slots);
        let mut errors = Vec::new();
        for _ in 0..target_slots {
            match self
                .acquire_slot(project, rel_file, content_sha, header_sha, deadline)
                .await
            {
                Ok(l) => leases.push(l),
                Err(e) => {
                    errors.push(e.message);
                    break;
                }
            }
        }

        let mut handles = Vec::with_capacity(leases.len());
        for lease in leases {
            let mgr = Arc::clone(self);
            let gate = Arc::clone(check_gate);
            let pool = Arc::clone(lsp_pool);
            let src = warm_src.to_owned();
            let rel = rel_file.clone();
            let c_sha = content_sha.clone();
            let h_sha = header_sha.clone();
            handles.push(tokio::spawn(async move {
                let _permit = gate.acquire(deadline).await?;
                let rel_inner = rel.clone();
                mgr.run_in_acquired_slot(
                    lease,
                    &rel,
                    &src,
                    c_sha,
                    h_sha,
                    None,
                    deadline,
                    &pool,
                    move |sess, _| async move {
                        sess.check(&rel_inner, remaining_or_min(deadline), false, 0)
                            .await
                    },
                )
                .await
            }));
        }

        let mut warmed = 0usize;
        for h in handles {
            match h.await {
                Ok(Ok(_)) => warmed += 1,
                Ok(Err(e)) => errors.push(e.message),
                Err(e) => errors.push(format!("warm task panicked: {e}")),
            }
        }
        (warmed, errors)
    }

    /// Pre-warm up to `count` ephemeral slots for `project`.
    /// Validates `imports` via `lean_kernel::validation::validate_warm_imports` (`P0-5`).
    /// Holds `layer_pin` across async background warming so the layer cannot be deleted mid-warm.
    /// Returns `(http_status, payload)` (`200` if `wait`, `202` if async).
    #[allow(clippy::too_many_arguments)]
    pub async fn warm_layer(
        self: &Arc<Self>,
        project: &ProjectSpec,
        layer_pin: Option<LayerPin>,
        imports: Option<&[String]>,
        content: Option<&str>,
        count: usize,
        wait: bool,
        file_name: &str,
        timeout: Duration,
        check_gate: &Arc<CheckGate>,
        lsp_pool: &Arc<LspPool>,
    ) -> Result<(u16, Value), ApiError> {
        if imports.is_some() && content.is_some() {
            return Err(ApiError::bad_request(
                "invalid_request",
                "cannot specify both 'imports' and 'content' in /warm",
            ));
        }

        let rel_file = Self::validate_ephemeral_target(project, file_name)?;
        let warm_src = if let Some(c) = content {
            c.to_owned()
        } else if let Some(raw_imports) = imports {
            let mut buf = String::new();
            for m in validate_warm_imports(raw_imports)? {
                buf.push_str("import ");
                buf.push_str(m.as_str());
                buf.push('\n');
            }
            buf.push_str("\n#check True\n");
            buf
        } else {
            "#check True\n".to_owned()
        };

        let target_slots = count.clamp(1, self.slots_per_layer);
        let content_sha = sha256_hex(warm_src.as_bytes());
        let header_sha = extract_import_header_sha256(&warm_src);
        let t0 = Instant::now();

        if !wait {
            let mgr = Arc::clone(self);
            let proj = project.clone();
            let gate = Arc::clone(check_gate);
            let pool = Arc::clone(lsp_pool);
            tokio::spawn(async move {
                let _pin = layer_pin;
                let dl = Instant::now() + timeout;
                let _ = mgr
                    .warm_slots_parallel(
                        &proj,
                        &rel_file,
                        &warm_src,
                        &content_sha,
                        &header_sha,
                        target_slots,
                        dl,
                        &gate,
                        &pool,
                    )
                    .await;
            });

            return Ok((
                202,
                json!({
                    "ok": true,
                    "status": "warming",
                    "layer": project.name.as_str(),
                    "project": project.name.as_str(),
                    "toolchain": project.toolchain,
                    "count": target_slots,
                    "target_slots": target_slots,
                    "warmed": 0,
                    "failed": 0,
                    "wait": false,
                }),
            ));
        }

        let (warmed, errors) = self
            .warm_slots_parallel(
                project,
                &rel_file,
                &warm_src,
                &content_sha,
                &header_sha,
                target_slots,
                t0 + timeout,
                check_gate,
                lsp_pool,
            )
            .await;

        Ok((
            200,
            json!({
                "ok": warmed > 0 || errors.is_empty(),
                "status": if warmed == target_slots { "warmed" } else { "partial" },
                "layer": project.name.as_str(),
                "project": project.name.as_str(),
                "toolchain": project.toolchain,
                "count": target_slots,
                "target_slots": target_slots,
                "warmed": warmed,
                "failed": target_slots.saturating_sub(warmed),
                "errors": errors,
                "wait": true,
                "elapsed_ms": round_elapsed_ms(t0),
            }),
        ))
    }
}
