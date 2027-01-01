//! Read-only kernel axiom inspection for declarations in a workspace module.

use super::{AxiomsRunnerOverride, WorkspaceManager};
use crate::projects::build_mount_plan_with_promoted_root;
use crate::sandbox::Sandbox;
use lean_kernel::axioms::{parse_axioms_output, render_axioms_driver};
use lean_kernel::mount::DirRole;
use lean_kernel::types::ApiError;
use lean_kernel::validation::{LeanDeclName, LeanModuleName};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::atomic::Ordering;
use std::time::{Duration, Instant};

impl WorkspaceManager {
    /// Inspect kernel axioms for `declarations` in `module` using a strictly read-only sandbox
    /// (`DirRole::ReadOnlyAxiomsProbe`: `ws_dir` & `.lake` ALWAYS `--ro-bind`, driver in separate temp dir).
    #[allow(clippy::too_many_arguments)]
    pub async fn inspect_axioms(
        &self,
        ws_id: &str,
        module_raw: &str,
        declarations_raw: &[String],
        timeout: Duration,
        sandbox: &Sandbox,
        promoted_layers_root: Option<&Path>,
        extra_base_ro_roots: &[std::path::PathBuf],
        runner_override: Option<&AxiomsRunnerOverride>,
    ) -> Result<Value, ApiError> {
        let module = LeanModuleName::parse(module_raw)?;
        if declarations_raw.is_empty() {
            return Err(ApiError::bad_request(
                "invalid_request",
                "declarations must be non-empty",
            ));
        }
        let mut decls = Vec::with_capacity(declarations_raw.len());
        for d in declarations_raw {
            decls.push(LeanDeclName::parse(d)?);
        }

        let driver = render_axioms_driver(&module, &decls);
        let rec = self.get(ws_id)?;
        let t0 = Instant::now();
        let _fs = rec.fs_lock.lock().await;
        if rec.reclaimed.load(Ordering::Acquire) {
            return Err(ApiError::conflict(
                "workspace_reclaimed",
                format!("workspace was reclaimed: {ws_id}"),
            ));
        }
        let project = rec.project();

        let (rc, stdout, stderr) = if let Some(override_fn) = runner_override {
            override_fn(&rec, &module, &decls, &driver)?
        } else {
            // P0-3: Pipe driver via `--stdin` with zero host temp files so `DirRole::ReadOnlyAxiomsProbe`
            // needs NO writable scratch mount and works identically under Direct, Bwrap, and KloneInbox!
            let mut ax_ro_binds = sandbox.extra_ro_binds().to_vec();
            for base_root in extra_base_ro_roots {
                if !ax_ro_binds.contains(base_root) {
                    ax_ro_binds.push(base_root.clone());
                }
            }
            let plan = build_mount_plan_with_promoted_root(
                &project,
                &rec.path,
                DirRole::ReadOnlyAxiomsProbe,
                None,
                &ax_ro_binds,
                promoted_layers_root,
            )?;

            let lake_cand = project.toolchain_dir.join("bin/lake");
            let lake_bin = if lake_cand.is_file() {
                lake_cand.to_string_lossy().into_owned()
            } else {
                "lake".to_owned()
            };
            let argv = vec![
                lake_bin,
                "env".to_owned(),
                "lean".to_owned(),
                "--stdin".to_owned(),
            ];
            let mut env = BTreeMap::new();
            env.insert("LEAN_NUM_THREADS".to_owned(), "1".to_owned());

            let (code, out_b, err_b) = sandbox
                .run_capture(
                    &plan,
                    &project.toolchain_dir,
                    &argv,
                    &env,
                    Some(driver.as_bytes()),
                    timeout,
                )
                .await
                .map_err(|e| {
                    if e.code == "subprocess_timeout" {
                        ApiError::timeout(
                            "axioms_timeout",
                            format!(
                                "axioms inspection timed out after {:.1}s",
                                timeout.as_secs_f64()
                            ),
                        )
                    } else {
                        e
                    }
                })?;
            (
                code,
                String::from_utf8_lossy(&out_b).into_owned(),
                String::from_utf8_lossy(&err_b).into_owned(),
            )
        };
        rec.touch();

        if rc != 0 {
            return Err(ApiError::lean_error(
                422,
                "axioms_failed",
                format!("axioms inspection failed with exit code {rc}"),
            )
            .with_details(json!({
                "exit_code": rc,
                "stdout": tail_chars(&stdout, 1000),
                "stderr": tail_chars(&stderr, 1000),
            })));
        }

        let parsed = parse_axioms_output(&stdout, &decls, module.as_str())?;
        let all_found = parsed.values().all(|entry| entry.found);

        Ok(json!({
            "ok": all_found,
            "workspace_id": ws_id,
            "project": project.name.as_str(),
            "module": module.as_str(),
            "elapsed_s": (t0.elapsed().as_secs_f64() * 10_000.0).round() / 10_000.0,
            "declarations": parsed,
        }))
    }
}

fn tail_chars(s: &str, max_chars: usize) -> String {
    let chars: Vec<char> = s.chars().collect();
    if chars.len() <= max_chars {
        s.to_owned()
    } else {
        chars[chars.len() - max_chars..].iter().collect()
    }
}
