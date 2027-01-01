//! `lean-server` single-binary CLI entrypoint.

use clap::Parser;
use lean_daemon::cli_client::{
    LeanClient, auto_sync_enabled, format_benchmark_markdown, run_benchmark,
};
use lean_daemon::config::{
    Cli, Command, ConnArgs, ProjectSubcommand, ServerConfig, WorkSubcommand, parse_kv,
    parse_line_col, resolve_projects_from_cli, resolve_token_opt,
};
use lean_daemon::engine::{EngineHooks, LeanEngine};
use lean_daemon::http_api::serve_http;
use lean_daemon::mcp_stdio::McpServer;
use lean_daemon::projects::init_project_dir;
use lean_kernel::types::ApiError;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

#[tokio::main]
async fn main() -> ExitCode {
    tracing_subscriber::fmt()
        .with_env_filter(tracing_subscriber::EnvFilter::from_default_env())
        .with_writer(std::io::stderr)
        .init();

    match run_cli(Cli::parse()).await {
        Ok(code) => code,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(2)
        }
    }
}

fn print_json(v: &Value) {
    println!(
        "{}",
        serde_json::to_string_pretty(v).unwrap_or_else(|_| v.to_string())
    );
}

fn ok_exit_code(resp: &Value) -> ExitCode {
    if resp.get("ok").and_then(Value::as_bool).unwrap_or(false) {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn insert_opt(body: &mut Value, key: &str, val: Option<Value>) {
    if let (Some(v), Some(m)) = (val, body.as_object_mut()) {
        m.insert(key.to_owned(), v);
    }
}

fn connect(top: &ConnArgs, sub: &ConnArgs) -> Result<LeanClient, ApiError> {
    LeanClient::from_conn(&top.merged_with(sub)?)
}

fn print_diagnostics(resp: &Value) {
    let ok = resp.get("ok").and_then(Value::as_bool).unwrap_or(false);
    let cached = if resp.get("cached").and_then(Value::as_bool).unwrap_or(false) {
        " (cached)"
    } else {
        ""
    };
    let ms = resp
        .get("elapsed_ms")
        .or_else(|| resp.get("lsp_elapsed_ms"))
        .and_then(Value::as_f64)
        .unwrap_or(0.0);
    println!(
        "{}{} in {} ms (errors={}, warnings={})",
        if ok { "OK" } else { "FAILED" },
        cached,
        ms,
        resp.get("error_count").and_then(Value::as_u64).unwrap_or(0),
        resp.get("warning_count")
            .and_then(Value::as_u64)
            .unwrap_or(0)
    );
    if let Some(diags) = resp.get("diagnostics").and_then(Value::as_array) {
        for d in diags {
            println!(
                "  {}:{}:{}: {}: {}",
                d.get("file").and_then(Value::as_str).unwrap_or("?"),
                d.get("line").and_then(Value::as_u64).unwrap_or(0),
                d.get("col").and_then(Value::as_u64).unwrap_or(0),
                d.get("severity").and_then(Value::as_str).unwrap_or("info"),
                d.get("message").and_then(Value::as_str).unwrap_or(""),
            );
        }
    }
}

fn read_stdin_string() -> Result<String, ApiError> {
    let mut buf = String::new();
    std::io::stdin()
        .read_to_string(&mut buf)
        .map_err(|e| ApiError::bad_request("stdin_read_failed", format!("{e}")))?;
    Ok(buf)
}

fn read_file_or_stdin(path: &str, file_name: Option<&str>) -> Result<(String, String), ApiError> {
    if path == "-" {
        return Ok((
            read_stdin_string()?,
            file_name.unwrap_or("Scratch.lean").to_owned(),
        ));
    }
    let p = Path::new(path);
    let text = fs::read_to_string(p).map_err(|e| {
        ApiError::bad_request("read_failed", format!("cannot read {}: {e}", p.display()))
    })?;
    let name = file_name
        .map(ToOwned::to_owned)
        .or_else(|| p.file_name().map(|s| s.to_string_lossy().into_owned()))
        .unwrap_or_else(|| "Scratch.lean".to_owned());
    Ok((text, name))
}

fn read_source_and_position(
    stdin: bool,
    file_name: Option<&str>,
    position: &[String],
) -> Result<(String, String, u32, Option<u32>), ApiError> {
    if stdin {
        if position.len() != 1 {
            return Err(ApiError::bad_request(
                "invalid_args",
                "with --stdin, provide LINE or LINE:COL",
            ));
        }
        let (line, col) = parse_line_col(&position[0])?;
        return Ok((
            read_stdin_string()?,
            file_name.unwrap_or("Scratch.lean").to_owned(),
            line,
            col,
        ));
    }
    if position.len() != 2 {
        return Err(ApiError::bad_request(
            "invalid_args",
            "provide FILE and LINE[:COL] (or use --stdin LINE[:COL])",
        ));
    }
    let (content, fname) = read_file_or_stdin(&position[0], file_name)?;
    let (line, col) = parse_line_col(&position[1])?;
    Ok((content, fname, line, col))
}

fn collect_dir_files(root: &Path) -> Result<BTreeMap<String, String>, ApiError> {
    let mut files = BTreeMap::new();
    let mut it = walkdir::WalkDir::new(root)
        .follow_links(false)
        .sort_by_file_name()
        .into_iter();
    while let Some(entry_res) = it.next() {
        let entry =
            entry_res.map_err(|e| ApiError::bad_request("dir_scan_failed", format!("{e}")))?;
        let depth = entry.depth();
        if depth == 0 {
            continue;
        }
        if depth == 1 && matches!(entry.file_name().to_str(), Some(".lake" | ".git")) {
            if entry.file_type().is_dir() {
                it.skip_current_dir();
            }
            continue;
        }
        if entry.file_type().is_file()
            && entry
                .file_name()
                .to_str()
                .is_some_and(|n| n.ends_with(".lean"))
            && let Ok(rel) = entry.path().strip_prefix(root)
        {
            let text = fs::read_to_string(entry.path())
                .map_err(|e| ApiError::bad_request("dir_scan_failed", format!("{e}")))?;
            files.insert(rel.to_string_lossy().into_owned(), text);
        }
    }
    Ok(files)
}

async fn run_cli(cli: Cli) -> Result<ExitCode, ApiError> {
    match cli.command {
        Command::Serve(args) => {
            if cli.conn.has_any() {
                return Err(ApiError::bad_request(
                    "invalid_args",
                    "pass --socket, --token, or --token-file after `serve` (not as top-level client flags)",
                ));
            }
            let args = *args;
            let projects = resolve_projects_from_cli(&args.projects, &args.toolchains)?;
            let token = resolve_token_opt(args.token.as_deref(), args.token_file.as_deref())?;
            let work_root = if args.work_root.is_absolute() {
                args.work_root
            } else {
                std::env::current_dir()
                    .unwrap_or_else(|_| PathBuf::from("."))
                    .join(args.work_root)
            };
            let mut cfg = ServerConfig::new(work_root, projects);
            cfg.host = args.host;
            cfg.port = args.port;
            cfg.socket_path = args.socket;
            cfg.bearer_token = token.clone();
            cfg.sandbox_mode = args.sandbox;
            cfg.inbox_bin = args.inbox;
            cfg.max_lsp_sessions = args.max_lsp_sessions;
            cfg.max_concurrent_checks = args.max_concurrent_checks;
            cfg.ephemeral_slots_per_layer = args.ephemeral_slots;
            cfg.lsp_threads_per_session = args.lsp_threads;
            cfg.lsp_max_memory_mb = args.lsp_max_memory_mb;
            cfg.lsp_max_heartbeats = Some(args.lsp_max_heartbeats);
            cfg.lsp_dependency_build_mode = args.lsp_dependency_build_mode;
            cfg.max_session_mem_mb = args.max_session_mem_mb;
            cfg.build_slots = args.build_slots;
            cfg.build_memory_headroom_mb = args.build_memory_headroom_mb;
            cfg.lsp_idle_ttl_s = args.lsp_idle_ttl;
            cfg.file_idle_ttl_s = args.file_idle_ttl;
            cfg.workspace_ttl_s = args.workspace_ttl;
            cfg.ephemeral_cache_size = args.ephemeral_cache_size;
            cfg.metrics_jsonl = args.metrics_jsonl;
            cfg.extra_ro_binds = args.extra_ro_binds;

            let (host, port, sock) = (cfg.host.clone(), cfg.port, cfg.socket_path.clone());
            let engine = LeanEngine::new(cfg, EngineHooks::default())?;
            serve_http(engine, Some(&host), Some(port), sock, token).await?;
            Ok(ExitCode::SUCCESS)
        }
        Command::Health { conn } => {
            print_json(&connect(&cli.conn, &conn)?.get("/v1/health").await?);
            Ok(ExitCode::SUCCESS)
        }
        Command::Projects { json, conn } => {
            let resp = connect(&cli.conn, &conn)?.get("/v1/projects").await?;
            let items = resp.get("projects").cloned().unwrap_or_else(|| json!([]));
            if json {
                print_json(&items);
            } else if let Some(arr) = items.as_array() {
                if arr.is_empty() {
                    println!("No projects registered.");
                } else {
                    for p in arr {
                        let kind = if p.get("promoted").and_then(Value::as_bool).unwrap_or(false) {
                            "layer"
                        } else {
                            "project"
                        };
                        println!(
                            "{} ({kind})  toolchain={}  path={}",
                            p.get("name").and_then(Value::as_str).unwrap_or("?"),
                            p.get("toolchain").and_then(Value::as_str).unwrap_or("?"),
                            p.get("path").and_then(Value::as_str).unwrap_or("?"),
                        );
                    }
                }
            }
            Ok(ExitCode::SUCCESS)
        }
        Command::Check(args) => {
            let client = connect(&cli.conn, &args.conn)?;
            let (content, fname) = if args.stdin {
                (
                    read_stdin_string()?,
                    args.file_name.unwrap_or_else(|| "Scratch.lean".to_owned()),
                )
            } else if let Some(ref fp) = args.file {
                read_file_or_stdin(fp, args.file_name.as_deref())?
            } else {
                return Err(ApiError::bad_request(
                    "invalid_args",
                    "provide a Lean file path or --stdin",
                ));
            };
            let resp = client
                .post(
                    "/v1/check",
                    &json!({
                        "project": args.project,
                        "content": content,
                        "file": fname,
                        "timeout_s": args.timeout,
                        "include_error_goals": args.include_error_goals,
                        "max_error_goals": args.max_error_goals,
                    }),
                )
                .await?;
            if args.json {
                print_json(&resp);
            } else {
                print_diagnostics(&resp);
            }
            Ok(ok_exit_code(&resp))
        }
        Command::Goal(args) => {
            let client = connect(&cli.conn, &args.conn)?;
            let (content, fname, line, col) =
                read_source_and_position(args.stdin, args.file_name.as_deref(), &args.position)?;
            let mut body = json!({
                "project": args.project, "content": content, "file": fname,
                "line": line, "timeout_s": args.timeout,
            });
            insert_opt(&mut body, "col", col.map(|c| json!(c)));
            print_json(&client.post("/v1/goal", &body).await?);
            Ok(ExitCode::SUCCESS)
        }
        Command::Hover(args) => {
            let client = connect(&cli.conn, &args.conn)?;
            let (content, fname, line, col_opt) =
                read_source_and_position(args.stdin, args.file_name.as_deref(), &args.position)?;
            let col = col_opt
                .ok_or_else(|| ApiError::bad_request("invalid_args", "hover requires LINE:COL"))?;
            let resp = client
                .post(
                    "/v1/hover",
                    &json!({
                        "project": args.project, "content": content, "file": fname,
                        "line": line, "col": col, "timeout_s": args.timeout,
                    }),
                )
                .await?;
            print_json(&resp);
            Ok(ExitCode::SUCCESS)
        }
        Command::Definition(args) => {
            let q = args.query;
            let client = connect(&cli.conn, &q.conn)?;
            let (content, fname, line, col_opt) =
                read_source_and_position(q.stdin, q.file_name.as_deref(), &q.position)?;
            let col = col_opt.ok_or_else(|| {
                ApiError::bad_request("invalid_args", "definition requires LINE:COL")
            })?;
            let resp = client
                .post(
                    "/v1/definition",
                    &json!({
                        "project": q.project, "content": content, "file": fname,
                        "line": line, "col": col, "preview_lines": args.preview_lines,
                        "timeout_s": q.timeout,
                    }),
                )
                .await?;
            print_json(&resp);
            Ok(ExitCode::SUCCESS)
        }
        Command::BatchCheck(args) => {
            let client = connect(&cli.conn, &args.conn)?;
            let mut items = Vec::new();
            if !args.files.is_empty() {
                for p in &args.files {
                    let (content, fname) = read_file_or_stdin(&p.to_string_lossy(), None)?;
                    items.push(json!({ "file": fname, "content": content }));
                }
            } else {
                for line in read_stdin_string()?
                    .lines()
                    .filter(|l| !l.trim().is_empty())
                {
                    items.push(serde_json::from_str::<Value>(line).map_err(|e| {
                        ApiError::bad_request("invalid_jsonl", format!("invalid JSONL line: {e}"))
                    })?);
                }
            }
            let mut body = json!({
                "project": args.project, "items": items, "timeout_s": args.timeout,
            });
            insert_opt(&mut body, "max_workers", args.max_workers.map(|w| json!(w)));
            let resp = client.post("/v1/batch/check", &body).await?;
            if args.json {
                print_json(&resp);
            } else {
                println!(
                    "Batch: {}/{} passed (elapsed_ms={})",
                    resp.get("passed").and_then(Value::as_u64).unwrap_or(0),
                    resp.get("count").and_then(Value::as_u64).unwrap_or(0),
                    resp.get("elapsed_ms")
                        .and_then(Value::as_f64)
                        .unwrap_or(0.0),
                );
            }
            Ok(ok_exit_code(&resp))
        }
        Command::Warm(args) => {
            let client = connect(&cli.conn, &args.conn)?;
            let resp = client
                .post(
                    &format!("/v1/projects/{}/warm", args.project),
                    &json!({
                        "imports": args.imports, "count": args.count,
                        "wait": args.wait, "timeout_s": args.timeout,
                    }),
                )
                .await?;
            print_json(&resp);
            Ok(ExitCode::SUCCESS)
        }
        Command::Bench(args) => {
            let client = connect(&cli.conn, &args.conn)?;
            let levels: Vec<usize> = args
                .concurrency
                .split(',')
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(|tok| {
                    tok.parse::<usize>().map_err(|_| {
                        ApiError::bad_request(
                            "invalid_concurrency",
                            format!("invalid integer: {tok:?}"),
                        )
                    })
                })
                .collect::<Result<_, _>>()?;
            let report = run_benchmark(
                &client,
                &args.project,
                &args.import_header,
                &levels,
                args.checks_per_level,
                args.timeout,
            )
            .await?;
            if args.json {
                print_json(&report);
            } else {
                print!("{}", format_benchmark_markdown(&report));
            }
            Ok(ExitCode::SUCCESS)
        }
        Command::Project { sub } => match sub {
            ProjectSubcommand::Init {
                dest,
                repo,
                toolchain,
                no_cache,
            } => {
                print_json(&init_project_dir(
                    &dest,
                    repo.as_deref(),
                    toolchain.as_deref(),
                    !no_cache,
                )?);
                Ok(ExitCode::SUCCESS)
            }
        },
        Command::Work { conn, sub } => {
            let client = connect(&cli.conn, &conn.into())?;
            run_work_subcommand(&client, sub).await
        }
        Command::Mcp(args) => {
            let client = connect(&cli.conn, &args.conn)?;
            let dir = if args.dir.is_absolute() {
                args.dir
            } else {
                std::env::current_dir()
                    .unwrap_or_else(|_| PathBuf::from("."))
                    .join(args.dir)
            };
            let server = McpServer::new(client, args.project, args.workspace, dir);
            server.run_stdio().await?;
            Ok(ExitCode::SUCCESS)
        }
    }
}

async fn run_work_subcommand(
    client: &LeanClient,
    sub: WorkSubcommand,
) -> Result<ExitCode, ApiError> {
    match sub {
        WorkSubcommand::Sync {
            workspace_id,
            project,
            dir,
            files,
            deleted,
            full,
            json: _,
        } => {
            let mut map = match dir {
                Some(ref d) => collect_dir_files(d)?,
                None => BTreeMap::new(),
            };
            for spec in &files {
                let (rel, local) = parse_kv(spec, "--file")?;
                let content = fs::read_to_string(&local).map_err(|e| {
                    ApiError::bad_request("read_failed", format!("cannot read {local}: {e}"))
                })?;
                map.insert(rel, content);
            }
            let resp = client
                .post(
                    &format!("/v1/workspaces/{workspace_id}/sync"),
                    &json!({
                        "project": project, "files": map,
                        "deleted_files": deleted, "full": full,
                    }),
                )
                .await?;
            print_json(&resp);
            Ok(ExitCode::SUCCESS)
        }
        WorkSubcommand::Rebase {
            workspace_id,
            layer,
            json: _,
        } => {
            let resp = client
                .post(
                    &format!("/v1/workspaces/{workspace_id}/rebase"),
                    &json!({ "layer": layer }),
                )
                .await?;
            print_json(&resp);
            Ok(ExitCode::SUCCESS)
        }
        WorkSubcommand::Check {
            workspace_id,
            files,
            timeout,
            include_error_goals,
            max_error_goals,
            sync_local,
            project,
            json: as_json,
        } => {
            if auto_sync_enabled(sync_local) {
                client
                    .sync_local_files(&workspace_id, project.as_deref(), &files)
                    .await?;
            }
            let resp = client
                .post(
                    &format!("/v1/workspaces/{workspace_id}/check"),
                    &json!({
                        "files": files, "timeout_s": timeout,
                        "include_error_goals": include_error_goals,
                        "max_error_goals": max_error_goals,
                    }),
                )
                .await?;
            if as_json {
                print_json(&resp);
            } else {
                print_diagnostics(&resp);
            }
            Ok(ok_exit_code(&resp))
        }
        WorkSubcommand::Goal {
            workspace_id,
            file,
            position,
            timeout,
            sync_local,
            project,
            json: _,
        } => {
            if auto_sync_enabled(sync_local) {
                client
                    .sync_local_files(
                        &workspace_id,
                        project.as_deref(),
                        std::slice::from_ref(&file),
                    )
                    .await?;
            }
            let (line, col) = parse_line_col(&position)?;
            let mut body = json!({ "file": file, "line": line, "timeout_s": timeout });
            insert_opt(&mut body, "col", col.map(|c| json!(c)));
            print_json(
                &client
                    .post(&format!("/v1/workspaces/{workspace_id}/goal"), &body)
                    .await?,
            );
            Ok(ExitCode::SUCCESS)
        }
        WorkSubcommand::Hover {
            workspace_id,
            file,
            position,
            timeout,
            sync_local,
            project,
            json: _,
        } => {
            if auto_sync_enabled(sync_local) {
                client
                    .sync_local_files(
                        &workspace_id,
                        project.as_deref(),
                        std::slice::from_ref(&file),
                    )
                    .await?;
            }
            let (line, col_opt) = parse_line_col(&position)?;
            let col = col_opt
                .ok_or_else(|| ApiError::bad_request("invalid_args", "hover requires LINE:COL"))?;
            let resp = client
                .post(
                    &format!("/v1/workspaces/{workspace_id}/hover"),
                    &json!({ "file": file, "line": line, "col": col, "timeout_s": timeout }),
                )
                .await?;
            print_json(&resp);
            Ok(ExitCode::SUCCESS)
        }
        WorkSubcommand::Definition {
            workspace_id,
            file,
            position,
            preview_lines,
            timeout,
            sync_local,
            project,
            json: _,
        } => {
            if auto_sync_enabled(sync_local) {
                client
                    .sync_local_files(
                        &workspace_id,
                        project.as_deref(),
                        std::slice::from_ref(&file),
                    )
                    .await?;
            }
            let (line, col_opt) = parse_line_col(&position)?;
            let col = col_opt.ok_or_else(|| {
                ApiError::bad_request("invalid_args", "definition requires LINE:COL")
            })?;
            let resp = client
                .post(
                    &format!("/v1/workspaces/{workspace_id}/definition"),
                    &json!({
                        "file": file, "line": line, "col": col,
                        "preview_lines": preview_lines, "timeout_s": timeout,
                    }),
                )
                .await?;
            print_json(&resp);
            Ok(ExitCode::SUCCESS)
        }
        WorkSubcommand::Build {
            workspace_id,
            targets,
            invalidate,
            no_old,
            timeout,
            json: _,
        } => {
            let mut body = json!({
                "targets": targets, "old": !no_old, "invalidate_dependents_of": invalidate,
            });
            insert_opt(&mut body, "timeout_s", timeout.map(|t| json!(t)));
            let resp = client
                .post(&format!("/v1/workspaces/{workspace_id}/build"), &body)
                .await?;
            print_json(&resp);
            Ok(ok_exit_code(&resp))
        }
        WorkSubcommand::Builds {
            workspace_id,
            build_id,
            cancel,
            wait,
            targets,
            all,
            timeout,
            json: _,
        } => {
            if let Some(bid) = build_id {
                let resp = if cancel {
                    client.delete(&format!("/v1/builds/{bid}")).await?
                } else {
                    client.get(&format!("/v1/builds/{bid}")).await?
                };
                print_json(&resp);
                return Ok(ExitCode::SUCCESS);
            }
            let ws_id = workspace_id.ok_or_else(|| {
                ApiError::bad_request(
                    "invalid_args",
                    "provide WORKSPACE_ID (to submit) or --build-id ID (to inspect/cancel)",
                )
            })?;
            if targets.is_empty() && !all {
                return Err(ApiError::bad_request(
                    "invalid_args",
                    "pass --target <MODULE> (or --all for a full workspace build), or --build-id <ID> to inspect/cancel an existing build",
                ));
            }
            let mut body = json!({ "targets": targets, "wait": wait });
            insert_opt(&mut body, "timeout_s", timeout.map(|t| json!(t)));
            print_json(
                &client
                    .post(&format!("/v1/workspaces/{ws_id}/builds"), &body)
                    .await?,
            );
            Ok(ExitCode::SUCCESS)
        }
        WorkSubcommand::Axioms {
            workspace_id,
            module,
            declarations,
            timeout,
            json: _,
        } => {
            let resp = client
                .post(
                    &format!("/v1/workspaces/{workspace_id}/axioms"),
                    &json!({ "module": module, "declarations": declarations, "timeout_s": timeout }),
                )
                .await?;
            print_json(&resp);
            Ok(ExitCode::SUCCESS)
        }
        WorkSubcommand::Analyze {
            workspace_id,
            files,
            json: _,
        } => {
            let resp = client
                .post(
                    &format!("/v1/workspaces/{workspace_id}/analyze"),
                    &json!({ "files": files }),
                )
                .await?;
            print_json(&resp);
            Ok(ExitCode::SUCCESS)
        }
        WorkSubcommand::Promote {
            workspace_id,
            name,
            json: _,
        } => {
            let body = name.map_or_else(|| json!({}), |n| json!({ "name": n }));
            print_json(
                &client
                    .post(&format!("/v1/workspaces/{workspace_id}/promote"), &body)
                    .await?,
            );
            Ok(ExitCode::SUCCESS)
        }
        WorkSubcommand::Delete {
            workspace_id,
            json: _,
        } => {
            print_json(
                &client
                    .delete(&format!("/v1/workspaces/{workspace_id}"))
                    .await?,
            );
            Ok(ExitCode::SUCCESS)
        }
    }
}
