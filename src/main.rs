//! `lean-server` CLI entrypoint.

use clap::{Args, Parser, Subcommand};
use lean_server::engine::LeanEngine;
use lean_server::http::{LeanClient, auto_sync_enabled, run_benchmark, serve_http};
use lean_server::lean::ApiError;
use lean_server::mcp::McpServer;
use lean_server::projects::init_project_dir;
use lean_server::{
    SandboxMode, ServerConfig, parse_kv, parse_line_col, resolve_projects_from_cli,
    resolve_token_opt,
};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

#[derive(Debug, Parser)]
#[command(
    name = "lean-server",
    version,
    about = "Shared Lean 4 server with dynamic warm worker pooling and copy-on-write layers"
)]
struct Cli {
    #[command(flatten)]
    conn: ConnArgs,
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Clone, Default, Args)]
struct ConnArgs {
    #[arg(long)]
    url: Option<String>,
    #[arg(long)]
    socket: Option<PathBuf>,
    #[arg(long, conflicts_with = "token_file")]
    token: Option<String>,
    #[arg(long, conflicts_with = "token")]
    token_file: Option<PathBuf>,
}

impl ConnArgs {
    fn has_any(&self) -> bool {
        self.url.is_some()
            || self.socket.is_some()
            || self.token.is_some()
            || self.token_file.is_some()
    }

    fn connect(&self, sub: &Self) -> Result<LeanClient, ApiError> {
        let token = sub.token.clone().or_else(|| self.token.clone());
        let token_file = sub.token_file.clone().or_else(|| self.token_file.clone());
        if token.is_some() && token_file.is_some() {
            return Err(ApiError::bad_request(
                "invalid_args",
                "cannot specify both --token and --token-file",
            ));
        }
        LeanClient::from_env_or_args(
            sub.url.clone().or_else(|| self.url.clone()),
            sub.socket.clone().or_else(|| self.socket.clone()),
            token,
            token_file,
        )
    }
}

#[derive(Debug, Clone, Default, Args)]
struct WorkConnArgs {
    #[arg(long, global = true)]
    url: Option<String>,
    #[arg(long, global = true)]
    socket: Option<PathBuf>,
    #[arg(long, global = true, conflicts_with = "token_file")]
    token: Option<String>,
    #[arg(long, global = true, conflicts_with = "token")]
    token_file: Option<PathBuf>,
}

impl From<WorkConnArgs> for ConnArgs {
    fn from(w: WorkConnArgs) -> Self {
        Self {
            url: w.url,
            socket: w.socket,
            token: w.token,
            token_file: w.token_file,
        }
    }
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Start the Lean HTTP / Unix-socket server.
    Serve(Box<ServeArgs>),
    /// Query server health and host metrics.
    Health {
        #[command(flatten)]
        conn: ConnArgs,
    },
    /// List registered projects and promoted layers.
    Projects {
        #[arg(long)]
        json: bool,
        #[command(flatten)]
        conn: ConnArgs,
    },
    /// Type-check a single Lean file or stdin snippet.
    Check(CheckArgs),
    /// Inspect tactic goal state at LINE or LINE:COL.
    Goal(GoalArgs),
    /// Run a latency and concurrency benchmark against a running server.
    Bench(BenchArgs),
    /// Bootstrap a local Lean project directory.
    Project {
        #[command(subcommand)]
        sub: ProjectSubcommand,
    },
    /// Persistent multi-file workspace operations.
    Work {
        #[command(flatten)]
        conn: WorkConnArgs,
        #[command(subcommand)]
        sub: WorkSubcommand,
    },
    /// Run a stdio JSON-RPC 2.0 MCP server backed by a lean-server daemon.
    Mcp {
        #[command(flatten)]
        conn: ConnArgs,
        #[arg(long)]
        project: String,
        #[arg(long)]
        workspace: String,
        #[arg(long)]
        dir: PathBuf,
    },
}

#[derive(Debug, Args)]
struct ServeArgs {
    #[arg(long, default_value = ".lean-server-work")]
    work_root: PathBuf,
    #[arg(long, default_value = "127.0.0.1")]
    host: String,
    #[arg(long, default_value_t = 8765)]
    port: u16,
    #[arg(long)]
    socket: Option<PathBuf>,
    #[arg(long, conflicts_with = "token_file")]
    token: Option<String>,
    #[arg(long, conflicts_with = "token")]
    token_file: Option<PathBuf>,
    #[arg(long, value_enum, default_value_t = SandboxMode::Auto)]
    sandbox: SandboxMode,
    #[arg(long = "project", value_name = "NAME=PATH")]
    projects: Vec<String>,
    #[arg(long = "toolchain", value_name = "TAG=PATH")]
    toolchains: Vec<String>,
    #[arg(long)]
    max_lsp_sessions: Option<usize>,
    #[arg(long)]
    max_concurrent_checks: Option<usize>,
    #[arg(long)]
    ephemeral_slots: Option<usize>,
    #[arg(long)]
    lsp_threads: Option<usize>,
    #[arg(long)]
    lsp_max_memory_mb: Option<u64>,
    #[arg(long, default_value_t = 400_000)]
    lsp_max_heartbeats: u64,
    #[arg(long, value_parser = ["never", "once", "always"])]
    lsp_dependency_build_mode: Option<String>,
    #[arg(long)]
    max_session_mem_mb: Option<u64>,
    #[arg(long)]
    build_slots: Option<usize>,
    #[arg(long)]
    build_memory_headroom_mb: Option<u64>,
    #[arg(long, default_value_t = 900.0)]
    lsp_idle_ttl: f64,
    #[arg(long, default_value_t = 600.0)]
    file_idle_ttl: f64,
    #[arg(long, default_value_t = 1800.0)]
    workspace_ttl: f64,
    #[arg(long, default_value_t = 256)]
    ephemeral_cache_size: usize,
}

#[derive(Debug, Args)]
struct CheckArgs {
    #[command(flatten)]
    conn: ConnArgs,
    #[arg(long)]
    project: String,
    #[arg(long)]
    stdin: bool,
    #[arg(long)]
    file_name: Option<String>,
    #[arg(long, default_value_t = 120.0)]
    timeout: f64,
    #[arg(long)]
    include_error_goals: bool,
    #[arg(long, default_value_t = 3)]
    max_error_goals: usize,
    #[arg(long)]
    json: bool,
    file: Option<String>,
}

#[derive(Debug, Args)]
struct GoalArgs {
    #[command(flatten)]
    conn: ConnArgs,
    #[arg(long)]
    project: String,
    #[arg(long)]
    stdin: bool,
    #[arg(long)]
    file_name: Option<String>,
    #[arg(long, default_value_t = 30.0)]
    timeout: f64,
    #[arg(long)]
    json: bool,
    #[arg(required = true)]
    position: Vec<String>,
}

#[derive(Debug, Args)]
struct BenchArgs {
    #[command(flatten)]
    conn: ConnArgs,
    #[arg(long)]
    project: String,
    #[arg(long = "import", default_value = "")]
    import_header: String,
    #[arg(long, default_value = "1,2,4,8")]
    concurrency: String,
    #[arg(long, default_value_t = 8)]
    checks_per_level: usize,
    #[arg(long, default_value_t = 120.0)]
    timeout: f64,
    #[arg(long)]
    json: bool,
}

#[derive(Debug, Subcommand)]
enum ProjectSubcommand {
    Init {
        dest: PathBuf,
        #[arg(long)]
        repo: Option<String>,
        #[arg(long)]
        toolchain: Option<String>,
        #[arg(long)]
        no_cache: bool,
    },
}

#[derive(Debug, Subcommand)]
enum WorkSubcommand {
    Sync {
        workspace_id: String,
        #[arg(long)]
        project: String,
        #[arg(long)]
        dir: Option<PathBuf>,
        #[arg(long = "file", value_name = "REL=LOCAL_PATH")]
        files: Vec<String>,
        #[arg(long = "delete")]
        deleted: Vec<String>,
        #[arg(long)]
        full: bool,
        #[arg(long)]
        json: bool,
    },
    Rebase {
        workspace_id: String,
        #[arg(long = "layer", alias = "project")]
        layer: String,
        #[arg(long)]
        json: bool,
    },
    Check {
        workspace_id: String,
        #[arg(required = true)]
        files: Vec<String>,
        #[arg(long, default_value_t = 120.0)]
        timeout: f64,
        #[arg(long)]
        include_error_goals: bool,
        #[arg(long, default_value_t = 3)]
        max_error_goals: usize,
        #[arg(long)]
        sync_local: bool,
        #[arg(long)]
        project: Option<String>,
        #[arg(long)]
        json: bool,
    },
    Goal {
        workspace_id: String,
        file: String,
        position: String,
        #[arg(long, default_value_t = 30.0)]
        timeout: f64,
        #[arg(long)]
        sync_local: bool,
        #[arg(long)]
        project: Option<String>,
        #[arg(long)]
        json: bool,
    },
    Build {
        workspace_id: String,
        #[arg(long = "target")]
        targets: Vec<String>,
        /// Required when omitting `--target` to avoid accidentally rebuilding the entire project.
        #[arg(long)]
        all: bool,
        #[arg(long = "invalidate")]
        invalidate: Vec<String>,
        #[arg(long)]
        no_old: bool,
        #[arg(long)]
        timeout: Option<f64>,
        #[arg(long)]
        json: bool,
    },
    Axioms {
        workspace_id: String,
        #[arg(long)]
        module: String,
        #[arg(required = true)]
        declarations: Vec<String>,
        #[arg(long, default_value_t = 60.0)]
        timeout: f64,
        #[arg(long)]
        json: bool,
    },
    Promote {
        workspace_id: String,
        #[arg(long)]
        name: Option<String>,
        #[arg(long)]
        json: bool,
    },
    Delete {
        workspace_id: String,
        #[arg(long)]
        json: bool,
    },
}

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

fn ok_code(resp: &Value) -> ExitCode {
    if resp.get("ok").and_then(Value::as_bool).unwrap_or(false) {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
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
            .unwrap_or(0),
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

fn read_stdin() -> Result<String, ApiError> {
    let mut buf = String::new();
    std::io::stdin()
        .read_to_string(&mut buf)
        .map_err(|e| ApiError::bad_request("stdin_read_failed", format!("{e}")))?;
    Ok(buf)
}

fn read_file_or_stdin(path: &str, name_opt: Option<&str>) -> Result<(String, String), ApiError> {
    if path == "-" {
        return Ok((read_stdin()?, name_opt.unwrap_or("Scratch.lean").to_owned()));
    }
    let p = Path::new(path);
    let text = fs::read_to_string(p).map_err(|e| {
        ApiError::bad_request("read_failed", format!("cannot read {}: {e}", p.display()))
    })?;
    let name = name_opt
        .map(ToOwned::to_owned)
        .or_else(|| p.file_name().map(|s| s.to_string_lossy().into_owned()))
        .unwrap_or_else(|| "Scratch.lean".to_owned());
    Ok((text, name))
}

fn collect_dir_files(root: &Path) -> Result<BTreeMap<String, String>, ApiError> {
    let mut files = BTreeMap::new();
    let mut it = walkdir::WalkDir::new(root)
        .follow_links(false)
        .sort_by_file_name()
        .into_iter();
    while let Some(res) = it.next() {
        let e = res.map_err(|e| ApiError::bad_request("dir_scan_failed", format!("{e}")))?;
        if e.depth() == 0 {
            continue;
        }
        if e.depth() == 1 && matches!(e.file_name().to_str(), Some(".lake" | ".git")) {
            if e.file_type().is_dir() {
                it.skip_current_dir();
            }
            continue;
        }
        if e.file_type().is_file()
            && e.file_name().to_str().is_some_and(|n| n.ends_with(".lean"))
            && let Ok(rel) = e.path().strip_prefix(root)
        {
            files.insert(
                rel.to_string_lossy().into_owned(),
                fs::read_to_string(e.path())
                    .map_err(|e| ApiError::bad_request("dir_scan_failed", format!("{e}")))?,
            );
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
                    "pass --socket, --token, or --token-file after `serve`",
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
            let (host, port, sock) = (cfg.host.clone(), cfg.port, cfg.socket_path.clone());
            let engine = LeanEngine::new(cfg)?;
            serve_http(engine, Some(&host), Some(port), sock, token).await?;
            Ok(ExitCode::SUCCESS)
        }
        Command::Health { conn } => {
            print_json(&cli.conn.connect(&conn)?.get("/v1/health").await?);
            Ok(ExitCode::SUCCESS)
        }
        Command::Projects { json, conn } => {
            let resp = cli.conn.connect(&conn)?.get("/v1/projects").await?;
            let items = resp.get("projects").cloned().unwrap_or_else(|| json!([]));
            if json {
                print_json(&items);
            } else if let Some(arr) = items.as_array() {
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
            Ok(ExitCode::SUCCESS)
        }
        Command::Check(args) => {
            let client = cli.conn.connect(&args.conn)?;
            let (content, fname) = if args.stdin {
                (
                    read_stdin()?,
                    args.file_name.unwrap_or_else(|| "Scratch.lean".into()),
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
            Ok(ok_code(&resp))
        }
        Command::Goal(args) => {
            let client = cli.conn.connect(&args.conn)?;
            let (content, fname, line, col) = if args.stdin {
                if args.position.len() != 1 {
                    return Err(ApiError::bad_request(
                        "invalid_args",
                        "with --stdin, provide LINE or LINE:COL",
                    ));
                }
                let (l, c) = parse_line_col(&args.position[0])?;
                (
                    read_stdin()?,
                    args.file_name.unwrap_or_else(|| "Scratch.lean".into()),
                    l,
                    c,
                )
            } else {
                if args.position.len() != 2 {
                    return Err(ApiError::bad_request(
                        "invalid_args",
                        "provide FILE and LINE[:COL]",
                    ));
                }
                let (txt, f) = read_file_or_stdin(&args.position[0], args.file_name.as_deref())?;
                let (l, c) = parse_line_col(&args.position[1])?;
                (txt, f, l, c)
            };
            let mut body = json!({
                "project": args.project, "content": content, "file": fname,
                "line": line, "timeout_s": args.timeout,
            });
            if let (Some(c), Some(m)) = (col, body.as_object_mut()) {
                m.insert("col".into(), json!(c));
            }
            print_json(&client.post("/v1/goal", &body).await?);
            Ok(ExitCode::SUCCESS)
        }
        Command::Bench(args) => {
            let client = cli.conn.connect(&args.conn)?;
            let levels: Vec<usize> = args
                .concurrency
                .split(',')
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(|t| {
                    t.parse::<usize>().map_err(|_| {
                        ApiError::bad_request(
                            "invalid_concurrency",
                            format!("invalid integer: {t:?}"),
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
            print_json(&report);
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
        Command::Mcp {
            conn,
            project,
            workspace,
            dir,
        } => {
            let client = cli.conn.connect(&conn)?;
            let abs = if dir.is_absolute() {
                dir
            } else {
                std::env::current_dir()
                    .unwrap_or_else(|_| PathBuf::from("."))
                    .join(dir)
            };
            McpServer::new(client, project, workspace, abs)
                .run_stdio()
                .await?;
            Ok(ExitCode::SUCCESS)
        }
        Command::Work { conn, sub } => {
            let client = cli.conn.connect(&conn.into())?;
            run_work(&client, sub).await
        }
    }
}

async fn run_work(client: &LeanClient, sub: WorkSubcommand) -> Result<ExitCode, ApiError> {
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
                map.insert(
                    rel,
                    fs::read_to_string(&local).map_err(|e| {
                        ApiError::bad_request("read_failed", format!("cannot read {local}: {e}"))
                    })?,
                );
            }
            let resp = client
                .post(
                    &format!("/v1/workspaces/{workspace_id}/sync"),
                    &json!({ "project": project, "files": map, "deleted_files": deleted, "full": full }),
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
                        "files": files,
                        "timeout_s": timeout,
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
            Ok(ok_code(&resp))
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
            if let (Some(c), Some(m)) = (col, body.as_object_mut()) {
                m.insert("col".into(), json!(c));
            }
            print_json(
                &client
                    .post(&format!("/v1/workspaces/{workspace_id}/goal"), &body)
                    .await?,
            );
            Ok(ExitCode::SUCCESS)
        }
        WorkSubcommand::Build {
            workspace_id,
            targets,
            all,
            invalidate,
            no_old,
            timeout,
            json: as_json,
        } => {
            if targets.is_empty() && invalidate.is_empty() && !all {
                return Err(ApiError::bad_request(
                    "missing_build_target",
                    "specify at least one --target MODULE (or pass --all to build all default Lake targets)",
                ));
            }
            let mut body = json!({
                "targets": targets,
                "old": !no_old,
                "invalidate_dependents_of": invalidate,
            });
            if let (Some(t), Some(m)) = (timeout, body.as_object_mut()) {
                m.insert("timeout_s".into(), json!(t));
            }
            let resp = client
                .post(&format!("/v1/workspaces/{workspace_id}/build"), &body)
                .await?;
            if as_json {
                print_json(&resp);
            } else {
                println!(
                    "Build {} (exit={:?})",
                    resp.get("state").and_then(Value::as_str).unwrap_or("?"),
                    resp.get("exit_code").and_then(Value::as_i64),
                );
                if let Some(log) = resp.get("log").and_then(Value::as_str)
                    && !log.is_empty()
                {
                    println!("{log}");
                }
            }
            Ok(ok_code(&resp))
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
            Ok(ok_code(&resp))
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
