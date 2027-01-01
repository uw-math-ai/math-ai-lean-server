//! Configuration types, CLI argument definitions (`clap`), and project/toolchain resolution.

use clap::{Args, Parser, Subcommand, ValueEnum};
use lean_kernel::types::{ApiError, LayerName};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// Supported process isolation backends.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum, Serialize, Deserialize, Default)]
#[serde(rename_all = "lowercase")]
pub enum SandboxMode {
    #[default]
    Auto,
    Bwrap,
    Direct,
    Inbox,
}

impl SandboxMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Bwrap => "bwrap",
            Self::Direct => "direct",
            Self::Inbox => "inbox",
        }
    }
}

/// Registered immutable base project or promoted workspace snapshot layer.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProjectSpec {
    pub name: LayerName,
    pub path: PathBuf,
    pub toolchain: String,
    pub toolchain_dir: PathBuf,
    pub promoted: bool,
    pub parent_project: Option<String>,
}

impl ProjectSpec {
    pub fn to_wire_json(&self) -> serde_json::Value {
        serde_json::json!({
            "name": self.name.as_str(),
            "path": self.path.to_string_lossy(),
            "toolchain": self.toolchain,
            "toolchain_dir": self.toolchain_dir.to_string_lossy(),
            "promoted": self.promoted,
            "parent_project": self.parent_project,
        })
    }
}

/// Runtime configuration for `LeanEngine`.
#[derive(Debug, Clone)]
pub struct ServerConfig {
    pub work_root: PathBuf,
    pub projects: Vec<ProjectSpec>,
    pub host: String,
    pub port: u16,
    pub socket_path: Option<PathBuf>,
    pub bearer_token: Option<String>,
    pub sandbox_mode: SandboxMode,
    pub inbox_bin: Option<PathBuf>,
    pub max_lsp_sessions: Option<usize>,
    pub max_concurrent_checks: Option<usize>,
    pub ephemeral_slots_per_layer: Option<usize>,
    pub lsp_threads_per_session: Option<usize>,
    pub lsp_max_memory_mb: Option<u64>,
    pub lsp_max_heartbeats: Option<u64>,
    pub lsp_dependency_build_mode: Option<String>,
    pub max_session_mem_mb: Option<u64>,
    pub build_slots: Option<usize>,
    pub build_memory_headroom_mb: Option<u64>,
    pub memory_soft_limit_pct: u8,
    pub memory_critical_limit_pct: u8,
    pub lsp_idle_ttl_s: f64,
    pub file_idle_ttl_s: f64,
    pub workspace_ttl_s: f64,
    pub max_open_files: usize,
    pub max_pending_checks_per_workspace: usize,
    pub max_promoted_layers: usize,
    pub max_retained_builds: usize,
    pub ephemeral_cache_size: usize,
    pub lsp_init_timeout_s: f64,
    pub default_build_timeout_s: f64,
    pub watchdog_interval_s: f64,
    pub metrics_jsonl: Option<PathBuf>,
    pub lsp_server_argv: Option<Vec<String>>,
    pub extra_ro_binds: Vec<PathBuf>,
    pub cgroup_root: Option<PathBuf>,
    pub effective_cpus_override: Option<usize>,
}

impl ServerConfig {
    pub fn new(work_root: PathBuf, projects: Vec<ProjectSpec>) -> Self {
        Self {
            work_root,
            projects,
            host: "127.0.0.1".to_owned(),
            port: 8765,
            socket_path: None,
            bearer_token: None,
            sandbox_mode: SandboxMode::Auto,
            inbox_bin: None,
            max_lsp_sessions: None,
            max_concurrent_checks: None,
            ephemeral_slots_per_layer: None,
            lsp_threads_per_session: None,
            lsp_max_memory_mb: None,
            lsp_max_heartbeats: Some(400_000),
            lsp_dependency_build_mode: None,
            max_session_mem_mb: None,
            build_slots: None,
            build_memory_headroom_mb: None,
            memory_soft_limit_pct: 88,
            memory_critical_limit_pct: 94,
            lsp_idle_ttl_s: 900.0,
            file_idle_ttl_s: 600.0,
            workspace_ttl_s: 1800.0,
            max_open_files: 12,
            max_pending_checks_per_workspace: 8,
            max_promoted_layers: 8,
            max_retained_builds: 128,
            ephemeral_cache_size: 256,
            lsp_init_timeout_s: 180.0,
            default_build_timeout_s: 600.0,
            watchdog_interval_s: 2.0,
            metrics_jsonl: None,
            lsp_server_argv: None,
            extra_ro_binds: Vec::new(),
            cgroup_root: None,
            effective_cpus_override: None,
        }
    }

    pub fn validate(&self) -> Result<(), ApiError> {
        if let Some(ref mode) = self.lsp_dependency_build_mode
            && !matches!(mode.as_str(), "never" | "once" | "always")
        {
            return Err(ApiError::bad_request(
                "invalid_config",
                format!(
                    "lsp_dependency_build_mode must be one of never, once, always; got {mode:?}"
                ),
            ));
        }
        if !(1 <= self.memory_soft_limit_pct
            && self.memory_soft_limit_pct < self.memory_critical_limit_pct
            && self.memory_critical_limit_pct <= 99)
        {
            return Err(ApiError::bad_request(
                "invalid_config",
                "must satisfy 1 <= memory_soft_limit_pct < memory_critical_limit_pct <= 99",
            ));
        }
        let mut seen = BTreeSet::new();
        let work_canon = normalize_path_for_containment(&self.work_root);
        for p in &self.projects {
            if !seen.insert(p.name.as_str()) {
                return Err(ApiError::bad_request(
                    "duplicate_project",
                    format!("duplicate project name: {:?}", p.name.as_str()),
                ));
            }
            let proj_canon = normalize_path_for_containment(&p.path);
            if work_canon == proj_canon || work_canon.starts_with(&proj_canon) {
                return Err(ApiError::bad_request(
                    "invalid_config",
                    format!(
                        "--work-root ({}) must not be equal to or nested inside registered project {:?} ({})",
                        work_canon.display(),
                        p.name.as_str(),
                        proj_canon.display()
                    ),
                ));
            }
        }
        Ok(())
    }
}

fn normalize_path_for_containment(path: &Path) -> PathBuf {
    if let Ok(canon) = std::fs::canonicalize(path) {
        return canon;
    }
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .unwrap_or_else(|_| PathBuf::from("/"))
            .join(path)
    };
    let mut missing_tail: Vec<std::ffi::OsString> = Vec::new();
    let mut cur = abs.as_path();
    let base = loop {
        if let Ok(canon) = std::fs::canonicalize(cur) {
            break canon;
        }
        if let Some(name) = cur.file_name() {
            missing_tail.push(name.to_os_string());
        }
        match cur.parent() {
            Some(parent) if parent != cur => cur = parent,
            _ => break PathBuf::from("/"),
        }
    };
    let mut out = base;
    for comp in missing_tail.into_iter().rev() {
        if comp == "." {
            continue;
        }
        if comp == ".." {
            out.pop();
        } else {
            out.push(comp);
        }
    }
    out
}

/// Top-level CLI for `lean-server`.
#[derive(Debug, Parser)]
#[command(
    name = "lean-server",
    version,
    about = "Sandboxed Lean 4 compile & incremental LSP server"
)]
pub struct Cli {
    #[command(flatten)]
    pub conn: ConnArgs,
    #[command(subcommand)]
    pub command: Command,
}

/// Client connection options (used by client subcommands; never read by `serve`).
#[derive(Debug, Clone, Default, Args)]
pub struct ConnArgs {
    /// Server base URL (fallback: LEAN_SERVER_URL)
    #[arg(long)]
    pub url: Option<String>,
    /// Server Unix domain socket path (fallback: LEAN_SERVER_SOCKET)
    #[arg(long)]
    pub socket: Option<PathBuf>,
    /// Bearer auth token (fallback: LEAN_SERVER_TOKEN)
    #[arg(long, conflicts_with = "token_file")]
    pub token: Option<String>,
    /// File containing Bearer auth token (fallback: LEAN_SERVER_TOKEN_FILE)
    #[arg(long, conflicts_with = "token")]
    pub token_file: Option<PathBuf>,
}

impl ConnArgs {
    pub fn has_any(&self) -> bool {
        self.url.is_some()
            || self.socket.is_some()
            || self.token.is_some()
            || self.token_file.is_some()
    }

    /// Merge top-level CLI connection flags with subcommand-level flags (subcommand wins).
    pub fn merged_with(&self, sub: &Self) -> Result<Self, ApiError> {
        let token = sub.token.clone().or_else(|| self.token.clone());
        let token_file = sub.token_file.clone().or_else(|| self.token_file.clone());
        if token.is_some() && token_file.is_some() {
            return Err(ApiError::bad_request(
                "invalid_args",
                "cannot specify both --token and --token-file",
            ));
        }
        Ok(Self {
            url: sub.url.clone().or_else(|| self.url.clone()),
            socket: sub.socket.clone().or_else(|| self.socket.clone()),
            token,
            token_file,
        })
    }
}

/// Client connection options scoped to `work` and its nested subcommands.
#[derive(Debug, Clone, Default, Args)]
pub struct WorkConnArgs {
    /// Server base URL (fallback: LEAN_SERVER_URL)
    #[arg(long, global = true)]
    pub url: Option<String>,
    /// Server Unix domain socket path (fallback: LEAN_SERVER_SOCKET)
    #[arg(long, global = true)]
    pub socket: Option<PathBuf>,
    /// Bearer auth token (fallback: LEAN_SERVER_TOKEN)
    #[arg(long, global = true, conflicts_with = "token_file")]
    pub token: Option<String>,
    /// File containing Bearer auth token (fallback: LEAN_SERVER_TOKEN_FILE)
    #[arg(long, global = true, conflicts_with = "token")]
    pub token_file: Option<PathBuf>,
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
pub enum Command {
    /// Start the Lean HTTP/Unix server.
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
    Goal(PosQueryArgs),
    /// Inspect hover info at LINE:COL.
    Hover(PosQueryArgs),
    /// Inspect go-to-definition at LINE:COL.
    Definition(DefinitionArgs),
    /// Check multiple Lean files or JSONL stdin items.
    BatchCheck(BatchCheckArgs),
    /// Pre-warm ephemeral LSP slots for a project/layer.
    Warm(WarmArgs),
    /// Run latency and concurrency benchmark against a server.
    Bench(BenchArgs),
    /// Manage local Lean project directories.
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
    /// Run a native stdio JSON-RPC 2.0 MCP server backed by a lean-server daemon.
    Mcp(McpArgs),
}

#[derive(Debug, Args)]
pub struct McpArgs {
    #[command(flatten)]
    pub conn: ConnArgs,
    /// Project or promoted layer name on the daemon.
    #[arg(long)]
    pub project: String,
    /// Persistent workspace ID on the daemon.
    #[arg(long)]
    pub workspace: String,
    /// Local repository directory synced into the workspace.
    #[arg(long)]
    pub dir: PathBuf,
}

#[derive(Debug, Args)]
pub struct ServeArgs {
    #[arg(long, default_value = ".lean-server-work")]
    pub work_root: PathBuf,
    #[arg(long, default_value = "127.0.0.1")]
    pub host: String,
    #[arg(long, default_value_t = 8765)]
    pub port: u16,
    /// Optional Unix domain socket path to listen on (explicit CLI flag only; ignores LEAN_SERVER_SOCKET).
    #[arg(long)]
    pub socket: Option<PathBuf>,
    /// Optional Bearer auth token (explicit CLI flag only; ignores LEAN_SERVER_TOKEN).
    #[arg(long, conflicts_with = "token_file")]
    pub token: Option<String>,
    /// Optional file containing Bearer auth token (explicit CLI flag only; ignores LEAN_SERVER_TOKEN_FILE).
    #[arg(long, conflicts_with = "token")]
    pub token_file: Option<PathBuf>,
    #[arg(long, value_enum, default_value_t = SandboxMode::Auto)]
    pub sandbox: SandboxMode,
    #[arg(long, value_name = "PATH")]
    pub inbox: Option<PathBuf>,
    #[arg(long = "project", value_name = "NAME=PATH")]
    pub projects: Vec<String>,
    #[arg(long = "toolchain", value_name = "TAG=PATH")]
    pub toolchains: Vec<String>,
    #[arg(long)]
    pub max_lsp_sessions: Option<usize>,
    #[arg(long)]
    pub max_concurrent_checks: Option<usize>,
    #[arg(long)]
    pub ephemeral_slots: Option<usize>,
    #[arg(long)]
    pub lsp_threads: Option<usize>,
    #[arg(long)]
    pub lsp_max_memory_mb: Option<u64>,
    #[arg(long, default_value_t = 400_000)]
    pub lsp_max_heartbeats: u64,
    /// Lean LSP dependencyBuildMode for writable workspaces (`never`, `once`, or `always`).
    /// Defaults to `never` under isolated sandboxes (where `.lake/packages` is read-only) and `once` in direct mode.
    #[arg(long, value_parser = ["never", "once", "always"])]
    pub lsp_dependency_build_mode: Option<String>,
    #[arg(long)]
    pub max_session_mem_mb: Option<u64>,
    #[arg(long)]
    pub build_slots: Option<usize>,
    #[arg(long)]
    pub build_memory_headroom_mb: Option<u64>,
    #[arg(long, default_value_t = 900.0)]
    pub lsp_idle_ttl: f64,
    #[arg(long, default_value_t = 600.0)]
    pub file_idle_ttl: f64,
    #[arg(long, default_value_t = 1800.0)]
    pub workspace_ttl: f64,
    #[arg(long, default_value_t = 256)]
    pub ephemeral_cache_size: usize,
    #[arg(long)]
    pub metrics_jsonl: Option<PathBuf>,
    #[arg(long = "extra-ro-bind")]
    pub extra_ro_binds: Vec<PathBuf>,
}

#[derive(Debug, Args)]
pub struct CheckArgs {
    #[command(flatten)]
    pub conn: ConnArgs,
    #[arg(long)]
    pub project: String,
    #[arg(long)]
    pub stdin: bool,
    #[arg(long)]
    pub file_name: Option<String>,
    #[arg(long, default_value_t = 120.0)]
    pub timeout: f64,
    #[arg(long)]
    pub include_error_goals: bool,
    #[arg(long, default_value_t = 3)]
    pub max_error_goals: usize,
    #[arg(long)]
    pub json: bool,
    pub file: Option<String>,
}

#[derive(Debug, Args)]
pub struct PosQueryArgs {
    #[command(flatten)]
    pub conn: ConnArgs,
    #[arg(long)]
    pub project: String,
    #[arg(long)]
    pub stdin: bool,
    #[arg(long)]
    pub file_name: Option<String>,
    #[arg(long, default_value_t = 30.0)]
    pub timeout: f64,
    #[arg(long)]
    pub json: bool,
    #[arg(required = true)]
    pub position: Vec<String>,
}

#[derive(Debug, Args)]
pub struct DefinitionArgs {
    #[command(flatten)]
    pub query: PosQueryArgs,
    #[arg(long, default_value_t = 15)]
    pub preview_lines: usize,
}

#[derive(Debug, Args)]
pub struct BatchCheckArgs {
    #[command(flatten)]
    pub conn: ConnArgs,
    #[arg(long)]
    pub project: String,
    #[arg(long)]
    pub max_workers: Option<usize>,
    #[arg(long, default_value_t = 120.0)]
    pub timeout: f64,
    #[arg(long)]
    pub json: bool,
    pub files: Vec<PathBuf>,
}

#[derive(Debug, Args)]
pub struct WarmArgs {
    #[command(flatten)]
    pub conn: ConnArgs,
    #[arg(long)]
    pub project: String,
    #[arg(long = "import", visible_alias = "imports")]
    pub imports: Vec<String>,
    #[arg(long, default_value_t = 1)]
    pub count: usize,
    #[arg(long)]
    pub wait: bool,
    #[arg(long, default_value_t = 120.0)]
    pub timeout: f64,
    #[arg(long)]
    pub json: bool,
}

#[derive(Debug, Args)]
pub struct BenchArgs {
    #[command(flatten)]
    pub conn: ConnArgs,
    #[arg(long)]
    pub project: String,
    #[arg(long = "import", default_value = "")]
    pub import_header: String,
    #[arg(long, default_value = "1,2,4,8")]
    pub concurrency: String,
    #[arg(long, default_value_t = 8)]
    pub checks_per_level: usize,
    #[arg(long, default_value_t = 120.0)]
    pub timeout: f64,
    #[arg(long)]
    pub json: bool,
}

#[derive(Debug, Subcommand)]
pub enum ProjectSubcommand {
    /// Bootstrap a local Lean project directory.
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
pub enum WorkSubcommand {
    /// Sync local files or a directory into a persistent workspace.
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
    /// Rebase a workspace onto a new base or promoted layer.
    Rebase {
        workspace_id: String,
        #[arg(long = "layer", alias = "project")]
        layer: String,
        #[arg(long)]
        json: bool,
    },
    /// Check files in a persistent workspace.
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
        /// Auto-sync local file(s) from disk before checking (also enabled via LEAN_SERVER_AUTO_SYNC=1).
        #[arg(long)]
        sync_local: bool,
        /// Optional project/layer name used when auto-syncing into a new workspace.
        #[arg(long)]
        project: Option<String>,
        #[arg(long)]
        json: bool,
    },
    /// Query tactic goal in a workspace file.
    Goal {
        workspace_id: String,
        file: String,
        position: String,
        #[arg(long, default_value_t = 30.0)]
        timeout: f64,
        /// Auto-sync local file from disk before querying (also enabled via LEAN_SERVER_AUTO_SYNC=1).
        #[arg(long)]
        sync_local: bool,
        /// Optional project/layer name used when auto-syncing into a new workspace.
        #[arg(long)]
        project: Option<String>,
        #[arg(long)]
        json: bool,
    },
    /// Query hover in a workspace file.
    Hover {
        workspace_id: String,
        file: String,
        position: String,
        #[arg(long, default_value_t = 30.0)]
        timeout: f64,
        /// Auto-sync local file from disk before querying (also enabled via LEAN_SERVER_AUTO_SYNC=1).
        #[arg(long)]
        sync_local: bool,
        /// Optional project/layer name used when auto-syncing into a new workspace.
        #[arg(long)]
        project: Option<String>,
        #[arg(long)]
        json: bool,
    },
    /// Query definition in a workspace file.
    Definition {
        workspace_id: String,
        file: String,
        position: String,
        #[arg(long, default_value_t = 15)]
        preview_lines: usize,
        #[arg(long, default_value_t = 30.0)]
        timeout: f64,
        /// Auto-sync local file from disk before querying (also enabled via LEAN_SERVER_AUTO_SYNC=1).
        #[arg(long)]
        sync_local: bool,
        /// Optional project/layer name used when auto-syncing into a new workspace.
        #[arg(long)]
        project: Option<String>,
        #[arg(long)]
        json: bool,
    },
    /// Run a blocking build in a workspace.
    Build {
        workspace_id: String,
        #[arg(long = "target")]
        targets: Vec<String>,
        #[arg(long = "invalidate")]
        invalidate: Vec<String>,
        #[arg(long)]
        no_old: bool,
        #[arg(long)]
        timeout: Option<f64>,
        #[arg(long)]
        json: bool,
    },
    /// Submit or inspect async builds in a workspace.
    Builds {
        workspace_id: Option<String>,
        #[arg(long)]
        build_id: Option<String>,
        #[arg(long)]
        cancel: bool,
        #[arg(long)]
        wait: bool,
        #[arg(long = "target")]
        targets: Vec<String>,
        /// Build all default Lake targets when no `--target` is passed.
        #[arg(long)]
        all: bool,
        #[arg(long)]
        timeout: Option<f64>,
        #[arg(long)]
        json: bool,
    },
    /// Inspect kernel axioms for declarations in a compiled workspace module.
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
    /// Analyze reverse-import closure and olean readiness.
    Analyze {
        workspace_id: String,
        files: Vec<String>,
        #[arg(long)]
        json: bool,
    },
    /// Promote a workspace into a reusable immutable layer.
    Promote {
        workspace_id: String,
        #[arg(long)]
        name: Option<String>,
        #[arg(long)]
        json: bool,
    },
    /// Delete a persistent workspace.
    Delete {
        workspace_id: String,
        #[arg(long)]
        json: bool,
    },
}

pub fn parse_kv(spec: &str, flag: &str) -> Result<(String, String), ApiError> {
    let Some((k, v)) = spec.split_once('=') else {
        return Err(ApiError::bad_request(
            "invalid_argument",
            format!("{flag} expects NAME=PATH, got {spec:?}"),
        ));
    };
    let (k, v) = (k.trim(), v.trim());
    if k.is_empty() || v.is_empty() {
        return Err(ApiError::bad_request(
            "invalid_argument",
            format!("{flag} expects non-empty NAME=PATH, got {spec:?}"),
        ));
    }
    Ok((k.to_owned(), v.to_owned()))
}

pub fn read_token_file(path: &Path) -> Result<String, ApiError> {
    let raw = std::fs::read_to_string(path).map_err(|e| {
        ApiError::bad_request(
            "invalid_token_file",
            format!("failed to read token file {}: {e}", path.display()),
        )
    })?;
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(ApiError::bad_request(
            "invalid_token_file",
            format!("token file is empty: {}", path.display()),
        ));
    }
    Ok(trimmed.to_owned())
}

pub fn read_toolchain_tag(project_dir: &Path) -> Result<String, ApiError> {
    let tc_file = project_dir.join("lean-toolchain");
    let raw = std::fs::read_to_string(&tc_file).map_err(|_| {
        ApiError::bad_request(
            "missing_toolchain",
            format!("missing lean-toolchain in {}", project_dir.display()),
        )
    })?;
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(ApiError::bad_request(
            "empty_toolchain",
            format!("empty lean-toolchain in {}", project_dir.display()),
        ));
    }
    Ok(trimmed
        .split_once(':')
        .map_or(trimmed, |(_, tag)| tag.trim())
        .to_owned())
}

pub fn resolve_toolchain_dir(
    project_dir: &Path,
    overrides: &BTreeMap<String, PathBuf>,
) -> Result<(String, PathBuf), ApiError> {
    let raw_tc = std::fs::read_to_string(project_dir.join("lean-toolchain"))
        .unwrap_or_default()
        .trim()
        .to_owned();
    let tag = read_toolchain_tag(project_dir)?;
    if let Some(p) = overrides.get(&tag).or_else(|| overrides.get(&raw_tc)) {
        return Ok((tag, p.clone()));
    }

    let elan_home = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            std::env::var_os("HOME")
                .map(PathBuf::from)
                .unwrap_or_else(|| PathBuf::from("/root"))
                .join(".elan")
        });
    let tc_root = elan_home.join("toolchains");

    let mut candidates = Vec::new();
    if !raw_tc.is_empty() {
        candidates.push(tc_root.join(raw_tc.replace('/', "--").replace(':', "---")));
    }
    candidates.push(tc_root.join(format!("leanprover--lean4---{tag}")));
    candidates.push(tc_root.join(&tag));

    for cand in candidates {
        if cand.is_dir() {
            let resolved = std::fs::canonicalize(&cand).unwrap_or(cand);
            return Ok((tag, resolved));
        }
    }
    if let Ok(entries) = std::fs::read_dir(&tc_root) {
        let mut names: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
        names.sort();
        for entry in names {
            if entry.is_dir()
                && let Some(name) = entry.file_name().and_then(|s| s.to_str())
                && (name == tag || name.ends_with(&format!("---{tag}")))
            {
                let resolved = std::fs::canonicalize(&entry).unwrap_or(entry);
                return Ok((tag, resolved));
            }
        }
    }
    Err(ApiError::bad_request(
        "toolchain_not_found",
        format!(
            "cannot locate Lean toolchain {tag:?} for {}; pass --toolchain {tag}=/path/to/toolchain",
            project_dir.display()
        ),
    ))
}

fn canonicalize_dir(path_str: &str, code: &'static str, label: &str) -> Result<PathBuf, ApiError> {
    let p = std::fs::canonicalize(path_str).map_err(|_| {
        ApiError::bad_request(
            code,
            format!("{label} directory does not exist: {path_str}"),
        )
    })?;
    if !p.is_dir() {
        return Err(ApiError::bad_request(
            code,
            format!("{label} path is not a directory: {}", p.display()),
        ));
    }
    Ok(p)
}

pub fn resolve_token_opt(
    token: Option<&str>,
    token_file: Option<&Path>,
) -> Result<Option<String>, ApiError> {
    match (token, token_file) {
        (Some(_), Some(_)) => Err(ApiError::bad_request(
            "invalid_args",
            "cannot specify both --token and --token-file",
        )),
        (Some(t), None) => Ok(Some(t.to_owned())),
        (None, Some(path)) => Ok(Some(read_token_file(path)?)),
        (None, None) => Ok(None),
    }
}

pub fn resolve_projects_from_cli(
    raw_projects: &[String],
    raw_toolchains: &[String],
) -> Result<Vec<ProjectSpec>, ApiError> {
    let mut tc_map = BTreeMap::new();
    for item in raw_toolchains {
        let (tag, path_str) = parse_kv(item, "--toolchain")?;
        let tc_path = canonicalize_dir(&path_str, "toolchain_not_found", "toolchain")?;
        if let Some((_, short)) = tag.split_once(':') {
            tc_map.insert(short.trim().to_owned(), tc_path.clone());
        }
        tc_map.insert(tag, tc_path);
    }

    let mut specs = Vec::with_capacity(raw_projects.len());
    for item in raw_projects {
        let (name_raw, path_str) = parse_kv(item, "--project")?;
        let name = LayerName::parse(&name_raw)?;
        let proj_path = canonicalize_dir(&path_str, "project_not_found", "project")?;
        let (toolchain, toolchain_dir) = resolve_toolchain_dir(&proj_path, &tc_map)?;
        specs.push(ProjectSpec {
            name,
            path: proj_path,
            toolchain,
            toolchain_dir,
            promoted: false,
            parent_project: None,
        });
    }
    Ok(specs)
}

pub fn parse_line_col(spec: &str) -> Result<(u32, Option<u32>), ApiError> {
    if let Some((l, c)) = spec.split_once(':') {
        let line = l.parse::<u32>().map_err(|_| {
            ApiError::bad_request("invalid_line", format!("invalid line number: {l:?}"))
        })?;
        let col = c.parse::<u32>().map_err(|_| {
            ApiError::bad_request("invalid_col", format!("invalid column number: {c:?}"))
        })?;
        Ok((line, Some(col)))
    } else {
        let line = spec.parse::<u32>().map_err(|_| {
            ApiError::bad_request("invalid_line", format!("invalid line number: {spec:?}"))
        })?;
        Ok((line, None))
    }
}
