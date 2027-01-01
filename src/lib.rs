//! Shared Lean 4 server with dynamic warm worker pooling and copy-on-write layers.

pub mod builds;
pub mod engine;
pub mod http;
pub mod imports;
pub mod lean;
pub mod lsp;
pub mod mcp;
pub mod overlay;
pub mod pool;
pub mod projects;
pub mod sandbox;
pub mod slots;
pub mod workspace;

use crate::lean::{ApiError, LayerName};
use clap::ValueEnum;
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
}

impl SandboxMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Bwrap => "bwrap",
            Self::Direct => "direct",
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

/// Runtime configuration for [`engine::LeanEngine`].
#[derive(Debug, Clone)]
pub struct ServerConfig {
    pub work_root: PathBuf,
    pub projects: Vec<ProjectSpec>,
    pub host: String,
    pub port: u16,
    pub socket_path: Option<PathBuf>,
    pub bearer_token: Option<String>,
    pub sandbox_mode: SandboxMode,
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
    pub ephemeral_cache_size: usize,
    pub lsp_init_timeout_s: f64,
    pub default_build_timeout_s: f64,
    pub watchdog_interval_s: f64,
    pub lsp_server_argv: Option<Vec<String>>,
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
            ephemeral_cache_size: 256,
            lsp_init_timeout_s: 180.0,
            default_build_timeout_s: 600.0,
            watchdog_interval_s: 2.0,
            lsp_server_argv: None,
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
    let mut tail = Vec::new();
    let mut cur = abs.as_path();
    let mut out = loop {
        if let Ok(canon) = std::fs::canonicalize(cur) {
            break canon;
        }
        if let Some(name) = cur.file_name() {
            tail.push(name.to_os_string());
        }
        match cur.parent() {
            Some(parent) if parent != cur => cur = parent,
            _ => break PathBuf::from("/"),
        }
    };
    for comp in tail.into_iter().rev() {
        if comp == ".." {
            out.pop();
        } else if comp != "." {
            out.push(comp);
        }
    }
    out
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

pub fn read_toolchain_tag(project_dir: &Path) -> Result<String, ApiError> {
    let raw = std::fs::read_to_string(project_dir.join("lean-toolchain")).map_err(|_| {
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
            return Ok((tag, std::fs::canonicalize(&cand).unwrap_or(cand)));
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
                return Ok((tag, std::fs::canonicalize(&entry).unwrap_or(entry)));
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
