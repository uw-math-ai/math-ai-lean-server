//! Single-binary async Lean 4 multi-agent server and CLI backed by `lean-kernel`.

pub mod blobs;
pub mod builds;
pub mod cli_client;
pub mod config;
pub mod engine;
pub mod ephemeral;
pub mod host;
pub mod http_api;
pub mod lsp_proc;
pub mod mcp_stdio;
pub mod pool;
pub mod projects;
pub mod sandbox;
pub mod workspaces;
