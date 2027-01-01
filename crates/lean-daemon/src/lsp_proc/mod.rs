//! Async Lean 4 LSP session (`lake --old serve`) with strict `Content-Length` framing,
//! UTF-16 incremental `didChange`, `$/lean/plainGoal`, `hover`, `definition` (with canonical
//! `allowed_roots` containment and bounded previews), error-goal enrichment, and `SessionGen`-tagged
//! `on_close` callbacks.

mod preview;
mod protocol;
mod requests;
mod session;
mod types;

pub use preview::read_bounded_preview;
pub use protocol::{MAX_LSP_CONTENT_LENGTH, file_uri_to_path, path_to_file_uri};
pub use session::LeanLspSession;
pub use types::{
    DefinitionLocation, DefinitionResult, ErrorGoalEntry, HoverResult, LspCheckResult,
    LspSessionConfig, OnCloseCallback, WATCHED_FILE_CHANGED, WATCHED_FILE_CREATED,
    WATCHED_FILE_DELETED, WireRange, summarize_check_results,
};
