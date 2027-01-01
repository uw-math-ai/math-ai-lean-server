#![forbid(unsafe_code)]

//! Pure, deterministic, zero-I/O functional core for `lean-server` and `lean-klone`.
//!
//! Every module in this crate is free of async runtimes, filesystem I/O,
//! subprocess spawning, networking, and wall-clock/monotonic clock calls so
//! all state transitions and invariants can be exhaustively property-tested
//! and verified.

pub mod axioms;
pub mod imports;
pub mod lsp_diff;
pub mod mount;
pub mod overlay_trie;
pub mod pool_state;
pub mod routing;
pub mod scheduler;
pub mod sizing;
pub mod types;
pub mod validation;
