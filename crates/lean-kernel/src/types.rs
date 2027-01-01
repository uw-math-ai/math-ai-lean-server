//! Strongly-typed domain newtypes, 1-based LSP coordinates, diagnostics, and API error envelope.

use serde::ser::SerializeStruct;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::{Map, Value};
use sha2::{Digest, Sha256};
use std::fmt;

/// Attribution of an error for routing, alerting, and retry policy.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Blame {
    Client,
    Server,
    Upstream,
    Lean,
    Timeout,
    HostFault,
}

/// Structured API and kernel error serializing to the canonical wire envelope:
/// `{"ok": false, "error": {"code": ..., "blame": ..., "retryable": ..., "message": ..., "details": ...}}`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ApiError {
    pub status: u16,
    pub code: String,
    pub blame: Blame,
    pub retryable: bool,
    pub message: String,
    pub details: Value,
}

/// Alias used by pure kernel logic.
pub type KernelError = ApiError;

#[derive(Serialize)]
struct WireErrorBody<'a> {
    code: &'a str,
    blame: Blame,
    retryable: bool,
    message: &'a str,
    details: &'a Value,
}

impl ApiError {
    pub fn new(
        status: u16,
        code: impl Into<String>,
        blame: Blame,
        retryable: bool,
        message: impl Into<String>,
    ) -> Self {
        Self {
            status,
            code: code.into(),
            blame,
            retryable,
            message: message.into(),
            details: Value::Object(Map::new()),
        }
    }

    pub fn with_details(mut self, details: Value) -> Self {
        self.details = details;
        self
    }

    pub fn bad_request(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::new(400, code, Blame::Client, false, message)
    }

    pub fn not_found(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::new(404, code, Blame::Client, false, message)
    }

    pub fn conflict(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::new(409, code, Blame::Client, false, message)
    }

    pub fn timeout(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::new(504, code, Blame::Timeout, true, message)
    }

    pub fn lean_error(status: u16, code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::new(status, code, Blame::Lean, false, message)
    }

    pub fn server_error(
        status: u16,
        code: impl Into<String>,
        retryable: bool,
        message: impl Into<String>,
    ) -> Self {
        Self::new(status, code, Blame::Server, retryable, message)
    }

    pub fn to_wire_json(&self) -> Value {
        serde_json::to_value(self).expect("ApiError serialization cannot fail")
    }
}

impl fmt::Display for ApiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{} {}] {}", self.status, self.code, self.message)
    }
}

impl std::error::Error for ApiError {}

impl Serialize for ApiError {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut s = serializer.serialize_struct("ApiErrorEnvelope", 2)?;
        s.serialize_field("ok", &false)?;
        s.serialize_field(
            "error",
            &WireErrorBody {
                code: &self.code,
                blame: self.blame,
                retryable: self.retryable,
                message: &self.message,
                details: &self.details,
            },
        )?;
        s.end()
    }
}

macro_rules! impl_string_newtype_traits {
    ($ty:ty) => {
        impl $ty {
            pub fn as_str(&self) -> &str {
                self.0.as_ref()
            }

            pub fn into_inner(self) -> String {
                self.0.into()
            }
        }

        impl fmt::Display for $ty {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(self.as_str())
            }
        }

        impl AsRef<str> for $ty {
            fn as_ref(&self) -> &str {
                self.as_str()
            }
        }

        impl<'de> Deserialize<'de> for $ty {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                let raw = String::deserialize(deserializer)?;
                Self::parse(&raw).map_err(serde::de::Error::custom)
            }
        }
    };
}

/// Safe identifier matching `^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$` and rejecting `..`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct Identifier(String);

impl Identifier {
    pub fn parse(raw: &str) -> Result<Self, ApiError> {
        Self::parse_labeled(raw, "identifier")
    }

    pub fn parse_labeled(raw: &str, label: &str) -> Result<Self, ApiError> {
        let bytes = raw.as_bytes();
        let valid = !bytes.is_empty()
            && bytes.len() <= 128
            && bytes[0].is_ascii_alphanumeric()
            && bytes
                .iter()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
            && !raw.contains("..");
        if !valid {
            return Err(ApiError::bad_request(
                "invalid_identifier",
                format!("invalid {label}: {raw:?}"),
            ));
        }
        Ok(Self(raw.to_owned()))
    }
}

impl From<Identifier> for String {
    fn from(id: Identifier) -> Self {
        id.0
    }
}

impl_string_newtype_traits!(Identifier);

macro_rules! define_id_wrapper {
    ($name:ident, $label:literal) => {
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
        #[serde(transparent)]
        pub struct $name(Identifier);

        impl $name {
            pub fn parse(raw: &str) -> Result<Self, ApiError> {
                Identifier::parse_labeled(raw, $label).map(Self)
            }
        }

        impl From<Identifier> for $name {
            fn from(id: Identifier) -> Self {
                Self(id)
            }
        }

        impl_string_newtype_traits!($name);
    };
}

define_id_wrapper!(LayerName, "layer name");
define_id_wrapper!(WorkspaceId, "workspace_id");
define_id_wrapper!(BuildId, "build_id");

/// Normalized POSIX relative path rejecting absolute paths, `.`, `..`, backslashes, and control chars.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct RelPath(String);

impl RelPath {
    /// Parse and normalize a POSIX relative path. For workspace writes, check
    /// [`Self::is_forbidden_workspace_path`] or call [`Self::parse_writable`].
    pub fn parse(raw: &str) -> Result<Self, ApiError> {
        if raw.is_empty() || raw.starts_with('/') || raw.contains('\\') {
            return Err(ApiError::bad_request(
                "invalid_relpath",
                format!("invalid relative path: {raw:?}"),
            ));
        }
        if raw.chars().any(char::is_control) {
            return Err(ApiError::bad_request(
                "invalid_relpath",
                "control characters are not allowed in relative path",
            ));
        }

        let mut parts = Vec::new();
        for seg in raw.split('/') {
            if seg.is_empty() {
                continue;
            }
            if seg == "." || seg == ".." {
                return Err(ApiError::bad_request(
                    "invalid_relpath",
                    format!("path traversal segment {seg:?} is not allowed: {raw:?}"),
                ));
            }
            parts.push(seg);
        }
        if parts.is_empty() {
            return Err(ApiError::bad_request(
                "invalid_relpath",
                format!("relative path has no segments: {raw:?}"),
            ));
        }
        Ok(Self(parts.join("/")))
    }

    /// Parse a relative path safe for workspace writes (rejects `.git`/`.lake` top-level writes).
    pub fn parse_writable(raw: &str) -> Result<Self, ApiError> {
        let parsed = Self::parse(raw)?;
        if parsed.is_forbidden_workspace_path() {
            return Err(ApiError::bad_request(
                "forbidden_workspace_path",
                format!("cannot write inside {}", parsed.first_component()),
            ));
        }
        Ok(parsed)
    }

    pub fn first_component(&self) -> &str {
        self.0.split('/').next().unwrap_or("")
    }

    /// Returns `true` if this path targets reserved top-level `.git` or `.lake` directories.
    pub fn is_forbidden_workspace_path(&self) -> bool {
        matches!(self.first_component(), ".git" | ".lake")
    }
}

impl_string_newtype_traits!(RelPath);

/// Validated 64-character lowercase hexadecimal SHA-256 digest.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct Sha256Hex(String);

impl Sha256Hex {
    pub fn parse(raw: &str) -> Result<Self, ApiError> {
        let b = raw.as_bytes();
        if b.len() != 64 || !b.iter().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f')) {
            return Err(ApiError::bad_request(
                "invalid_sha256",
                "expected 64 lowercase hexadecimal characters",
            ));
        }
        Ok(Self(raw.to_owned()))
    }
}

impl_string_newtype_traits!(Sha256Hex);

/// Compute lowercase hex SHA-256 of `bytes`.
pub fn sha256_hex(bytes: &[u8]) -> Sha256Hex {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    Sha256Hex(hex::encode(hasher.finalize()))
}

macro_rules! define_one_based_coord {
    ($name:ident, $code:literal, $label:literal) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
        #[serde(transparent)]
        pub struct $name(u32);

        impl $name {
            pub fn new(value: u32) -> Result<Self, ApiError> {
                if value == 0 {
                    return Err(ApiError::bad_request(
                        $code,
                        concat!($label, " must be >= 1"),
                    ));
                }
                Ok(Self(value))
            }

            pub const fn get(self) -> u32 {
                self.0
            }

            pub const fn to_zero_based(self) -> u32 {
                self.0 - 1
            }

            pub const fn from_zero_based(value: u32) -> Self {
                Self(value.saturating_add(1))
            }
        }

        impl<'de> Deserialize<'de> for $name {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                let n = u32::deserialize(deserializer)?;
                Self::new(n).map_err(serde::de::Error::custom)
            }
        }
    };
}

define_one_based_coord!(OneBasedLine, "invalid_line", "line number");
define_one_based_coord!(OneBasedCol, "invalid_col", "column number");

impl OneBasedLine {
    pub const fn to_lsp_zero_based(self, col: OneBasedCol) -> (u32, u32) {
        (self.to_zero_based(), col.to_zero_based())
    }

    pub const fn from_lsp_zero_based(line: u32, col: u32) -> (Self, OneBasedCol) {
        (
            Self::from_zero_based(line),
            OneBasedCol::from_zero_based(col),
        )
    }
}

/// 1-based `(line, col)` position with exact conversion to/from 0-based LSP coordinates.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct OneBasedPos {
    pub line: OneBasedLine,
    pub col: OneBasedCol,
}

impl OneBasedPos {
    pub const fn to_lsp_zero_based(self) -> (u32, u32) {
        self.line.to_lsp_zero_based(self.col)
    }

    pub const fn from_lsp_zero_based(line: u32, col: u32) -> Self {
        let (line, col) = OneBasedLine::from_lsp_zero_based(line, col);
        Self { line, col }
    }
}

/// Monotonic generation token fencing stale asynchronous callbacks across LSP restarts.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Serialize, Deserialize,
)]
#[serde(transparent)]
pub struct SessionGen(u64);

impl SessionGen {
    pub const fn new(value: u64) -> Self {
        Self(value)
    }

    pub const fn get(self) -> u64 {
        self.0
    }

    pub const fn next(self) -> Self {
        Self(self.0.saturating_add(1))
    }
}

/// Diagnostic severity normalized to `"error" | "warning" | "info" | "hint"` (never `"information"`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum DiagnosticSeverity {
    Error,
    Warning,
    Info,
    Hint,
}

impl DiagnosticSeverity {
    pub const fn from_lsp_code(code: i64) -> Self {
        match code {
            1 => Self::Error,
            2 => Self::Warning,
            3 => Self::Info,
            4 => Self::Hint,
            _ => Self::Info,
        }
    }
}

/// Normalized LSP diagnostic with strictly 1-based line and UTF-16 column positions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LspDiagnostic {
    pub file: String,
    pub line: OneBasedLine,
    pub col: OneBasedCol,
    pub end_line: OneBasedLine,
    pub end_col: OneBasedCol,
    pub severity: DiagnosticSeverity,
    pub message: String,
}
