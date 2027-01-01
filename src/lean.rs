//! Domain types, API error envelope, 1-based LSP coordinates, Lean name validation,
//! and policy-free `Lean.collectAxioms` driver rendering/parsing.

use serde::ser::SerializeStruct;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fmt;

/// Attribution of an error for routing and retry policy.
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

/// Structured API error serializing to:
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

macro_rules! impl_string_newtype {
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
        let b = raw.as_bytes();
        let valid = !b.is_empty()
            && b.len() <= 128
            && b[0].is_ascii_alphanumeric()
            && b.iter()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'.' | b'_' | b'-'))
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

impl_string_newtype!(Identifier);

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

        impl_string_newtype!($name);
    };
}

define_id_wrapper!(LayerName, "layer name");
define_id_wrapper!(WorkspaceId, "workspace_id");

/// Normalized POSIX relative path rejecting absolute paths, `.`, `..`, backslashes, and control chars.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct RelPath(String);

impl RelPath {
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

    pub fn is_forbidden_workspace_path(&self) -> bool {
        matches!(self.first_component(), ".git" | ".lake")
    }
}

impl_string_newtype!(RelPath);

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

impl_string_newtype!(Sha256Hex);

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
                Self::new(u32::deserialize(deserializer)?).map_err(serde::de::Error::custom)
            }
        }
    };
}

define_one_based_coord!(OneBasedLine, "invalid_line", "line number");
define_one_based_coord!(OneBasedCol, "invalid_col", "column number");

/// 1-based `(line, col)` position with exact conversion to/from 0-based LSP coordinates.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct OneBasedPos {
    pub line: OneBasedLine,
    pub col: OneBasedCol,
}

impl OneBasedPos {
    pub const fn to_lsp_zero_based(self) -> (u32, u32) {
        (self.line.to_zero_based(), self.col.to_zero_based())
    }

    pub const fn from_lsp_zero_based(line: u32, col: u32) -> Self {
        Self {
            line: OneBasedLine::from_zero_based(line),
            col: OneBasedCol::from_zero_based(col),
        }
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

/// Diagnostic severity normalized to `"error" | "warning" | "info" | "hint"`.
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

const MAX_LEAN_NAME_BYTES: usize = 2048;

pub fn is_lean_id_first(c: char) -> bool {
    if c.is_ascii_alphabetic() || c == '_' {
        return true;
    }
    if c.is_ascii()
        || c.is_control()
        || c.is_whitespace()
        || matches!(c, '«' | '»')
        || c.is_numeric()
        || is_lean_subscript_or_prime(c)
    {
        return false;
    }
    c.is_alphabetic()
        || matches!(
            c as u32,
            0x2100..=0x214F | 0x1D400..=0x1D7FF
        )
}

pub fn is_lean_id_rest(c: char) -> bool {
    is_lean_id_first(c)
        || c.is_ascii_digit()
        || matches!(c, '\'' | '!' | '?')
        || is_lean_subscript_or_prime(c)
}

fn is_lean_subscript_or_prime(c: char) -> bool {
    matches!(
        c as u32,
        0x00B2
            | 0x00B3
            | 0x00B9
            | 0x1D62..=0x1D6A
            | 0x2032..=0x2034
            | 0x2057
            | 0x2070..=0x209F
            | 0x2C7C
    )
}

fn parse_lean_name_segments(
    raw: &str,
    label: &str,
    forbid_path_chars_in_guillemets: bool,
) -> Result<Vec<String>, ApiError> {
    if raw.is_empty() || raw.len() > MAX_LEAN_NAME_BYTES || raw.chars().any(char::is_control) {
        return Err(ApiError::bad_request(
            "invalid_lean_name",
            format!("invalid {label}: {raw:?}"),
        ));
    }
    let mut segments = Vec::new();
    let mut chars = raw.chars().peekable();
    loop {
        let Some(&first) = chars.peek() else {
            return Err(ApiError::bad_request(
                "invalid_lean_name",
                format!("{label} has empty trailing segment: {raw:?}"),
            ));
        };
        if first == '«' {
            chars.next();
            let (mut seg, mut closed) = (String::new(), false);
            for ch in chars.by_ref() {
                if ch == '«' {
                    return Err(ApiError::bad_request(
                        "invalid_lean_name",
                        format!("{label} contains nested guillemet: {raw:?}"),
                    ));
                }
                if ch == '»' {
                    closed = true;
                    break;
                }
                if forbid_path_chars_in_guillemets && matches!(ch, '/' | '\\' | '.') {
                    return Err(ApiError::bad_request(
                        "invalid_lean_module",
                        format!("{label} guillemet segment must not contain path chars: {raw:?}"),
                    ));
                }
                seg.push(ch);
            }
            if !closed || seg.is_empty() {
                return Err(ApiError::bad_request(
                    "invalid_lean_name",
                    format!("{label} has invalid guillemet segment: {raw:?}"),
                ));
            }
            segments.push(seg);
            match chars.peek().copied() {
                None => break,
                Some('.') => {
                    chars.next();
                }
                Some(_) => {
                    return Err(ApiError::bad_request(
                        "invalid_lean_name",
                        format!("{label} has unexpected character after '»': {raw:?}"),
                    ));
                }
            }
        } else {
            if !is_lean_id_first(first) {
                return Err(ApiError::bad_request(
                    "invalid_lean_name",
                    format!("{label} starts with invalid character {first:?}: {raw:?}"),
                ));
            }
            let mut seg = String::new();
            seg.push(chars.next().unwrap());
            let mut hit_dot = false;
            for ch in chars.by_ref() {
                if ch == '.' {
                    hit_dot = true;
                    break;
                }
                if !is_lean_id_rest(ch) {
                    return Err(ApiError::bad_request(
                        "invalid_lean_name",
                        format!("{label} contains invalid character {ch:?}: {raw:?}"),
                    ));
                }
                seg.push(ch);
            }
            segments.push(seg);
            if !hit_dot {
                break;
            }
        }
    }
    Ok(segments)
}

macro_rules! define_lean_name {
    ($name:ident, $label:literal, $forbid_path:expr) => {
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name {
            raw: String,
            segments: Vec<String>,
        }

        impl $name {
            pub fn parse(raw: &str) -> Result<Self, ApiError> {
                let segments = parse_lean_name_segments(raw, $label, $forbid_path)?;
                Ok(Self {
                    raw: raw.to_owned(),
                    segments,
                })
            }

            pub fn as_str(&self) -> &str {
                &self.raw
            }

            pub fn segments(&self) -> &[String] {
                &self.segments
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(&self.raw)
            }
        }

        impl Serialize for $name {
            fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
                s.serialize_str(&self.raw)
            }
        }

        impl<'de> Deserialize<'de> for $name {
            fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
                Self::parse(&String::deserialize(d)?).map_err(serde::de::Error::custom)
            }
        }
    };
}

define_lean_name!(LeanModuleName, "Lean module name", true);
define_lean_name!(LeanDeclName, "Lean declaration name", false);

/// Line prefix emitted by the rendered axioms driver before its compact JSON payload.
pub const AXIOMS_JSON_PREFIX: &str = "AXIOMS_JSON:";

/// Policy-free kernel axiom report for a single declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AxiomEntry {
    pub found: bool,
    pub axioms: Vec<String>,
}

fn lean_name_expr(segments: &[String]) -> String {
    let mut expr = String::from("Name.anonymous");
    for seg in segments {
        let quoted = serde_json::to_string(seg).expect("String JSON serialization cannot fail");
        expr = format!("(Name.str {expr} {quoted})");
    }
    expr
}

/// Render a Lean 4 `Lean.importModules` + `Lean.collectAxioms` driver script.
pub fn render_axioms_driver(module: &LeanModuleName, decls: &[LeanDeclName]) -> String {
    let mod_expr = lean_name_expr(module.segments());
    let decls_array = decls
        .iter()
        .map(|d| {
            let key_lit =
                serde_json::to_string(d.as_str()).expect("String JSON serialization cannot fail");
            format!("({key_lit}, {})", lean_name_expr(d.segments()))
        })
        .collect::<Vec<_>>()
        .join(", ");

    format!(
        "import Lean\n\
         open Lean\n\
         private def runAxiomsCheck : IO Unit := do\n  \
           initSearchPath (← findSysroot)\n  \
           let modName : Name := {mod_expr}\n  \
           let env ← Lean.importModules #[{{ module := modName }}] {{}} 0 (loadExts := false)\n  \
           let decls : Array (String × Name) := #[{decls_array}]\n  \
           let mut entries : List (String × Json) := []\n  \
           for (declStr, decl) in decls do\n    \
             if !env.contains decl then\n      \
               entries := entries ++ [(declStr, Json.mkObj [(\"found\", Json.bool false), (\"axioms\", Json.arr #[])])]\n    \
             else\n      \
               let coreCtx : Core.Context := {{ fileName := \"<axioms>\", fileMap := FileMap.ofString \"\" }}\n      \
               let coreState : Core.State := {{ env := env }}\n      \
               try\n        \
                 let (axioms, _) ← ((Lean.collectAxioms decl : CoreM (Array Name))).toIO coreCtx coreState\n        \
                 entries := entries ++ [(declStr, Json.mkObj [(\"found\", Json.bool true), (\"axioms\", Json.arr (Array.map (fun n => Json.str n.toString) axioms))])]\n      \
               catch _ =>\n        \
                 entries := entries ++ [(declStr, Json.mkObj [(\"found\", Json.bool false), (\"axioms\", Json.arr #[])])]\n  \
           IO.println (\"{AXIOMS_JSON_PREFIX}\" ++ (Json.mkObj entries).compress)\n\
         #eval runAxiomsCheck\n"
    )
}

fn parse_json_object(raw: &str) -> Option<Map<String, Value>> {
    match serde_json::from_str::<Value>(raw).ok()? {
        Value::Object(map) => Some(map),
        _ => None,
    }
}

fn extract_axioms_vec(val: Option<&Value>, decl: &str) -> Result<Vec<String>, ApiError> {
    let Some(v) = val else {
        return Ok(Vec::new());
    };
    let arr = v.as_array().ok_or_else(|| {
        ApiError::new(
            500,
            "axioms_parse_error",
            Blame::Lean,
            false,
            format!("expected array of axiom names for declaration {decl:?}"),
        )
    })?;
    arr.iter()
        .map(|item| {
            item.as_str().map(ToOwned::to_owned).ok_or_else(|| {
                ApiError::new(
                    500,
                    "axioms_parse_error",
                    Blame::Lean,
                    false,
                    format!("non-string axiom entry for declaration {decl:?}"),
                )
            })
        })
        .collect()
}

/// Parse stdout emitted by [`render_axioms_driver`] into [`AxiomEntry`] records.
pub fn parse_axioms_output(
    stdout: &str,
    requested: &[LeanDeclName],
    module: &str,
) -> Result<BTreeMap<String, AxiomEntry>, ApiError> {
    let mut payload = None;
    let mut fallback = None;
    for raw_line in stdout.lines().rev() {
        let line = raw_line.trim();
        if let Some(rest) = line.strip_prefix(AXIOMS_JSON_PREFIX) {
            payload = Some(parse_json_object(rest).ok_or_else(|| {
                ApiError::new(
                    500,
                    "axioms_parse_error",
                    Blame::Lean,
                    false,
                    "invalid JSON after AXIOMS_JSON prefix",
                )
                .with_details(json!({ "module": module }))
            })?);
            break;
        }
        if fallback.is_none() && line.starts_with('{') && line.ends_with('}') {
            fallback = parse_json_object(line);
        }
    }
    let obj = payload.or(fallback).ok_or_else(|| {
        let tail: String = stdout
            .chars()
            .rev()
            .take(500)
            .collect::<String>()
            .chars()
            .rev()
            .collect();
        ApiError::new(
            500,
            "axioms_parse_error",
            Blame::Lean,
            false,
            "failed to locate JSON axiom report in Lean output",
        )
        .with_details(json!({ "module": module, "stdout_tail": tail }))
    })?;

    let mut out = BTreeMap::new();
    for decl in requested {
        let key = decl.as_str();
        let entry = match obj.get(key) {
            None => AxiomEntry {
                found: false,
                axioms: Vec::new(),
            },
            Some(Value::Array(_)) => AxiomEntry {
                found: true,
                axioms: extract_axioms_vec(obj.get(key), key)?,
            },
            Some(Value::Object(map)) => {
                let found = map
                    .get("found")
                    .and_then(Value::as_bool)
                    .or_else(|| map.get("ok").and_then(Value::as_bool))
                    .unwrap_or(false);
                let axioms = if found {
                    extract_axioms_vec(map.get("axioms"), key)?
                } else {
                    Vec::new()
                };
                AxiomEntry { found, axioms }
            }
            Some(_) => {
                return Err(ApiError::new(
                    500,
                    "axioms_parse_error",
                    Blame::Lean,
                    false,
                    format!("unexpected axiom entry shape for declaration {key:?}"),
                ));
            }
        };
        out.insert(key.to_owned(), entry);
    }
    Ok(out)
}
