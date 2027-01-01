//! Lean 4 Unicode and guillemet-quoted (`«...»`) module & declaration identifier validation.

use crate::types::ApiError;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::collections::BTreeSet;
use std::fmt;

const MAX_LEAN_NAME_BYTES: usize = 2048;

/// Lean 4 unquoted identifier leading character (letters, Greek, math letterlike, `_`).
pub fn is_lean_id_first(c: char) -> bool {
    if c.is_ascii_alphabetic() || c == '_' {
        return true;
    }
    if c.is_ascii() || c.is_control() || c.is_whitespace() || c == '«' || c == '»' {
        return false;
    }
    // Exclude numeric digits and subscript/superscript modifiers as leading characters.
    if c.is_numeric() || is_lean_subscript_or_prime(c) {
        return false;
    }
    c.is_alphabetic() || is_math_letterlike_symbol(c)
}

/// Lean 4 unquoted identifier continuation character.
pub fn is_lean_id_rest(c: char) -> bool {
    is_lean_id_first(c)
        || c.is_ascii_digit()
        || matches!(c, '\'' | '!' | '?')
        || is_lean_subscript_or_prime(c)
}

fn is_math_letterlike_symbol(c: char) -> bool {
    matches!(
        c as u32,
        0x2100..=0x214F // Letterlike Symbols (ℕ, ℤ, ℚ, ℝ, ℂ, ℓ, etc.)
            | 0x1D400..=0x1D7FF // Mathematical Alphanumeric Symbols
    )
}

fn is_lean_subscript_or_prime(c: char) -> bool {
    matches!(
        c as u32,
        0x00B2 // ²
            | 0x00B3 // ³
            | 0x00B9 // ¹
            | 0x1D62..=0x1D6A // ᵢᵣᵤᵥᵦᵧᵨᵩᵪ
            | 0x2032..=0x2034 // ′ ″ ‴
            | 0x2057 // ⁗
            | 0x2070..=0x209F // Superscripts and Subscripts (⁰..ₜ)
            | 0x2C7C // ⱼ
    )
}

fn parse_lean_name_segments(
    raw: &str,
    label: &str,
    forbid_path_chars_in_guillemets: bool,
) -> Result<Vec<String>, ApiError> {
    if raw.is_empty() {
        return Err(ApiError::bad_request(
            "invalid_lean_name",
            format!("{label} must not be empty"),
        ));
    }
    if raw.len() > MAX_LEAN_NAME_BYTES {
        return Err(ApiError::bad_request(
            "invalid_lean_name",
            format!("{label} exceeds maximum length ({MAX_LEAN_NAME_BYTES} bytes)"),
        ));
    }
    if raw.chars().any(char::is_control) {
        return Err(ApiError::bad_request(
            "invalid_lean_name",
            format!("{label} must not contain control characters"),
        ));
    }

    let mut segments = Vec::new();
    let mut chars = raw.chars().peekable();

    loop {
        let Some(&first) = chars.peek() else {
            return Err(ApiError::bad_request(
                "invalid_lean_name",
                format!("{label} has an empty trailing segment: {raw:?}"),
            ));
        };

        if first == '«' {
            chars.next();
            let mut seg = String::new();
            let mut closed = false;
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
                        format!(
                            "{label} guillemet segment must not contain '/', '\\\\', or '.': {raw:?}"
                        ),
                    ));
                }
                seg.push(ch);
            }
            if !closed {
                return Err(ApiError::bad_request(
                    "invalid_lean_name",
                    format!("{label} has unclosed guillemet segment: {raw:?}"),
                ));
            }
            if seg.is_empty() {
                return Err(ApiError::bad_request(
                    "invalid_lean_name",
                    format!("{label} has empty guillemet segment: {raw:?}"),
                ));
            }
            segments.push(seg);
            match chars.peek().copied() {
                None => break,
                Some('.') => {
                    chars.next();
                }
                Some(other) => {
                    return Err(ApiError::bad_request(
                        "invalid_lean_name",
                        format!("{label} has unexpected character {other:?} after '»': {raw:?}"),
                    ));
                }
            }
        } else {
            if !is_lean_id_first(first) {
                return Err(ApiError::bad_request(
                    "invalid_lean_name",
                    format!("{label} segment starts with invalid character {first:?}: {raw:?}"),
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
                        format!(
                            "{label} contains invalid character {ch:?} in unquoted segment: {raw:?}"
                        ),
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

/// Validated Lean 4 module name safe for `import` statements and `Lean.importModules`.
///
/// Strictly rejects `/`, `\`, and `.` (including `..`) inside `«...»` segments to prevent
/// `modToFilePath` path traversal.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LeanModuleName {
    raw: String,
    segments: Vec<String>,
}

impl LeanModuleName {
    pub fn parse(raw: &str) -> Result<Self, ApiError> {
        let segments = parse_lean_name_segments(raw, "Lean module name", true)?;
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

impl fmt::Display for LeanModuleName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.raw)
    }
}

impl AsRef<str> for LeanModuleName {
    fn as_ref(&self) -> &str {
        &self.raw
    }
}

impl Serialize for LeanModuleName {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.raw)
    }
}

impl<'de> Deserialize<'de> for LeanModuleName {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let raw = String::deserialize(deserializer)?;
        Self::parse(&raw).map_err(serde::de::Error::custom)
    }
}

/// Validated Lean 4 declaration name supporting Unicode identifiers and `«...»` segments
/// (dots inside `«...»` are preserved inside a single segment).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LeanDeclName {
    raw: String,
    segments: Vec<String>,
}

impl LeanDeclName {
    pub fn parse(raw: &str) -> Result<Self, ApiError> {
        let segments = parse_lean_name_segments(raw, "Lean declaration name", false)?;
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

impl fmt::Display for LeanDeclName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.raw)
    }
}

impl AsRef<str> for LeanDeclName {
    fn as_ref(&self) -> &str {
        &self.raw
    }
}

impl Serialize for LeanDeclName {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.raw)
    }
}

impl<'de> Deserialize<'de> for LeanDeclName {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let raw = String::deserialize(deserializer)?;
        Self::parse(&raw).map_err(serde::de::Error::custom)
    }
}

/// Validate a list of import module names for `/warm`, preventing Lean syntax injection.
/// Returns ordered, deduplicated [`LeanModuleName`] values.
pub fn validate_warm_imports(imports: &[String]) -> Result<Vec<LeanModuleName>, ApiError> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(imports.len());
    for raw in imports {
        let parsed = LeanModuleName::parse(raw)?;
        if seen.insert(parsed.as_str().to_owned()) {
            out.push(parsed);
        }
    }
    Ok(out)
}
