//! Prefix-preserving UTF-16 incremental LSP `didChange`, 1-based coordinate normalization,
//! goal line-column calculation, and Lean/Lake setup-failure diagnostic detection.

use crate::types::{ApiError, DiagnosticSeverity, LspDiagnostic, OneBasedCol, OneBasedLine};
use serde::{Deserialize, Serialize};
use serde_json::Value;

/// Exact UTF-16 code-unit length of `s` (handles non-BMP surrogate pairs such as emoji/math).
pub fn utf16_len(s: &str) -> u32 {
    s.encode_utf16().count() as u32
}

/// 0-based LSP position (`line`, UTF-16 `character`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct LspPosition {
    pub line: u32,
    pub character: u32,
}

/// 0-based LSP range.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct LspRange {
    pub start: LspPosition,
    pub end: LspPosition,
}

/// LSP `TextDocumentContentChangeEvent` (ranged incremental edit when prefix matches, or full text).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IncrementalChange {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub range: Option<LspRange>,
    pub text: String,
}

/// Split `s` into LSP lines keeping line terminators (`\r\n`, `\n`, or `\r`).
fn split_lsp_lines_keepends(s: &str) -> Vec<&str> {
    let bytes = s.as_bytes();
    let mut lines = Vec::new();
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'\n' => {
                lines.push(&s[start..=i]);
                i += 1;
                start = i;
            }
            b'\r' => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
                    lines.push(&s[start..=i + 1]);
                    i += 2;
                } else {
                    lines.push(&s[start..=i]);
                    i += 1;
                }
                start = i;
            }
            _ => i += 1,
        }
    }
    if start < bytes.len() {
        lines.push(&s[start..]);
    }
    lines
}

fn ends_with_line_break(line: &str) -> bool {
    line.ends_with('\n') || line.ends_with('\r')
}

fn strip_line_break(line: &str) -> &str {
    if let Some(s) = line.strip_suffix("\r\n") {
        s
    } else if let Some(s) = line.strip_suffix('\n') {
        s
    } else if let Some(s) = line.strip_suffix('\r') {
        s
    } else {
        line
    }
}

fn end_position_of_lines(lines: &[&str]) -> LspPosition {
    let Some(&last) = lines.last() else {
        return LspPosition {
            line: 0,
            character: 0,
        };
    };
    if ends_with_line_break(last) {
        LspPosition {
            line: lines.len() as u32,
            character: 0,
        }
    } else {
        LspPosition {
            line: (lines.len() - 1) as u32,
            character: utf16_len(last),
        }
    }
}

/// Compute a line-aligned prefix-preserving UTF-16 incremental LSP `didChange` edit so
/// unchanged Lean import headers remain cached in the worker elaboration tree.
pub fn compute_incremental_change(old_text: &str, new_text: &str) -> IncrementalChange {
    let old_lines = split_lsp_lines_keepends(old_text);
    let new_lines = split_lsp_lines_keepends(new_text);

    let mut prefix = 0usize;
    while prefix < old_lines.len()
        && prefix < new_lines.len()
        && old_lines[prefix] == new_lines[prefix]
    {
        prefix += 1;
    }

    if prefix == 0 {
        return IncrementalChange {
            range: None,
            text: new_text.to_owned(),
        };
    }

    let end = end_position_of_lines(&old_lines);

    // If the entire `old_text` matched and the last line has no trailing newline,
    // `new_text` must equal `old_text` (or else the last line wouldn't match); emit a
    // zero-width range at `end` so `start <= end` always holds.
    let start = if !ends_with_line_break(old_lines[prefix - 1]) {
        end
    } else {
        LspPosition {
            line: prefix as u32,
            character: 0,
        }
    };

    let mut text = String::new();
    for line in &new_lines[prefix..] {
        text.push_str(line);
    }

    IncrementalChange {
        range: Some(LspRange { start, end }),
        text,
    }
}

fn lsp_position_to_byte_offset(text: &str, pos: LspPosition) -> Result<usize, ApiError> {
    let lines = split_lsp_lines_keepends(text);
    let line_idx = pos.line as usize;

    let mut byte_offset = 0usize;
    if line_idx > lines.len() {
        return Err(ApiError::bad_request(
            "invalid_lsp_position",
            format!("LSP line {} out of bounds", pos.line),
        ));
    }
    for line in lines.iter().take(line_idx) {
        byte_offset += line.len();
    }
    if line_idx == lines.len() {
        if pos.character == 0 {
            return Ok(byte_offset);
        }
        return Err(ApiError::bad_request(
            "invalid_lsp_position",
            format!(
                "LSP character {} out of bounds on trailing empty line {}",
                pos.character, pos.line
            ),
        ));
    }

    let content = strip_line_break(lines[line_idx]);
    let mut utf16_seen = 0u32;
    for (idx, ch) in content.char_indices() {
        if utf16_seen == pos.character {
            return Ok(byte_offset + idx);
        }
        utf16_seen += ch.len_utf16() as u32;
        if utf16_seen > pos.character {
            return Err(ApiError::bad_request(
                "invalid_lsp_position",
                "LSP character splits a UTF-16 surrogate pair",
            ));
        }
    }
    if utf16_seen == pos.character {
        return Ok(byte_offset + content.len());
    }
    Err(ApiError::bad_request(
        "invalid_lsp_position",
        format!(
            "LSP character {} exceeds UTF-16 line length {}",
            pos.character, utf16_seen
        ),
    ))
}

/// Apply an [`IncrementalChange`] to `old_text` using exact UTF-16 LSP range semantics.
pub fn apply_incremental_change(
    old_text: &str,
    change: &IncrementalChange,
) -> Result<String, ApiError> {
    let Some(range) = change.range else {
        return Ok(change.text.clone());
    };
    if range.start > range.end {
        return Err(ApiError::bad_request(
            "invalid_lsp_range",
            "LSP range start must be <= end",
        ));
    }
    let start_byte = lsp_position_to_byte_offset(old_text, range.start)?;
    let end_byte = lsp_position_to_byte_offset(old_text, range.end)?;
    let mut out =
        String::with_capacity(old_text.len() - (end_byte - start_byte) + change.text.len());
    out.push_str(&old_text[..start_byte]);
    out.push_str(&change.text);
    out.push_str(&old_text[end_byte..]);
    Ok(out)
}

/// Compute 1-based UTF-16 `(first_non_ws_col, eol_col)` for 1-based `line` in `text`.
///
/// Validates `1 <= line <= line_count`.
pub fn goal_line_columns(
    text: &str,
    line: OneBasedLine,
) -> Result<(OneBasedCol, OneBasedCol), ApiError> {
    let lines = split_lsp_lines_keepends(text);
    let line_idx = line.to_zero_based() as usize;
    if line_idx >= lines.len() {
        return Err(ApiError::bad_request(
            "line_out_of_range",
            format!("line {} out of range ({} lines)", line.get(), lines.len()),
        ));
    }
    let content = strip_line_break(lines[line_idx]);
    let trimmed = content.trim_start_matches([' ', '\t']);
    let leading_ws = &content[..content.len() - trimmed.len()];
    let first_non_ws = OneBasedCol::from_zero_based(utf16_len(leading_ws));
    let eol = OneBasedCol::from_zero_based(utf16_len(content));
    Ok((first_non_ws, eol))
}

/// Normalize a raw LSP `Diagnostic` JSON object into a strictly 1-based [`LspDiagnostic`]
/// with severity in `"error" | "warning" | "info" | "hint"`.
pub fn normalize_lsp_diagnostic(rel_path: &str, raw: &Value) -> LspDiagnostic {
    let range = raw.get("range").and_then(Value::as_object);
    let start = range
        .and_then(|r| r.get("start"))
        .and_then(Value::as_object);
    let end = range
        .and_then(|r| r.get("end"))
        .and_then(Value::as_object)
        .or(start);

    let sl = start
        .and_then(|s| s.get("line"))
        .and_then(Value::as_u64)
        .unwrap_or(0)
        .min(u32::MAX as u64) as u32;
    let sc = start
        .and_then(|s| s.get("character"))
        .and_then(Value::as_u64)
        .unwrap_or(0)
        .min(u32::MAX as u64) as u32;
    let el = end
        .and_then(|e| e.get("line"))
        .and_then(Value::as_u64)
        .unwrap_or(sl as u64)
        .min(u32::MAX as u64) as u32;
    let ec = end
        .and_then(|e| e.get("character"))
        .and_then(Value::as_u64)
        .unwrap_or(sc as u64)
        .min(u32::MAX as u64) as u32;

    let severity_code = raw.get("severity").and_then(Value::as_i64).unwrap_or(1);
    let message = raw
        .get("message")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_owned();

    LspDiagnostic {
        file: rel_path.to_owned(),
        line: OneBasedLine::from_zero_based(sl),
        col: OneBasedCol::from_zero_based(sc),
        end_line: OneBasedLine::from_zero_based(el),
        end_col: OneBasedCol::from_zero_based(ec),
        severity: DiagnosticSeverity::from_lsp_code(severity_code),
        message,
    }
}

/// Detect diagnostics caused by missing/stale Lake setup or `.olean` files rather than
/// user proof errors.
pub fn is_setup_failure_diagnostic(msg: &str) -> bool {
    let lower = msg.to_ascii_lowercase();
    lower.contains("unknown module prefix")
        || lower.contains("lake setup-file")
        || (lower.contains("object file") && lower.contains("does not exist"))
        || lower.contains("failed to read file")
}

/// Detect diagnostics emitted by Lean 4's LSP watchdog when a per-file worker process
/// crashes or terminates abnormally (as opposed to deterministic import/header errors
/// that also emit `$/lean/fileProgress` with `kind = 2`).
pub fn is_worker_crash_diagnostic(msg: &str) -> bool {
    let lower = msg.to_ascii_lowercase();
    lower.contains("lean server exited")
        || lower.contains("server process for")
        || lower.contains("worker crashed")
        || lower.contains("file worker crashed")
        || lower.contains("internal server error")
        || (lower.contains("process") && lower.contains("exited with code"))
}
