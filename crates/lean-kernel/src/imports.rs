//! Lean 4 import header parsing, `srcDir` discovery, Kahn topological reverse-import closure,
//! and Lean 4.35–4.38 build artifact suffix tables.

use crate::types::{RelPath, Sha256Hex, sha256_hex};
use crate::validation::LeanModuleName;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Compiled library artifact suffixes under `.lake/build/lib/lean/` and `.lake/build/lib/`
/// across Lean 4.33–4.38 (including module-system `.olean.private`/`.olean.server`).
pub const LIB_ARTIFACT_SUFFIXES: &[&str] = &[
    ".olean",
    ".olean.hash",
    ".olean.trace",
    ".olean.private",
    ".olean.private.hash",
    ".olean.private.trace",
    ".olean.server",
    ".olean.server.hash",
    ".olean.server.trace",
    ".ilean",
    ".ilean.hash",
    ".ilean.trace",
    ".ir",
    ".ir.sig",
    ".ir.hash",
    ".ir.trace",
    ".trace",
    ".ltar",
    ".ltar.hash",
    ".export",
    ".setup.json",
    ".setup.json.hash",
    ".setup.json.trace",
    ".extra",
    ".log",
];

/// Compiled IR artifact suffixes under `.lake/build/ir/` across Lean 4.33–4.38.
pub const IR_ARTIFACT_SUFFIXES: &[&str] = &[
    ".c",
    ".c.hash",
    ".c.trace",
    ".c.o.export",
    ".c.o.export.hash",
    ".c.o.export.trace",
    ".c.o.noexport",
    ".c.o.noexport.hash",
    ".c.o.noexport.trace",
    ".o",
    ".o.hash",
    ".o.trace",
    ".bc",
    ".bc.hash",
    ".bc.trace",
    ".bc.o",
    ".bc.o.hash",
    ".bc.o.trace",
    ".ir",
    ".ir.sig",
    ".ir.hash",
    ".ir.trace",
    ".irsetup.json",
    ".irsetup.json.hash",
    ".irsetup.json.trace",
    ".setup.json",
    ".setup.json.hash",
    ".setup.json.trace",
    ".extra",
    ".log",
];

/// Parsed `[[lean_lib]]` / `lean_lib` specification from `lakefile.toml` or `lakefile.lean`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LakeLibSpec {
    pub name: String,
    pub src_dir: String,
    pub roots: Vec<String>,
    pub globs: Vec<String>,
}

/// Parsed Lean file header with malformed-import syntax detection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedLeanHeader {
    pub imports: Vec<String>,
    pub normalized_lines: Vec<String>,
    pub has_malformed_import: bool,
}

/// Deterministic reverse-import closure in Kahn topological order (dependencies before dependents).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReverseClosure {
    pub changed_modules: Vec<String>,
    pub affected_modules: Vec<String>,
    pub affected_files: Vec<String>,
}

/// Strip Lean `--` line comments, nested `/- ... -/` block comments, and `"..."` string
/// literal contents while preserving line breaks (`\n`).
pub fn strip_lean_comments_and_strings(src: &str) -> String {
    strip_lean_impl(src, true)
}

fn strip_lean_impl(src: &str, strip_strings: bool) -> String {
    let mut out = String::with_capacity(src.len());
    let mut chars = src.chars().peekable();
    let (mut block_depth, mut in_line, mut in_str) = (0usize, false, false);

    while let Some(ch) = chars.next() {
        if in_line {
            if ch == '\n' {
                in_line = false;
                out.push('\n');
            }
        } else if block_depth > 0 {
            if ch == '/' && chars.peek() == Some(&'-') {
                chars.next();
                block_depth += 1;
            } else if ch == '-' && chars.peek() == Some(&'/') {
                chars.next();
                block_depth -= 1;
            } else if ch == '\n' {
                out.push('\n');
            }
        } else if in_str {
            if ch == '\\' {
                if let Some(esc) = chars.next() {
                    if !strip_strings {
                        out.push(ch);
                        out.push(esc);
                    } else if esc == '\n' {
                        out.push('\n');
                    }
                }
            } else if ch == '"' {
                in_str = false;
                out.push(if strip_strings { ' ' } else { '"' });
            } else if !strip_strings {
                out.push(ch);
            } else if ch == '\n' {
                out.push('\n');
            }
        } else if ch == '-' && chars.peek() == Some(&'-') {
            chars.next();
            in_line = true;
        } else if ch == '/' && chars.peek() == Some(&'-') {
            chars.next();
            block_depth = 1;
        } else if ch == '"' {
            in_str = true;
            out.push(if strip_strings { ' ' } else { '"' });
        } else {
            out.push(ch);
        }
    }
    out
}

fn tokenize_header_line(line: &str) -> Vec<String> {
    let (mut tokens, mut cur, mut in_guil) = (Vec::new(), String::new(), false);
    for ch in line.chars() {
        if in_guil {
            cur.push(ch);
            in_guil = ch != '»';
        } else if ch == '«' {
            in_guil = true;
            cur.push(ch);
        } else if ch.is_whitespace() {
            if !cur.is_empty() {
                tokens.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push(ch);
        }
    }
    if !cur.is_empty() {
        tokens.push(cur);
    }
    tokens
}

/// Parse a Lean file header, returning deduplicated imports, normalized header lines, and
/// `has_malformed_import` (set `true` if any header line starting with `import` /
/// `public import` / `private import` / `meta import` fails module validation instead of
/// silently truncating).
pub fn parse_lean_header(src: &str) -> ParsedLeanHeader {
    let stripped = strip_lean_comments_and_strings(src);
    let (mut imports, mut seen, mut norm_lines) = (Vec::new(), BTreeSet::new(), Vec::new());
    let mut has_malformed_import = false;

    for raw_line in stripped.lines() {
        let tokens = tokenize_header_line(raw_line);
        if tokens.is_empty() {
            continue;
        }
        if tokens.len() == 1 && matches!(tokens[0].as_str(), "module" | "prelude") {
            norm_lines.push(tokens[0].clone());
            continue;
        }

        let mut idx = 0;
        while idx < tokens.len() && matches!(tokens[idx].as_str(), "public" | "private" | "meta") {
            idx += 1;
        }
        if idx >= tokens.len() || tokens[idx] != "import" {
            break;
        }

        let mods_prefix = &tokens[..idx];
        idx += 1;
        let has_all = idx < tokens.len() && tokens[idx] == "all";
        if has_all {
            idx += 1;
        }

        let line_mods = &tokens[idx..];
        if line_mods.is_empty() || !line_mods.iter().all(|t| LeanModuleName::parse(t).is_ok()) {
            has_malformed_import = true;
            break;
        }

        let mut norm: Vec<&str> = mods_prefix.iter().map(String::as_str).collect();
        norm.push("import");
        if has_all {
            norm.push("all");
        }
        for m in line_mods {
            if seen.insert(m.clone()) {
                imports.push(m.clone());
            }
            norm.push(m.as_str());
        }
        norm_lines.push(norm.join(" "));
    }

    ParsedLeanHeader {
        imports,
        normalized_lines: norm_lines,
        has_malformed_import,
    }
}

/// Extract ordered, deduplicated Lean module imports from the file header only.
///
/// Stops scanning as soon as a non-header token appears after `module`, `prelude`, and `import`
/// lines. Supports `public`/`private`/`meta`/`all` modifiers and multi-module `import Foo Bar`.
pub fn extract_lean_imports(src: &str) -> Vec<String> {
    parse_lean_header(src).imports
}

/// Hash the normalized Lean import header for ephemeral slot affinity.
pub fn extract_import_header_sha256(src: &str) -> Sha256Hex {
    let parsed = parse_lean_header(src);
    sha256_hex(parsed.normalized_lines.join("\n").as_bytes())
}

fn push_unique_dir(dirs: &mut Vec<String>, seen: &mut BTreeSet<String>, raw: &str) {
    let trimmed = raw.trim().trim_start_matches("./").trim_end_matches('/');
    let norm = if trimmed.is_empty() || trimmed == "." {
        Some(String::new())
    } else {
        RelPath::parse(trimmed).ok().map(RelPath::into_inner)
    };
    if let Some(d) = norm
        && seen.insert(d.clone())
    {
        dirs.push(d);
    }
}

fn extract_quoted_value(after_op: &str) -> Option<String> {
    let trimmed = after_op.trim_start();
    let quote = trimmed.chars().next()?;
    if quote != '"' && quote != '\'' {
        return None;
    }
    let mut val = String::new();
    let mut chars = trimmed[quote.len_utf8()..].chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' && quote == '"' {
            if let Some(esc) = chars.next() {
                val.push(esc);
            }
        } else if ch == quote {
            return Some(val);
        } else {
            val.push(ch);
        }
    }
    None
}

/// Parse `srcDir` entries from `lakefile.toml` and/or `lakefile.lean`.
/// Always returns deduplicated root prefixes with `""` (project root) included as fallback.
pub fn parse_lakefile_src_dirs(
    lakefile_toml: Option<&str>,
    lakefile_lean: Option<&str>,
) -> Vec<String> {
    let (mut dirs, mut seen) = (Vec::new(), BTreeSet::new());

    if let Some(toml) = lakefile_toml {
        for line in toml.lines().map(str::trim) {
            if !line.is_empty()
                && !line.starts_with('#')
                && let Some((lhs, rhs)) = line.split_once('=')
                && lhs.trim() == "srcDir"
                && let Some(val) = extract_quoted_value(rhs)
            {
                push_unique_dir(&mut dirs, &mut seen, &val);
            }
        }
        // Also capture `srcDir = "..."` inside inline array-of-tables (`lean_lib = [ { ... } ]`).
        for lib in parse_lakefile_toml_libs(toml) {
            if !lib.src_dir.is_empty() {
                push_unique_dir(&mut dirs, &mut seen, &lib.src_dir);
            }
        }
    }

    if let Some(lean) = lakefile_lean {
        let stripped = strip_lean_impl(lean, false);
        let mut cursor = stripped.as_str();
        while let Some(pos) = cursor.find("srcDir") {
            let before_ok = pos == 0
                || !cursor[..pos]
                    .chars()
                    .next_back()
                    .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
            let after = &cursor[pos + "srcDir".len()..];
            if before_ok
                && let Some(rest) = after.trim_start().strip_prefix(":=")
                && let Some(val) = extract_quoted_value(rest)
            {
                push_unique_dir(&mut dirs, &mut seen, &val);
            }
            cursor = after;
        }
    }

    if seen.insert(String::new()) {
        dirs.push(String::new());
    }
    dirs
}

fn normalize_src_dir(raw: &str) -> Option<String> {
    let trimmed = raw.trim().trim_start_matches("./").trim_end_matches('/');
    if trimmed.is_empty() || trimmed == "." {
        Some(String::new())
    } else {
        RelPath::parse(trimmed).ok().map(RelPath::into_inner)
    }
}

fn strip_toml_comment(line: &str) -> &str {
    let mut in_dq = false;
    let mut in_sq = false;
    let mut escaped = false;
    for (idx, ch) in line.char_indices() {
        if in_dq {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_dq = false;
            }
        } else if in_sq {
            if ch == '\'' {
                in_sq = false;
            }
        } else if ch == '"' {
            in_dq = true;
        } else if ch == '\'' {
            in_sq = true;
        } else if ch == '#' {
            return &line[..idx];
        }
    }
    line
}

fn extract_quoted_string_list(raw: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = raw;
    while !rest.is_empty() {
        let Some(pos) = rest.find(['"', '\'']) else {
            break;
        };
        let slice = &rest[pos..];
        let quote = slice.chars().next().unwrap();
        let mut val = String::new();
        let mut chars = slice[quote.len_utf8()..].char_indices();
        let mut end_offset = None;
        while let Some((i, ch)) = chars.next() {
            if ch == '\\' && quote == '"' {
                if let Some((_, esc)) = chars.next() {
                    val.push(esc);
                }
            } else if ch == quote {
                end_offset = Some(quote.len_utf8() + i + ch.len_utf8());
                break;
            } else {
                val.push(ch);
            }
        }
        if let Some(end) = end_offset {
            out.push(val);
            rest = &slice[end..];
        } else {
            break;
        }
    }
    out
}

fn finalize_lake_lib(
    name: String,
    src_dir: Option<String>,
    default_src_dir: &str,
    mut roots: Vec<String>,
    mut globs: Vec<String>,
) -> Option<LakeLibSpec> {
    let clean_name = name.trim().trim_matches('«').trim_matches('»').to_owned();
    if clean_name.is_empty() {
        return None;
    }
    if roots.is_empty() {
        roots.push(clean_name.clone());
    }
    if globs.is_empty() {
        globs = roots.iter().map(|r| format!("{r}.*")).collect();
    }
    Some(LakeLibSpec {
        name: clean_name,
        src_dir: src_dir.unwrap_or_else(|| default_src_dir.to_owned()),
        roots,
        globs,
    })
}

/// Parse top-level TOML inline-table array `lean_lib = [ { ... }, { ... } ]`.
fn parse_toml_inline_lean_libs(rhs: &str, default_src_dir: &str) -> Vec<LakeLibSpec> {
    let mut libs = Vec::new();
    let bytes = rhs.as_bytes();
    let mut idx = 0usize;
    let mut in_dq = false;
    let mut in_sq = false;
    let mut escaped = false;
    let mut brace_depth = 0usize;
    let mut table_start: Option<usize> = None;

    while idx < bytes.len() {
        let ch = bytes[idx] as char;
        if in_dq {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_dq = false;
            }
        } else if in_sq {
            if ch == '\'' {
                in_sq = false;
            }
        } else {
            match ch {
                '"' => in_dq = true,
                '\'' => in_sq = true,
                '{' => {
                    if brace_depth == 0 {
                        table_start = Some(idx + 1);
                    }
                    brace_depth += 1;
                }
                '}' if brace_depth > 0 => {
                    brace_depth -= 1;
                    if brace_depth == 0
                        && let Some(start) = table_start.take()
                        && let Some(spec) =
                            parse_toml_inline_lib_table(&rhs[start..idx], default_src_dir)
                    {
                        libs.push(spec);
                    }
                }
                _ => {}
            }
        }
        idx += 1;
    }
    libs
}

fn split_top_level_commas(raw: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut in_dq = false;
    let mut in_sq = false;
    let mut escaped = false;
    let mut bracket_depth = 0usize;
    let mut brace_depth = 0usize;
    for (idx, ch) in raw.char_indices() {
        if in_dq {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_dq = false;
            }
        } else if in_sq {
            if ch == '\'' {
                in_sq = false;
            }
        } else {
            match ch {
                '"' => in_dq = true,
                '\'' => in_sq = true,
                '[' => bracket_depth += 1,
                ']' => bracket_depth = bracket_depth.saturating_sub(1),
                '{' => brace_depth += 1,
                '}' => brace_depth = brace_depth.saturating_sub(1),
                ',' if bracket_depth == 0 && brace_depth == 0 => {
                    parts.push(&raw[start..idx]);
                    start = idx + 1;
                }
                _ => {}
            }
        }
    }
    if start <= raw.len() {
        parts.push(&raw[start..]);
    }
    parts
}

fn parse_toml_inline_lib_table(body: &str, default_src_dir: &str) -> Option<LakeLibSpec> {
    let mut name: Option<String> = None;
    let mut src_dir: Option<String> = None;
    let mut roots: Vec<String> = Vec::new();
    let mut globs: Vec<String> = Vec::new();

    for field in split_top_level_commas(body) {
        let Some((lhs_raw, rhs_raw)) = field.split_once('=') else {
            continue;
        };
        let lhs = lhs_raw.trim();
        let rhs = rhs_raw.trim();
        match lhs {
            "name" => {
                if let Some(val) = extract_quoted_value(rhs) {
                    name = Some(val);
                }
            }
            "srcDir" => {
                if let Some(val) = extract_quoted_value(rhs)
                    && let Some(norm) = normalize_src_dir(&val)
                {
                    src_dir = Some(norm);
                }
            }
            "roots" if rhs.starts_with('[') => {
                roots = extract_quoted_string_list(rhs);
            }
            "globs" if rhs.starts_with('[') => {
                globs = extract_quoted_string_list(rhs);
            }
            _ => {}
        }
    }

    finalize_lake_lib(name?, src_dir, default_src_dir, roots, globs)
}

fn bracket_balance_delta(s: &str) -> i32 {
    let mut delta = 0i32;
    let mut in_dq = false;
    let mut in_sq = false;
    let mut escaped = false;
    for ch in s.chars() {
        if in_dq {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_dq = false;
            }
        } else if in_sq {
            if ch == '\'' {
                in_sq = false;
            }
        } else {
            match ch {
                '"' => in_dq = true,
                '\'' => in_sq = true,
                '[' => delta += 1,
                ']' => delta -= 1,
                _ => {}
            }
        }
    }
    delta
}

fn parse_lakefile_toml_libs(toml: &str) -> Vec<LakeLibSpec> {
    #[derive(Default)]
    struct RawLib {
        name: Option<String>,
        src_dir: Option<String>,
        roots: Vec<String>,
        globs: Vec<String>,
    }

    let mut default_src_dir = String::new();
    let mut libs: Vec<LakeLibSpec> = Vec::new();
    let mut in_top = true;
    let mut in_lean_lib = false;
    let mut cur = RawLib::default();

    let lines: Vec<&str> = toml.lines().collect();
    let mut i = 0usize;
    while i < lines.len() {
        let cleaned = strip_toml_comment(lines[i]).trim();
        i += 1;
        if cleaned.is_empty() {
            continue;
        }
        if cleaned.starts_with('[') {
            if in_lean_lib {
                if let Some(name) = cur.name.take()
                    && let Some(spec) = finalize_lake_lib(
                        name,
                        cur.src_dir.take(),
                        &default_src_dir,
                        cur.roots,
                        cur.globs,
                    )
                {
                    libs.push(spec);
                }
                cur = RawLib::default();
            }
            in_top = false;
            in_lean_lib = cleaned == "[[lean_lib]]";
            continue;
        }

        let Some((lhs_raw, rhs_raw)) = cleaned.split_once('=') else {
            continue;
        };
        let lhs = lhs_raw.trim();
        let mut rhs = rhs_raw.trim().to_owned();
        if rhs.starts_with('[') {
            let mut depth = bracket_balance_delta(&rhs);
            while depth > 0 && i < lines.len() {
                let cont = strip_toml_comment(lines[i]).trim();
                i += 1;
                if !cont.is_empty() {
                    depth += bracket_balance_delta(cont);
                    rhs.push(' ');
                    rhs.push_str(cont);
                }
            }
        }

        if in_top {
            if lhs == "srcDir"
                && let Some(val) = extract_quoted_value(&rhs)
                && let Some(norm) = normalize_src_dir(&val)
            {
                default_src_dir = norm;
            } else if lhs == "lean_lib" && rhs.starts_with('[') {
                libs.extend(parse_toml_inline_lean_libs(&rhs, &default_src_dir));
            }
            continue;
        }

        if !in_lean_lib {
            continue;
        }

        match lhs {
            "name" => {
                if let Some(val) = extract_quoted_value(&rhs) {
                    cur.name = Some(val);
                }
            }
            "srcDir" => {
                if let Some(val) = extract_quoted_value(&rhs)
                    && let Some(norm) = normalize_src_dir(&val)
                {
                    cur.src_dir = Some(norm);
                }
            }
            "roots" if rhs.trim_start().starts_with('[') => {
                cur.roots = extract_quoted_string_list(&rhs);
            }
            "globs" if rhs.trim_start().starts_with('[') => {
                cur.globs = extract_quoted_string_list(&rhs);
            }
            _ => {}
        }
    }

    if in_lean_lib
        && let Some(name) = cur.name.take()
        && let Some(spec) = finalize_lake_lib(
            name,
            cur.src_dir.take(),
            &default_src_dir,
            cur.roots,
            cur.globs,
        )
    {
        libs.push(spec);
    }
    libs
}

fn parse_lean_ident_token(raw: &str) -> Option<String> {
    let s = raw.trim().trim_start_matches('`');
    if s.is_empty() {
        return None;
    }
    let mut out = String::new();
    let mut in_guil = false;
    for ch in s.chars() {
        if in_guil {
            out.push(ch);
            if ch == '»' {
                in_guil = false;
            }
        } else if ch == '«' {
            in_guil = true;
            out.push(ch);
        } else if ch.is_alphanumeric() || matches!(ch, '_' | '.' | '\'' | '!' | '?') {
            out.push(ch);
        } else {
            break;
        }
    }
    let trimmed = out.trim_end_matches('.');
    (!trimmed.is_empty()).then(|| trimmed.to_owned())
}

fn parse_lean_name_array(block: &str, field: &str) -> Option<Vec<String>> {
    let pos = find_field_assign(block, field)?;
    let after = block[pos..].trim_start();
    let bracket_start = after.find('[')?;
    let rest = &after[bracket_start + 1..];
    let bracket_end = rest.find(']')?;
    let inside = &rest[..bracket_end];
    let mut out = Vec::new();
    for item in inside.split(',') {
        let item = item.trim();
        if item.is_empty() {
            continue;
        }
        if let Some(q) = extract_quoted_value(item) {
            out.push(q);
        } else if let Some(id) = parse_lean_ident_token(item) {
            out.push(id);
        }
    }
    Some(out)
}

fn parse_lean_globs_array(block: &str) -> Option<Vec<String>> {
    let pos = find_field_assign(block, "globs")?;
    let after = block[pos..].trim_start();
    let bracket_start = after.find('[')?;
    let rest = &after[bracket_start + 1..];
    let bracket_end = rest.find(']')?;
    let inside = &rest[..bracket_end];
    let mut out = Vec::new();
    for item in inside.split(',') {
        let item = item.trim();
        if item.is_empty() {
            continue;
        }
        let item = item.trim_start_matches("Glob.").trim_start_matches('.');
        if let Some(rest) = item.strip_prefix("andSubmodules") {
            if let Some(id) = parse_lean_ident_token(rest) {
                out.push(format!("{id}.*"));
            }
        } else if let Some(rest) = item.strip_prefix("submodules") {
            if let Some(id) = parse_lean_ident_token(rest) {
                out.push(format!("{id}.+"));
            }
        } else if let Some(rest) = item.strip_prefix("one") {
            if let Some(id) = parse_lean_ident_token(rest) {
                out.push(id);
            }
        } else if let Some(q) = extract_quoted_value(item) {
            out.push(q);
        } else if let Some(id) = parse_lean_ident_token(item) {
            // Bare name in Lake `globs := #[`Foo]` is `Glob.one`.
            out.push(id);
        }
    }
    Some(out)
}

fn find_field_assign(block: &str, field: &str) -> Option<usize> {
    let mut offset = 0usize;
    while let Some(pos) = block[offset..].find(field) {
        let abs = offset + pos;
        let before_ok = abs == 0
            || !block[..abs]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '.');
        let after_start = abs + field.len();
        let after = &block[after_start..];
        let trimmed = after.trim_start();
        if before_ok && let Some(rest) = trimmed.strip_prefix(":=") {
            let consumed = after.len() - rest.len();
            return Some(after_start + consumed);
        }
        offset = after_start;
    }
    None
}

fn parse_lakefile_lean_libs(lean: &str) -> Vec<LakeLibSpec> {
    let stripped = strip_lean_impl(lean, false);
    let lines: Vec<&str> = stripped.lines().collect();

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum SectionKind {
        Other,
        Package,
        LeanLib,
    }

    let mut default_src_dir = String::new();
    let mut sections: Vec<(SectionKind, String, String)> = Vec::new();
    let mut cur_kind = SectionKind::Other;
    let mut cur_name = String::new();
    let mut cur_body = String::new();

    for raw_line in lines {
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let is_indented = raw_line.starts_with(' ') || raw_line.starts_with('\t');
        if !is_indented {
            let mut rest = trimmed;
            while rest.starts_with("@[") {
                if let Some(end) = rest.find(']') {
                    rest = rest[end + 1..].trim_start();
                } else {
                    break;
                }
            }
            if let Some(after) = rest
                .strip_prefix("package")
                .filter(|s| s.is_empty() || s.starts_with(char::is_whitespace))
            {
                sections.push((
                    cur_kind,
                    std::mem::take(&mut cur_name),
                    std::mem::take(&mut cur_body),
                ));
                cur_kind = SectionKind::Package;
                cur_body.push_str(after);
                cur_body.push('\n');
                continue;
            }
            if let Some(after) = rest
                .strip_prefix("lean_lib")
                .filter(|s| s.starts_with(char::is_whitespace))
            {
                sections.push((
                    cur_kind,
                    std::mem::take(&mut cur_name),
                    std::mem::take(&mut cur_body),
                ));
                let after = after.trim_start();
                let name = parse_lean_ident_token(after).unwrap_or_default();
                cur_kind = SectionKind::LeanLib;
                cur_name = name;
                cur_body.push_str(after);
                cur_body.push('\n');
                continue;
            }
            if matches!(
                rest.split_whitespace().next(),
                Some(
                    "lean_exe"
                        | "require"
                        | "target"
                        | "extern_lib"
                        | "script"
                        | "def"
                        | "abbrev"
                        | "import"
                        | "open"
                )
            ) {
                sections.push((
                    cur_kind,
                    std::mem::take(&mut cur_name),
                    std::mem::take(&mut cur_body),
                ));
                cur_kind = SectionKind::Other;
                continue;
            }
        }
        cur_body.push_str(raw_line);
        cur_body.push('\n');
    }
    sections.push((cur_kind, cur_name, cur_body));

    for (kind, _, body) in &sections {
        if *kind == SectionKind::Package
            && let Some(pos) = find_field_assign(body, "srcDir")
            && let Some(val) = extract_quoted_value(&body[pos..])
            && let Some(norm) = normalize_src_dir(&val)
        {
            default_src_dir = norm;
        }
    }

    let mut libs = Vec::new();
    for (kind, name, body) in sections {
        if kind != SectionKind::LeanLib || name.is_empty() {
            continue;
        }
        let src_dir = find_field_assign(&body, "srcDir")
            .and_then(|pos| extract_quoted_value(&body[pos..]))
            .and_then(|v| normalize_src_dir(&v));
        let roots = parse_lean_name_array(&body, "roots").unwrap_or_default();
        let globs = parse_lean_globs_array(&body).unwrap_or_default();
        if let Some(spec) = finalize_lake_lib(name, src_dir, &default_src_dir, roots, globs) {
            libs.push(spec);
        }
    }
    libs
}

/// Parse `[[lean_lib]]` / `lean_lib = [...]` (TOML) or `lean_lib Foo where ...` (Lean)
/// declarations from a lakefile.
pub fn parse_lakefile_libs(lakefile_toml_or_lean: &str) -> Vec<LakeLibSpec> {
    let looks_toml = lakefile_toml_or_lean.lines().any(|l| {
        let t = strip_toml_comment(l).trim();
        t == "[[lean_lib]]"
            || t == "[[lean_exe]]"
            || t == "[[require]]"
            || t.split_once('=').is_some_and(|(lhs, rhs)| {
                matches!(lhs.trim(), "lean_lib" | "lean_exe" | "require")
                    && rhs.trim_start().starts_with('[')
            })
    });
    if looks_toml {
        parse_lakefile_toml_libs(lakefile_toml_or_lean)
    } else {
        let lean_libs = parse_lakefile_lean_libs(lakefile_toml_or_lean);
        if !lean_libs.is_empty() {
            lean_libs
        } else {
            parse_lakefile_toml_libs(lakefile_toml_or_lean)
        }
    }
}

/// Match `rel_path` against `libs` and return the shared-slot directory prefix
/// (e.g. `src/P2M/Sol` or `CFSG`) ONLY when `rel_path` belongs to a `Glob.submodules` (`Foo.+`)
/// or `Glob.andSubmodules` (`Foo.*`, or default `lean_lib` without explicit single-module
/// `Glob.one`) library where `<prefix>/__ls_slot_<k>.lean` is guaranteed to match the EXACT
/// SAME `lean_lib` and inherit its `leanOptions` & `package?`.
///
/// Returns `None` for single-module `Glob.one` libraries, root-level files without a matching
/// submodule glob, or files matching no `lean_lib` (forcing `WorkspaceDedicated`).
pub fn find_shared_slot_lib_root(rel_path: &str, libs: &[LakeLibSpec]) -> Option<String> {
    let norm = RelPath::parse(rel_path.trim_start_matches("./")).ok()?;
    let rel = norm.as_str();
    let without_ext = rel.strip_suffix(".lean")?;
    if rel == "lakefile.lean" {
        return None;
    }

    let mut best: Option<(usize, Option<String>)> = None;

    for lib in libs {
        let src_dir = lib.src_dir.trim().trim_matches('/');
        let rel_under_src = if src_dir.is_empty() || src_dir == "." {
            without_ext
        } else if let Some(rest) = without_ext
            .strip_prefix(src_dir)
            .and_then(|s| s.strip_prefix('/'))
        {
            rest
        } else {
            continue;
        };

        let mod_name = rel_under_src.replace('/', ".");
        if LeanModuleName::parse(&mod_name).is_err() {
            continue;
        }

        let effective_globs: Vec<String> = if lib.globs.is_empty() {
            if lib.roots.is_empty() {
                vec![format!("{}.*", lib.name)]
            } else {
                lib.roots.iter().map(|r| format!("{r}.*")).collect()
            }
        } else {
            lib.globs.clone()
        };

        for glob in &effective_globs {
            let (sub_root, glob_kind) = if let Some(r) = glob.strip_suffix(".+") {
                (r, 2u8) // Glob.submodules
            } else if let Some(r) = glob.strip_suffix(".*") {
                (r, 1u8) // Glob.andSubmodules
            } else {
                (glob.as_str(), 0u8) // Glob.one
            };

            if sub_root.is_empty() || LeanModuleName::parse(sub_root).is_err() {
                continue;
            }

            let matches = match glob_kind {
                2 => mod_name
                    .strip_prefix(sub_root)
                    .is_some_and(|rest| rest.starts_with('.')),
                1 => {
                    mod_name == sub_root
                        || mod_name
                            .strip_prefix(sub_root)
                            .is_some_and(|rest| rest.starts_with('.'))
                }
                _ => mod_name == sub_root,
            };
            if !matches {
                continue;
            }

            let root_stem = module_to_rel_stem(sub_root);
            let prefix = if src_dir.is_empty() || src_dir == "." {
                root_stem
            } else {
                format!("{src_dir}/{root_stem}")
            };

            if glob_kind == 0 {
                // Explicit `Glob.one` single-module match: if this is at least as specific as any
                // wildcard parent library, force `None` (WorkspaceDedicated) so we never place a
                // shared slot in an unrelated coarser library!
                let specificity = prefix.len().saturating_add(1);
                if best
                    .as_ref()
                    .is_none_or(|(best_len, _)| specificity >= *best_len)
                {
                    best = Some((specificity, None));
                }
                continue;
            }

            // Validate `<prefix>/__ls_slot_0.lean` is a valid writable relpath (not `.lake`/`.git`).
            if RelPath::parse_writable(&format!("{prefix}/__ls_slot_0.lean")).is_err() {
                continue;
            }

            let specificity = prefix.len();
            if best.as_ref().is_none_or(|(best_len, best_pfx)| {
                specificity > *best_len
                    || (specificity == *best_len
                        && best_pfx.as_ref().is_some_and(|bp| prefix < *bp))
            }) {
                best = Some((specificity, Some(prefix)));
            }
        }
    }

    best.and_then(|(_, pfx)| pfx)
}

/// Convert a relative `.lean` file path to a Lean module name using `src_dirs`.
pub fn relpath_to_module(rel_path: &str, src_dirs: &[String]) -> Option<String> {
    let norm = RelPath::parse(rel_path.trim_start_matches("./")).ok()?;
    let without_ext = norm.as_str().strip_suffix(".lean")?;

    let mut non_empty: Vec<&str> = src_dirs
        .iter()
        .map(String::as_str)
        .filter(|d| !d.is_empty())
        .collect();
    non_empty.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));

    for dir in non_empty {
        if let Some(stripped) = without_ext
            .strip_prefix(dir)
            .and_then(|s| s.strip_prefix('/'))
        {
            let cand = stripped.replace('/', ".");
            if LeanModuleName::parse(&cand).is_ok() {
                return Some(cand);
            }
        }
    }

    if src_dirs.is_empty() || src_dirs.iter().any(String::is_empty) {
        let cand = without_ext.replace('/', ".");
        if LeanModuleName::parse(&cand).is_ok() {
            return Some(cand);
        }
    }
    None
}

/// Convert a Lean module name (`Foo.Bar.Baz`) into a relative path stem (`Foo/Bar/Baz`),
/// stripping Lean guillemet quotes (`«...»`) when present.
pub fn module_to_rel_stem(module: &str) -> String {
    if let Ok(parsed) = LeanModuleName::parse(module) {
        parsed.segments().join("/")
    } else {
        module.replace('.', "/")
    }
}

/// Compute transitive reverse-import closure in deterministic Kahn topological order
/// (dependencies appear before dependents).
pub fn compute_reverse_import_closure(
    module_imports: &BTreeMap<String, Vec<String>>,
    mod_to_file: &BTreeMap<String, String>,
    changed: &[String],
    src_dirs: &[String],
) -> ReverseClosure {
    let mut rev_deps: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for (module, imps) in module_imports {
        for imp in imps {
            rev_deps
                .entry(imp.as_str())
                .or_default()
                .insert(module.as_str());
        }
    }

    let (mut changed_set, mut explicit_files) = (BTreeSet::new(), BTreeMap::new());
    for item in changed {
        if item.ends_with(".lean") {
            if let Ok(norm) = RelPath::parse(item.trim_start_matches("./"))
                && let Some(m) = relpath_to_module(norm.as_str(), src_dirs)
            {
                explicit_files.insert(m.clone(), norm.into_inner());
                changed_set.insert(m);
            }
        } else if LeanModuleName::parse(item).is_ok() {
            changed_set.insert(item.clone());
        }
    }

    let changed_modules: Vec<String> = changed_set.iter().cloned().collect();
    let mut affected_set = changed_set;
    let mut queue: VecDeque<String> = affected_set.iter().cloned().collect();
    while let Some(cur) = queue.pop_front() {
        if let Some(dependents) = rev_deps.get(cur.as_str()) {
            for &dep in dependents {
                if affected_set.insert(dep.to_owned()) {
                    queue.push_back(dep.to_owned());
                }
            }
        }
    }

    let mut in_deg: BTreeMap<String, usize> =
        affected_set.iter().map(|m| (m.clone(), 0usize)).collect();
    let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for m in &affected_set {
        if let Some(imps) = module_imports.get(m) {
            let mut uniq = BTreeSet::new();
            for imp in imps {
                if imp != m && affected_set.contains(imp) && uniq.insert(imp.as_str()) {
                    adj.entry(imp.clone()).or_default().insert(m.clone());
                    *in_deg.entry(m.clone()).or_insert(0) += 1;
                }
            }
        }
    }

    let mut ready: BTreeSet<String> = in_deg
        .iter()
        .filter(|&(_, &d)| d == 0)
        .map(|(m, _)| m.clone())
        .collect();
    let mut affected_modules = Vec::with_capacity(affected_set.len());
    while let Some(u) = ready.pop_first() {
        affected_modules.push(u.clone());
        if let Some(neighbors) = adj.get(&u) {
            for v in neighbors {
                if let Some(d) = in_deg.get_mut(v) {
                    *d = d.saturating_sub(1);
                    if *d == 0 {
                        ready.insert(v.clone());
                    }
                }
            }
        }
    }

    if affected_modules.len() < affected_set.len() {
        let placed: BTreeSet<String> = affected_modules.iter().cloned().collect();
        for m in &affected_set {
            if !placed.contains(m) {
                affected_modules.push(m.clone());
            }
        }
    }

    let mut seen_files = BTreeSet::new();
    let mut affected_files = Vec::new();
    for m in &affected_modules {
        if let Some(file) = mod_to_file.get(m).or_else(|| explicit_files.get(m))
            && seen_files.insert(file.as_str())
        {
            affected_files.push(file.clone());
        }
    }

    ReverseClosure {
        changed_modules,
        affected_modules,
        affected_files,
    }
}

/// Generate all relative artifact paths under `.lake/build/` for `module`.
pub fn artifact_relpaths_for_module(module: &str) -> Vec<String> {
    let stem = module_to_rel_stem(module);
    let mut out = Vec::with_capacity(LIB_ARTIFACT_SUFFIXES.len() * 2 + IR_ARTIFACT_SUFFIXES.len());
    for suf in LIB_ARTIFACT_SUFFIXES {
        out.push(format!(".lake/build/lib/lean/{stem}{suf}"));
    }
    for suf in LIB_ARTIFACT_SUFFIXES {
        out.push(format!(".lake/build/lib/{stem}{suf}"));
    }
    for suf in IR_ARTIFACT_SUFFIXES {
        out.push(format!(".lake/build/ir/{stem}{suf}"));
    }
    out
}
