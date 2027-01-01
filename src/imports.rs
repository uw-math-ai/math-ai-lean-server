//! Lean 4 import header parsing, `lakefile` library/srcDir discovery, reverse-import closure,
//! build artifact paths, and `SharedHeaderSlot` worker routing.

use crate::lean::{ApiError, LeanModuleName, RelPath, Sha256Hex, sha256_hex};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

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

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LakeLibSpec {
    pub name: String,
    pub src_dir: String,
    pub roots: Vec<String>,
    pub globs: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedLeanHeader {
    pub imports: Vec<String>,
    pub normalized_lines: Vec<String>,
    pub has_malformed_import: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReverseClosure {
    pub changed_modules: Vec<String>,
    pub affected_modules: Vec<String>,
    pub affected_files: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum WorkerRoute {
    SharedHeaderSlot {
        layer_id: String,
        lib_root: String,
        header_sha256: Sha256Hex,
    },
    WorkspaceDedicated {
        workspace_id: String,
    },
}

fn strip_lean_comments(src: &str, strip_strings: bool) -> String {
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

/// Parse Lean file header (`module`, `prelude`, `import` lines), stopping at the first body token.
pub fn parse_lean_header(src: &str) -> ParsedLeanHeader {
    let stripped = strip_lean_comments(src, true);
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

pub fn extract_lean_imports(src: &str) -> Vec<String> {
    parse_lean_header(src).imports
}

pub fn extract_import_header_sha256(src: &str) -> Sha256Hex {
    sha256_hex(
        parse_lean_header(src)
            .normalized_lines
            .join("\n")
            .as_bytes(),
    )
}

fn normalize_src_dir(raw: &str) -> Option<String> {
    let trimmed = raw.trim().trim_start_matches("./").trim_end_matches('/');
    if trimmed.is_empty() || trimmed == "." {
        Some(String::new())
    } else {
        RelPath::parse(trimmed).ok().map(RelPath::into_inner)
    }
}

fn finalize_lake_lib(
    name: String,
    src_dir: Option<String>,
    default_src_dir: &str,
    mut roots: Vec<String>,
    mut globs: Vec<String>,
) -> Option<LakeLibSpec> {
    let clean = name.trim().trim_matches('«').trim_matches('»').to_owned();
    if clean.is_empty() {
        return None;
    }
    if roots.is_empty() {
        roots.push(clean.clone());
    }
    if globs.is_empty() {
        globs = roots.iter().map(|r| format!("{r}.*")).collect();
    }
    Some(LakeLibSpec {
        name: clean,
        src_dir: src_dir.unwrap_or_else(|| default_src_dir.to_owned()),
        roots,
        globs,
    })
}

fn parse_lakefile_toml_libs(raw: &str) -> Vec<LakeLibSpec> {
    let Ok(val) = toml::from_str::<toml::Value>(raw) else {
        return Vec::new();
    };
    let default_src_dir = val
        .get("srcDir")
        .and_then(toml::Value::as_str)
        .and_then(normalize_src_dir)
        .unwrap_or_default();
    let Some(arr) = val.get("lean_lib").and_then(toml::Value::as_array) else {
        return Vec::new();
    };
    let mut libs = Vec::new();
    for item in arr {
        let Some(tbl) = item.as_table() else {
            continue;
        };
        let Some(name) = tbl.get("name").and_then(toml::Value::as_str) else {
            continue;
        };
        let src_dir = tbl
            .get("srcDir")
            .and_then(toml::Value::as_str)
            .and_then(normalize_src_dir);
        let str_list = |k: &str| {
            tbl.get(k)
                .and_then(toml::Value::as_array)
                .map(|a| {
                    a.iter()
                        .filter_map(toml::Value::as_str)
                        .map(ToOwned::to_owned)
                        .collect()
                })
                .unwrap_or_default()
        };
        if let Some(spec) = finalize_lake_lib(
            name.to_owned(),
            src_dir,
            &default_src_dir,
            str_list("roots"),
            str_list("globs"),
        ) {
            libs.push(spec);
        }
    }
    libs
}

fn extract_quoted(after_op: &str) -> Option<String> {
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

fn parse_lean_ident_token(raw: &str) -> Option<String> {
    let s = raw.trim().trim_start_matches('`');
    let (mut out, mut in_guil) = (String::new(), false);
    for ch in s.chars() {
        if in_guil {
            out.push(ch);
            in_guil = ch != '»';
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
        if before_ok && let Some(rest) = after.trim_start().strip_prefix(":=") {
            return Some(after_start + (after.len() - rest.len()));
        }
        offset = after_start;
    }
    None
}

fn parse_lean_bracket_items(block: &str, field: &str) -> Option<Vec<String>> {
    let after = block[find_field_assign(block, field)?..].trim_start();
    let rest = &after[after.find('[')? + 1..];
    let inside = &rest[..rest.find(']')?];
    Some(
        inside
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(ToOwned::to_owned)
            .collect(),
    )
}

fn parse_lakefile_lean_libs(lean: &str) -> Vec<LakeLibSpec> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Kind {
        Other,
        Package,
        LeanLib,
    }
    let stripped = strip_lean_comments(lean, false);
    let mut sections: Vec<(Kind, String, String)> = Vec::new();
    let (mut kind, mut name, mut body) = (Kind::Other, String::new(), String::new());

    for raw in stripped.lines() {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        if !raw.starts_with([' ', '\t']) {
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
                sections.push((kind, std::mem::take(&mut name), std::mem::take(&mut body)));
                kind = Kind::Package;
                body.push_str(after);
                body.push('\n');
                continue;
            }
            if let Some(after) = rest
                .strip_prefix("lean_lib")
                .filter(|s| s.starts_with(char::is_whitespace))
            {
                sections.push((kind, std::mem::take(&mut name), std::mem::take(&mut body)));
                let after = after.trim_start();
                kind = Kind::LeanLib;
                name = parse_lean_ident_token(after).unwrap_or_default();
                body.push_str(after);
                body.push('\n');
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
                sections.push((kind, std::mem::take(&mut name), std::mem::take(&mut body)));
                kind = Kind::Other;
                continue;
            }
        }
        body.push_str(raw);
        body.push('\n');
    }
    sections.push((kind, name, body));

    let default_src_dir = sections
        .iter()
        .find_map(|(k, _, b)| {
            (*k == Kind::Package)
                .then(|| find_field_assign(b, "srcDir"))
                .flatten()
                .and_then(|pos| extract_quoted(&b[pos..]))
                .and_then(|v| normalize_src_dir(&v))
        })
        .unwrap_or_default();

    let mut libs = Vec::new();
    for (k, n, b) in sections {
        if k != Kind::LeanLib || n.is_empty() {
            continue;
        }
        let src_dir = find_field_assign(&b, "srcDir")
            .and_then(|pos| extract_quoted(&b[pos..]))
            .and_then(|v| normalize_src_dir(&v));
        let roots = parse_lean_bracket_items(&b, "roots")
            .unwrap_or_default()
            .into_iter()
            .filter_map(|it| extract_quoted(&it).or_else(|| parse_lean_ident_token(&it)))
            .collect();
        let globs = parse_lean_bracket_items(&b, "globs")
            .unwrap_or_default()
            .into_iter()
            .filter_map(|it| {
                let s = it.trim_start_matches("Glob.").trim_start_matches('.');
                if let Some(r) = s.strip_prefix("andSubmodules") {
                    parse_lean_ident_token(r).map(|id| format!("{id}.*"))
                } else if let Some(r) = s.strip_prefix("submodules") {
                    parse_lean_ident_token(r).map(|id| format!("{id}.+"))
                } else if let Some(r) = s.strip_prefix("one") {
                    parse_lean_ident_token(r)
                } else {
                    extract_quoted(s).or_else(|| parse_lean_ident_token(s))
                }
            })
            .collect();
        if let Some(spec) = finalize_lake_lib(n, src_dir, &default_src_dir, roots, globs) {
            libs.push(spec);
        }
    }
    libs
}

pub fn parse_lakefile_libs(raw: &str) -> Vec<LakeLibSpec> {
    let toml_libs = parse_lakefile_toml_libs(raw);
    if !toml_libs.is_empty() {
        toml_libs
    } else {
        parse_lakefile_lean_libs(raw)
    }
}

pub fn parse_lakefile_src_dirs(
    lakefile_toml: Option<&str>,
    lakefile_lean: Option<&str>,
) -> Vec<String> {
    let (mut dirs, mut seen) = (Vec::new(), BTreeSet::new());
    let mut push = |raw: &str| {
        if let Some(norm) = normalize_src_dir(raw)
            && seen.insert(norm.clone())
        {
            dirs.push(norm);
        }
    };
    if let Some(toml_raw) = lakefile_toml {
        if let Ok(val) = toml::from_str::<toml::Value>(toml_raw)
            && let Some(s) = val.get("srcDir").and_then(toml::Value::as_str)
        {
            push(s);
        }
        for lib in parse_lakefile_toml_libs(toml_raw) {
            if !lib.src_dir.is_empty() {
                push(&lib.src_dir);
            }
        }
    }
    if let Some(lean) = lakefile_lean {
        let stripped = strip_lean_comments(lean, false);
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
                && let Some(val) = extract_quoted(rest)
            {
                push(&val);
            }
            cursor = after;
        }
    }
    if seen.insert(String::new()) {
        dirs.push(String::new());
    }
    dirs
}

/// Match `rel_path` against `libs` and return a shared-slot lib prefix ONLY when `rel_path`
/// belongs to a submodule glob (`Foo.*` / `Foo.+`), rejecting explicit `Glob.one` libraries.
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
        let globs: Vec<String> = if lib.globs.is_empty() {
            if lib.roots.is_empty() {
                vec![format!("{}.*", lib.name)]
            } else {
                lib.roots.iter().map(|r| format!("{r}.*")).collect()
            }
        } else {
            lib.globs.clone()
        };
        for glob in &globs {
            let (sub_root, kind) = if let Some(r) = glob.strip_suffix(".+") {
                (r, 2u8)
            } else if let Some(r) = glob.strip_suffix(".*") {
                (r, 1u8)
            } else {
                (glob.as_str(), 0u8)
            };
            if sub_root.is_empty() || LeanModuleName::parse(sub_root).is_err() {
                continue;
            }
            let matches = match kind {
                2 => mod_name
                    .strip_prefix(sub_root)
                    .is_some_and(|r| r.starts_with('.')),
                1 => {
                    mod_name == sub_root
                        || mod_name
                            .strip_prefix(sub_root)
                            .is_some_and(|r| r.starts_with('.'))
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
            if kind == 0 {
                let spec = prefix.len().saturating_add(1);
                if best.as_ref().is_none_or(|(len, _)| spec >= *len) {
                    best = Some((spec, None));
                }
                continue;
            }
            if RelPath::parse_writable(&format!("{prefix}/__ls_slot_0.lean")).is_err() {
                continue;
            }
            let spec = prefix.len();
            if best.as_ref().is_none_or(|(len, pfx)| {
                spec > *len || (spec == *len && pfx.as_ref().is_some_and(|bp| prefix < *bp))
            }) {
                best = Some((spec, Some(prefix)));
            }
        }
    }
    best.and_then(|(_, p)| p)
}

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

pub fn module_to_rel_stem(module: &str) -> String {
    LeanModuleName::parse(module)
        .map(|p| p.segments().join("/"))
        .unwrap_or_else(|_| module.replace('.', "/"))
}

pub fn compute_reverse_import_closure(
    module_imports: &BTreeMap<String, Vec<String>>,
    mod_to_file: &BTreeMap<String, String>,
    changed: &[String],
    src_dirs: &[String],
) -> ReverseClosure {
    let mut rev_deps: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for (m, imps) in module_imports {
        for imp in imps {
            rev_deps.entry(imp.as_str()).or_default().insert(m.as_str());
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
    let mut affected = changed_set;
    let mut queue: VecDeque<String> = affected.iter().cloned().collect();
    while let Some(cur) = queue.pop_front() {
        if let Some(deps) = rev_deps.get(cur.as_str()) {
            for &dep in deps {
                if affected.insert(dep.to_owned()) {
                    queue.push_back(dep.to_owned());
                }
            }
        }
    }

    let mut in_deg: BTreeMap<String, usize> = affected.iter().map(|m| (m.clone(), 0)).collect();
    let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for m in &affected {
        if let Some(imps) = module_imports.get(m) {
            let mut uniq = BTreeSet::new();
            for imp in imps {
                if imp != m && affected.contains(imp) && uniq.insert(imp.as_str()) {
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
    let mut affected_modules = Vec::with_capacity(affected.len());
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
    if affected_modules.len() < affected.len() {
        let placed: BTreeSet<String> = affected_modules.iter().cloned().collect();
        for m in &affected {
            if !placed.contains(m) {
                affected_modules.push(m.clone());
            }
        }
    }
    let mut seen_files = BTreeSet::new();
    let mut affected_files = Vec::new();
    for m in &affected_modules {
        if let Some(f) = mod_to_file.get(m).or_else(|| explicit_files.get(m))
            && seen_files.insert(f.as_str())
        {
            affected_files.push(f.clone());
        }
    }
    ReverseClosure {
        changed_modules,
        affected_modules,
        affected_files,
    }
}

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

// Note [Shared slot routing safety guard]
//
// Running a workspace check on a shared layer slot (`SharedHeaderSlot`) avoids
// spawning a dedicated per-workspace `lake serve` (see Note [Shared header routing]),
// but is only sound when the file's entire import environment comes unmodified from
// the immutable base layer. Any of the following forces `WorkspaceDedicated`:
//   - a transitive import is locally modified or locally built in the workspace
//   - a transitive local import lacks a prebuilt `.olean` in the base layer
//   - the workspace overrides `lakefile.*` / `lean-toolchain` / `lake-manifest.json`
//   - the import header is malformed or `dependency_build_mode != "never"`
//   - the file does not sit under a recognized Lake library root
#[allow(clippy::too_many_arguments)]
pub fn route_check_guarded(
    workspace_id: &str,
    layer_id: &str,
    shared_slot_lib_root: Option<&str>,
    header_sha256: Sha256Hex,
    transitive_imports: &BTreeSet<String>,
    ws_local_modified_or_built_modules: &BTreeSet<String>,
    has_lakefile_override: bool,
    dependency_build_mode: &str,
    has_malformed_import: bool,
    all_local_deps_have_base_olean: bool,
) -> WorkerRoute {
    let can_share = shared_slot_lib_root
        .filter(|lib_root| !lib_root.is_empty())
        .is_some()
        && !layer_id.is_empty()
        && dependency_build_mode == "never"
        && !has_malformed_import
        && all_local_deps_have_base_olean
        && !has_lakefile_override
        && transitive_imports.is_disjoint(ws_local_modified_or_built_modules);

    if can_share && let Some(lib_root) = shared_slot_lib_root {
        WorkerRoute::SharedHeaderSlot {
            layer_id: layer_id.to_owned(),
            lib_root: lib_root.to_owned(),
            header_sha256,
        }
    } else {
        WorkerRoute::WorkspaceDedicated {
            workspace_id: workspace_id.to_owned(),
        }
    }
}

pub fn is_lakefile_or_toolchain_path(rel_path: &str) -> bool {
    matches!(
        rel_path.trim_start_matches("./"),
        "lakefile.lean" | "lakefile.toml" | "lean-toolchain" | "lake-manifest.json"
    )
}

pub fn select_invalidated_open_docs_with_own_module(
    open_docs: &BTreeMap<String, (Option<String>, BTreeSet<String>)>,
    changed_modules: &BTreeSet<String>,
) -> BTreeSet<String> {
    if changed_modules.is_empty() {
        return BTreeSet::new();
    }
    open_docs
        .iter()
        .filter(|(_, (own, deps))| {
            own.as_deref().is_some_and(|m| changed_modules.contains(m))
                || !deps.is_disjoint(changed_modules)
        })
        .map(|(rel, _)| rel.clone())
        .collect()
}

pub fn shared_slot_relpath(lib_root: &str, slot_idx: usize) -> Result<RelPath, ApiError> {
    let trimmed = lib_root.trim();
    if trimmed.is_empty() {
        return Err(ApiError::bad_request(
            "invalid_lib_root",
            "lib_root must not be empty",
        ));
    }
    let filename = format!("__ls_slot_{slot_idx}.lean");
    let candidate = if trimmed == "." {
        filename
    } else {
        format!("{trimmed}/{filename}")
    };
    RelPath::parse_writable(&candidate)
}
