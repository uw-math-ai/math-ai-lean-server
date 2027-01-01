//! Definition location classification and bounded, LRU-cached source file previewing.

use lean_kernel::imports::{parse_lakefile_src_dirs, relpath_to_module};
use std::collections::{HashMap, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex as StdMutex, OnceLock};

pub(super) const MAX_PREVIEW_LINES: usize = 40;
const MAX_PREVIEW_FILE_BYTES: u64 = 2 * 1024 * 1024;
const MAX_PREVIEW_LINE_CHARS: usize = 512;
const MAX_PREVIEW_TOTAL_BYTES: usize = 16 * 1024;
const PREVIEW_CACHE_MAX_ENTRIES: usize = 128;

fn read_root_package_name(root_dir: &Path) -> Option<String> {
    let toml = fs::read_to_string(root_dir.join("lakefile.toml")).ok()?;
    for line in toml.lines().map(str::trim) {
        if let Some((k, v)) = line.split_once('=')
            && k.trim() == "name"
        {
            let trimmed = v
                .trim()
                .trim_matches('"')
                .trim_matches('\'')
                .trim_matches(['«', '»']);
            if !trimmed.is_empty() {
                return Some(trimmed.to_owned());
            }
        }
    }
    None
}

fn lean_file_to_module(project_root: &Path, rel_posix: &str) -> Option<String> {
    let toml = fs::read_to_string(project_root.join("lakefile.toml")).ok();
    let lean = fs::read_to_string(project_root.join("lakefile.lean")).ok();
    let src_dirs = parse_lakefile_src_dirs(toml.as_deref(), lean.as_deref());
    relpath_to_module(rel_posix, &src_dirs)
}

fn toolchain_module_name(rel_posix: &str) -> Option<String> {
    let stem = rel_posix.strip_suffix(".lean")?;
    let trimmed = stem
        .strip_prefix("src/lean/")
        .or_else(|| stem.strip_prefix("lib/lean/src/"))
        .or_else(|| stem.strip_prefix("lib/lean/"))
        .unwrap_or(stem);
    (!trimmed.is_empty()).then(|| trimmed.replace('/', "."))
}

pub(super) fn classify_resolved_location(
    resolved: &Path,
    package_root: &Path,
    packages_dirs: &[PathBuf],
    toolchain_dir: Option<&Path>,
    base_root: Option<&Path>,
) -> (String, Option<String>, String) {
    for pkgs_dir in packages_dirs {
        if let Ok(sub) = resolved.strip_prefix(pkgs_dir) {
            let mut comps = sub.components();
            if let Some(first) = comps.next() {
                let pkg_name = first.as_os_str().to_string_lossy().into_owned();
                let inner: PathBuf = comps.collect();
                let inner_rel = inner.to_string_lossy().replace('\\', "/");
                if !inner_rel.is_empty() {
                    let mod_name = lean_file_to_module(&pkgs_dir.join(&pkg_name), &inner_rel);
                    return (pkg_name, mod_name, inner_rel);
                }
            }
        }
    }
    if let Some(tc) = toolchain_dir
        && let Ok(sub) = resolved.strip_prefix(tc)
    {
        let rel = sub.to_string_lossy().replace('\\', "/");
        let mod_name = toolchain_module_name(&rel);
        return ("lean4".to_owned(), mod_name, rel);
    }
    if let Ok(sub) = resolved.strip_prefix(package_root) {
        let rel = sub.to_string_lossy().replace('\\', "/");
        let pkg = read_root_package_name(package_root).unwrap_or_else(|| "workspace".to_owned());
        let mod_name = lean_file_to_module(package_root, &rel);
        return (pkg, mod_name, rel);
    }
    if let Some(br) = base_root
        && let Ok(sub) = resolved.strip_prefix(br)
    {
        let rel = sub.to_string_lossy().replace('\\', "/");
        let pkg = read_root_package_name(br).unwrap_or_else(|| "workspace".to_owned());
        let mod_name = lean_file_to_module(br, &rel);
        return (pkg, mod_name, rel);
    }
    (
        "workspace".to_owned(),
        None,
        resolved
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default(),
    )
}

#[derive(Default)]
struct PreviewLru {
    order: VecDeque<(PathBuf, u64, u64)>,
    entries: HashMap<(PathBuf, u64, u64), Arc<Vec<String>>>,
}

fn preview_cache() -> &'static StdMutex<PreviewLru> {
    static CACHE: OnceLock<StdMutex<PreviewLru>> = OnceLock::new();
    CACHE.get_or_init(|| StdMutex::new(PreviewLru::default()))
}

fn truncate_chars(s: &str, max_chars: usize) -> String {
    let mut out = String::new();
    for (idx, ch) in s.chars().enumerate() {
        if idx >= max_chars {
            break;
        }
        out.push(ch);
    }
    out
}

/// Bounded source preview reader: skips files `> 2 MiB`, truncates each line `<= 512` chars,
/// caps total output `<= 16 KiB`, returns `(preview_start_line, preview_text)`.
pub fn read_bounded_preview(path: &Path, target_line: u32, preview_lines: usize) -> (u32, String) {
    let start_line = target_line.saturating_sub(2).max(1);
    if preview_lines == 0 {
        return (start_line, String::new());
    }
    let Ok(meta) = fs::metadata(path) else {
        return (start_line, String::new());
    };
    if meta.len() > MAX_PREVIEW_FILE_BYTES {
        return (start_line, String::new());
    }
    let mtime_ns = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(0);
    let key = (path.to_path_buf(), mtime_ns, meta.len());

    let lines_arc = {
        let mut cache = preview_cache().lock().unwrap_or_else(|e| e.into_inner());
        if let Some(hit) = cache.entries.get(&key).cloned() {
            cache.order.retain(|k| k != &key);
            cache.order.push_back(key.clone());
            hit
        } else {
            drop(cache);
            let Ok(text) = fs::read_to_string(path) else {
                return (start_line, String::new());
            };
            let lines = Arc::new(text.lines().map(ToOwned::to_owned).collect::<Vec<_>>());
            let mut cache = preview_cache().lock().unwrap_or_else(|e| e.into_inner());
            cache.entries.insert(key.clone(), Arc::clone(&lines));
            cache.order.retain(|k| k != &key);
            cache.order.push_back(key);
            while cache.entries.len() > PREVIEW_CACHE_MAX_ENTRIES {
                if let Some(old) = cache.order.pop_front() {
                    cache.entries.remove(&old);
                }
            }
            lines
        }
    };

    if lines_arc.is_empty() {
        return (1, String::new());
    }
    let clamped_target = (target_line as usize).clamp(1, lines_arc.len()) as u32;
    let eff_start = clamped_target.saturating_sub(2).max(1);
    let start_idx = (eff_start - 1) as usize;
    let end_idx = (start_idx + preview_lines).min(lines_arc.len());

    let mut out = String::new();
    for (offset, raw_line) in lines_arc[start_idx..end_idx].iter().enumerate() {
        let truncated = truncate_chars(raw_line, MAX_PREVIEW_LINE_CHARS);
        let sep_len = usize::from(offset > 0);
        if out.len() + sep_len + truncated.len() > MAX_PREVIEW_TOTAL_BYTES {
            let budget = MAX_PREVIEW_TOTAL_BYTES.saturating_sub(out.len() + sep_len);
            if budget > 0 {
                if offset > 0 {
                    out.push('\n');
                }
                let mut end_b = budget.min(truncated.len());
                while end_b > 0 && !truncated.is_char_boundary(end_b) {
                    end_b -= 1;
                }
                out.push_str(&truncated[..end_b]);
            }
            break;
        }
        if offset > 0 {
            out.push('\n');
        }
        out.push_str(&truncated);
    }
    (eff_start, out)
}
