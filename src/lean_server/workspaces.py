"""Workspace lifecycle, atomic sync, reverse-import invalidation, builds, and axioms."""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field
import inspect
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import threading
import time
from typing import Any, Callable, Mapping, Sequence

from .lsp import WATCHED_FILE_CHANGED, WATCHED_FILE_CREATED, WATCHED_FILE_DELETED
from .models import (
    ApiError, ProjectSpec, ValidationError, sha256_bytes,
    validate_identifier, validate_lean_decl, validate_lean_module, validate_relpath,
)
from .projects import materialize_workspace_from_project
from .sandbox import Sandbox

_IMPORT_LINE_RE = re.compile(
    r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?"
    r"([A-Za-z_][A-Za-z0-9_'.]*(?:[ \t]+[A-Za-z_][A-Za-z0-9_'.]*)*)",
    re.MULTILINE,
)
_MOD_TOKEN_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$")
_STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
_AXIOMS_PREFIX = "AXIOMS_JSON:"
_LIB_SUFFIXES = (
    ".olean", ".olean.private", ".olean.server", ".olean.hash",
    ".ilean", ".ilean.hash", ".trace", ".ltar", ".export", ".setup.json",
)
_IR_SUFFIXES = (".c", ".c.hash", ".c.trace", ".o", ".o.hash", ".o.trace", ".bc", ".setup.json", ".setup.json.trace")


def _strip_lean_comments(text: str) -> str:
    """Strip Lean line comments, nested block comments, and string literals (keeping newlines)."""
    out: list[str] = []
    i, n, depth, in_line, in_str = 0, len(text), 0, False, False
    while i < n:
        ch, nxt = text[i], text[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            i += 1
        elif depth > 0:
            if ch == "/" and nxt == "-":
                depth, i = depth + 1, i + 2
            elif ch == "-" and nxt == "/":
                depth, i = depth - 1, i + 2
            else:
                out.append("\n") if ch == "\n" else None
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                out.append("\n") if nxt == "\n" else None
                i += 2
            elif ch == '"':
                in_str, i = False, i + 1
                out.append(" ")
            else:
                out.append("\n") if ch == "\n" else None
                i += 1
        elif (ch == "-" and nxt == "-") or (ch == "/" and nxt == "-"):
            in_line, depth, i = (ch == "-"), (1 if ch == "/" else 0), i + 2
        elif ch == '"':
            in_str, i = True, i + 1
            out.append(" ")
        else:
            out.append(ch)
            i += 1
    return "".join(out)

def extract_lean_imports(text: str) -> list[str]:
    """Extract ordered, deduplicated Lean module imports after stripping comments/strings."""
    seen: set[str] = set()
    return [tok for m in _IMPORT_LINE_RE.finditer(_strip_lean_comments(text)) for tok in m.group(1).split() if _MOD_TOKEN_RE.fullmatch(tok) and not (tok in seen or seen.add(tok))]

def _relpath_to_module(rel_path: str) -> str | None:
    if not rel_path.endswith(".lean"):
        return None
    mod = rel_path[:-5].replace("/", ".")
    return mod if _MOD_TOKEN_RE.fullmatch(mod) else None


def compute_reverse_import_closure(workspace_dir: Path, changed_files: Sequence[str]) -> dict[str, Any]:
    """Compute modules and files transitively importing any of `changed_files`."""
    root = Path(workspace_dir)
    mod_to_file: dict[str, str] = {}
    rev_deps: dict[str, set[str]] = {}
    if root.is_dir():
        for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
            cur = Path(dirpath)
            rel_dir = "" if cur == root else cur.relative_to(root).as_posix()
            dirnames[:] = sorted(d for d in dirnames if not (cur / d).is_symlink() and not (not rel_dir and d in (".lake", ".git")))
            for fname in sorted(filenames):
                if not fname.endswith(".lean") or (cur / fname).is_symlink():
                    continue
                rel = f"{rel_dir}/{fname}" if rel_dir else fname
                mod = _relpath_to_module(rel)
                if not mod:
                    continue
                mod_to_file[mod] = rel
                try:
                    for imp in extract_lean_imports((cur / fname).read_text(encoding="utf-8", errors="replace")):
                        rev_deps.setdefault(imp, set()).add(mod)
                except OSError:
                    continue

    changed_set: set[str] = set()
    explicit_files: dict[str, str] = {}
    for item in changed_files:
        if item.endswith(".lean"):
            norm = validate_relpath(item)
            mod = _relpath_to_module(norm)
            if mod:
                changed_set.add(mod)
                explicit_files[mod] = norm
        else:
            changed_set.add(validate_lean_module(item))

    changed_modules = sorted(changed_set)
    visited, queue = set(changed_modules), deque(changed_modules)
    while queue:
        for dep in rev_deps.get(queue.popleft(), ()):
            if dep not in visited:
                visited.add(dep)
                queue.append(dep)
    affected_modules = sorted(visited)
    affected_files = sorted(mod_to_file.get(m) or explicit_files[m] for m in affected_modules if m in mod_to_file or m in explicit_files)
    return {"changed_modules": changed_modules, "affected_modules": affected_modules, "affected_files": affected_files}


def _lean_name_expr(name: str) -> str:
    expr = "Name.anonymous"
    for part in name.split("."):
        expr = f"(Name.str {expr} {json.dumps(part)})"
    return expr

def render_axioms_driver(module: str, declarations: Sequence[str]) -> str:
    """Render a Lean 4.37-safe driver script inspecting kernel axioms for `declarations`."""
    mod = validate_lean_module(module)
    if not declarations:
        raise ValidationError("declarations must be non-empty")
    decl_items = ", ".join(f"({json.dumps(d)}, {_lean_name_expr(validate_lean_decl(d))})" for d in declarations)
    return (
        "import Lean\nopen Lean\nprivate def runAxiomsCheck : IO Unit := do\n"
        "  initSearchPath (← findSysroot)\n"
        f"  let modName : Name := {_lean_name_expr(mod)}\n"
        "  let env ← Lean.importModules #[{ module := modName }] {} 0 (loadExts := false)\n"
        f"  let decls : Array (String × Name) := #[{decl_items}]\n"
        "  let mut entries : List (String × Json) := []\n"
        "  for (declStr, decl) in decls do\n"
        "    if !env.contains decl then\n"
        '      entries := entries ++ [(declStr, Json.mkObj [("ok", Json.bool false), ("error", Json.str s!"unknown declaration: {declStr}")])]\n'
        "    else\n"
        '      let coreCtx : Core.Context := { fileName := "<axioms>", fileMap := FileMap.ofString "" }\n'
        "      let coreState : Core.State := { env := env }\n"
        "      try\n"
        "        let (axioms, _) ← ((Lean.collectAxioms decl : CoreM (Array Name))).toIO coreCtx coreState\n"
        '        entries := entries ++ [(declStr, Json.mkObj [("ok", Json.bool true), ("axioms", Json.arr (Array.map (fun n => Json.str n.toString) axioms))])]\n'
        "      catch e =>\n"
        '        entries := entries ++ [(declStr, Json.mkObj [("ok", Json.bool false), ("error", Json.str (toString e))])]\n'
        f'  IO.println ("{_AXIOMS_PREFIX}" ++ (Json.mkObj entries).compress)\n'
        "#eval runAxiomsCheck\n"
    )

def _axiom_record(module: str, decl: str, *, ok: bool, axioms: Sequence[Any] = (), error: str | None = None) -> dict[str, Any]:
    ax = [str(a) for a in axioms]
    uses_sorry, nonstd = "sorryAx" in ax, [a for a in ax if a not in _STANDARD_AXIOMS and a != "sorryAx"]
    rec: dict[str, Any] = {"ok": ok, "module": module, "declaration": decl, "axioms": ax, "uses_sorry": uses_sorry, "nonstandard_axioms": nonstd, "clean": ok and not uses_sorry and not nonstd}
    if error is not None:
        rec["error"] = error
    return rec


def _parse_json_dict(raw: str) -> dict[str, Any] | None:
    try:
        parsed = json.loads(raw)
        return parsed if isinstance(parsed, dict) else None
    except json.JSONDecodeError:
        return None


def parse_axioms_output(stdout: str, requested: Sequence[str], *, module: str) -> dict[str, dict[str, Any]]:
    """Parse JSON axiom output emitted by `render_axioms_driver` into per-declaration records."""
    payload: dict[str, Any] | None = None
    fallback: dict[str, Any] | None = None
    for line in reversed(stdout.splitlines()):
        s = line.strip()
        if s.startswith(_AXIOMS_PREFIX):
            payload = _parse_json_dict(s[len(_AXIOMS_PREFIX) :])
            if payload is None:
                raise ApiError(500, "axioms_parse_error", "invalid JSON after axioms prefix")
            break
        if fallback is None and s.startswith("{") and s.endswith("}"):
            fallback = _parse_json_dict(s)
    payload = payload if payload is not None else fallback
    if payload is None:
        raise ApiError(500, "axioms_parse_error", "failed to locate JSON axiom report in Lean output", details={"stdout_tail": stdout[-500:]})
    out: dict[str, dict[str, Any]] = {}
    for decl in requested:
        entry = payload.get(decl)
        if entry is None:
            out[decl] = _axiom_record(module, decl, ok=False, error=f"declaration missing from axioms output: {decl}")
        elif isinstance(entry, list):
            out[decl] = _axiom_record(module, decl, ok=True, axioms=entry)
        elif isinstance(entry, dict) and entry.get("ok"):
            out[decl] = _axiom_record(module, decl, ok=True, axioms=entry.get("axioms", []))
        else:
            msg = str(entry.get("error", "unknown axioms error")) if isinstance(entry, dict) else str(entry)
            out[decl] = _axiom_record(module, decl, ok=False, error=msg)
    return out


def _purge_module_artifacts(workspace_dir: Path, rel_or_mod: str) -> list[str]:
    """Remove compiled `.olean`/`.ilean`/`.c`/`.setup.json` artifacts for a module."""
    stem = (Path(rel_or_mod).with_suffix("") if rel_or_mod.endswith(".lean") else Path(*rel_or_mod.split("."))).as_posix()
    build_dir = workspace_dir / ".lake" / "build"
    if not build_dir.is_dir():
        return []
    candidates = [
        *(base / f"{stem}{suf}" for base in (build_dir / "lib" / "lean", build_dir / "lib") for suf in _LIB_SUFFIXES),
        *(build_dir / "ir" / f"{stem}{suf}" for suf in _IR_SUFFIXES),
    ]
    purged: list[str] = []
    for path in candidates:
        if path.exists() or path.is_symlink():
            try:
                path.unlink()
                purged.append(path.relative_to(workspace_dir).as_posix())
            except OSError:
                pass
    return purged


def write_file_atomic(target: Path, data: bytes) -> None:
    """Atomically replace `target` with a fresh inode, breaking any hardlinks or symlinks."""
    target.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".sync-", dir=str(target.parent))
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(data)
        os.replace(tmp_path, target)
    except Exception:
        tmp_path.unlink(missing_ok=True)
        raise


def workspace_ro_paths(workspace_dir: Path, project: ProjectSpec) -> tuple[Path, ...]:
    pkgs = workspace_dir / ".lake" / "packages"
    resolved = pkgs.resolve() if pkgs.exists() else None
    return (project.path, resolved) if (resolved is not None and resolved != project.path) else (project.path,)

def _workspace_sandbox_run(ws_rec: WorkspaceRecord, sandbox: Sandbox, argv: Sequence[str], *, env: Mapping[str, str], timeout_s: float, timeout_code: str, stdin_bytes: bytes | None = None) -> tuple[int, str, str]:
    try:
        rc, out_b, err_b = sandbox.run(argv, cwd=ws_rec.path, toolchain_dir=ws_rec.project.toolchain_dir, rw_paths=[ws_rec.path], ro_paths=workspace_ro_paths(ws_rec.path, ws_rec.project), env=env, stdin_bytes=stdin_bytes, timeout=timeout_s)
    except subprocess.TimeoutExpired as exc:
        raise ApiError(504, timeout_code, f"{timeout_code} after {timeout_s:.1f}s", retryable=True) from exc
    return rc, out_b.decode("utf-8", errors="replace"), err_b.decode("utf-8", errors="replace")

def _lake_bin(project: ProjectSpec) -> str:
    cand = project.toolchain_dir / "bin" / "lake"
    return str(cand) if cand.is_file() else (shutil.which("lake") or "lake")


def _validate_build_target(target: str) -> str:
    if not isinstance(target, str) or not target or target.startswith("-"):
        raise ValidationError(f"invalid build target: {target!r}")
    if ":" in target:
        mod_part, facet_part = target.split(":", 1)
        validate_lean_module(mod_part)
        if not re.fullmatch(r"[A-Za-z0-9_.-]+", facet_part):
            raise ValidationError(f"invalid build target facet: {target!r}")
        return target
    return validate_lean_module(target)


def _invoke_axioms_override(runner: Callable[..., Any], ws_rec: WorkspaceRecord, mod: str, decls: list[str], driver: str, timeout_s: float) -> Any:
    try:
        params = list(inspect.signature(runner).parameters.values())
    except (TypeError, ValueError):
        return runner(ws_rec, mod, decls, driver, timeout_s)
    pos = [p for p in params if p.kind in (inspect.Parameter.POSITIONAL_ONLY, inspect.Parameter.POSITIONAL_OR_KEYWORD)]
    if any(p.kind == inspect.Parameter.VAR_POSITIONAL for p in params) or len(pos) >= 5:
        return runner(ws_rec, mod, decls, driver, timeout_s)
    return runner(ws_rec, mod, decls, timeout_s) if len(pos) == 4 else (runner(ws_rec, mod, decls) if len(pos) == 3 else runner(driver))


@dataclass
class WorkspaceRecord:
    """Mutable persistent workspace bound to a single base or promoted project."""

    workspace_id: str
    project: ProjectSpec
    path: Path
    fs_lock: threading.RLock = field(default_factory=threading.RLock)
    files: dict[str, str] = field(default_factory=dict)
    last_used_mono: float = field(default_factory=time.monotonic)
    reclaimed: bool = False


class WorkspaceManager:
    """Manages persistent workspace directories, atomic file sync, builds, and axioms."""

    def __init__(self, work_root: Path) -> None:
        self._lock = threading.RLock()
        self._root = Path(work_root) / "workspaces"
        self._root.mkdir(parents=True, exist_ok=True)
        self._records: dict[str, WorkspaceRecord] = {}

    def get(self, ws_id: str) -> WorkspaceRecord:
        with self._lock:
            rec = self._records.get(ws_id)
            if rec is None or rec.reclaimed:
                raise ApiError(404, "unknown_workspace", f"unknown workspace: {ws_id}")
            return rec

    def list_active(self) -> list[WorkspaceRecord]:
        with self._lock:
            return [r for r in self._records.values() if not r.reclaimed]

    def count(self) -> int:
        return len(self.list_active())

    def delete(self, ws_id: str) -> WorkspaceRecord | None:
        with self._lock:
            rec = self._records.pop(ws_id, None)
            if rec is None:
                return None
            rec.reclaimed = True
        with rec.fs_lock:
            shutil.rmtree(rec.path, ignore_errors=True)
        return rec

    def collect_expired(self, ttl_s: float) -> list[str]:
        now = time.monotonic()
        return [r.workspace_id for r in self.list_active() if (now - r.last_used_mono) > ttl_s]

    def sync(
        self, ws_id: str, project: ProjectSpec, files: Mapping[str, str], *,
        deleted_files: Sequence[str] = (), full: bool = True,
        on_file_events: Callable[[WorkspaceRecord, list[tuple[str, int]]], None] | None = None,
    ) -> dict[str, Any]:
        """Synchronize UTF-8 files into a workspace, purging ghost artifacts on deletion."""
        ws_id = validate_identifier(ws_id, "workspace_id")
        if not isinstance(files, Mapping):
            raise ValidationError("files must be a mapping of relative path -> UTF-8 string")
        norm_files = {validate_relpath(k): v for k, v in files.items()}
        for rel, content in norm_files.items():
            if not isinstance(content, str):
                raise ValidationError(f"file content must be a UTF-8 string for {rel!r}")
        norm_deleted = [validate_relpath(p) for p in deleted_files]
        if set(norm_files) & set(norm_deleted):
            raise ValidationError(f"paths cannot appear in both files and deleted_files: {sorted(set(norm_files) & set(norm_deleted))}")

        with self._lock:
            rec = self._records.get(ws_id)
            if rec is not None and not rec.reclaimed:
                if rec.project.name != project.name:
                    raise ApiError(409, "workspace_project_mismatch", f"workspace {ws_id!r} belongs to project {rec.project.name!r}, not {project.name!r}")
            else:
                ws_dir = self._root / ws_id
                shutil.rmtree(ws_dir, ignore_errors=True)
                materialize_workspace_from_project(project, ws_dir, seed_sources=True)
                rec = WorkspaceRecord(workspace_id=ws_id, project=project, path=ws_dir)
                self._records[ws_id] = rec

        created, updated, unchanged, deleted, purged, events = [], [], [], [], [], []
        with rec.fs_lock:
            if rec.reclaimed:
                raise ApiError(409, "workspace_reclaimed", f"workspace was reclaimed: {ws_id}")
            to_delete = set(norm_deleted)
            if full:
                to_delete |= set(rec.files) - set(norm_files)
                for p in rec.path.rglob("*.lean"):
                    rel_p = p.relative_to(rec.path).as_posix()
                    if not rel_p.startswith((".lake/", ".git/")) and rel_p not in norm_files:
                        to_delete.add(rel_p)
            for rel in sorted(norm_files):
                data = norm_files[rel].encode("utf-8")
                digest, target = sha256_bytes(data), rec.path / rel
                existed = target.exists() or target.is_symlink()
                if rec.files.get(rel) == digest and target.is_file() and not target.is_symlink():
                    unchanged.append(rel)
                    continue
                write_file_atomic(target, data)
                rec.files[rel] = digest
                (updated if existed else created).append(rel)
                events.append((rel, WATCHED_FILE_CHANGED if existed else WATCHED_FILE_CREATED))
            for rel in sorted(to_delete):
                target, removed = rec.path / rel, False
                if target.exists() or target.is_symlink():
                    shutil.rmtree(target) if (target.is_dir() and not target.is_symlink()) else target.unlink()
                    removed = True
                if removed or (rec.files.pop(rel, None) is not None):
                    deleted.append(rel)
                    events.append((rel, WATCHED_FILE_DELETED))
                if rel.endswith(".lean"):
                    purged.extend(_purge_module_artifacts(rec.path, rel))
            rec.last_used_mono = time.monotonic()
        if on_file_events is not None and events:
            on_file_events(rec, events)
        return {
            "ok": True, "workspace_id": rec.workspace_id, "project": rec.project.name, "toolchain": rec.project.toolchain,
            "created": created, "updated": updated, "unchanged": unchanged, "deleted": deleted,
            "purged_artifacts": sorted(set(purged)), "file_count": len(rec.files),
        }

    def build(
        self, ws_rec: WorkspaceRecord, *, targets: Sequence[str] = (), old: bool = True,
        timeout_s: float = 600.0, invalidate_dependents_of: Sequence[str] | None = None,
        sandbox: Sandbox, lean_threads: int = 2,
    ) -> dict[str, Any]:
        """Run `lake [--old] build --no-ansi` in `ws_rec` (never passing `-j`)."""
        target_list, t0, invalidated = [_validate_build_target(t) for t in targets], time.monotonic(), None
        with ws_rec.fs_lock:
            if ws_rec.reclaimed:
                raise ApiError(409, "workspace_reclaimed", f"workspace was reclaimed: {ws_rec.workspace_id}")
            if invalidate_dependents_of:
                invalidated = compute_reverse_import_closure(ws_rec.path, invalidate_dependents_of)
                for mod in invalidated["affected_modules"]:
                    _purge_module_artifacts(ws_rec.path, mod)
                    if mod not in target_list:
                        target_list.append(mod)
            argv = [_lake_bin(ws_rec.project), *(["--old"] if old else []), "build", "--no-ansi", *target_list]
            rc, stdout, stderr = _workspace_sandbox_run(
                ws_rec, sandbox, argv, env={"LEAN_NUM_THREADS": str(max(1, int(lean_threads)))},
                timeout_s=timeout_s, timeout_code="build_timeout",
            )
            ws_rec.last_used_mono = time.monotonic()
        log = stdout + (("\n" + stderr) if stderr and stderr not in stdout else "")
        res: dict[str, Any] = {"ok": rc == 0, "exit_code": rc, "targets": target_list, "elapsed_s": round(time.monotonic() - t0, 4), "log": log}
        if invalidated is not None:
            res["invalidated"] = invalidated
        return res

    def _decode_runner_result(self, raw: Any, mod: str, t0: float) -> tuple[dict[str, Any] | None, int, str, str]:
        if isinstance(raw, dict):
            if "declarations" in raw and "ok" in raw:
                return raw, 0, "", ""
            return {"ok": all(isinstance(v, dict) and v.get("ok", False) for v in raw.values()), "module": mod, "elapsed_s": round(time.monotonic() - t0, 4), "declarations": raw}, 0, "", ""
        if isinstance(raw, tuple) and len(raw) == 3:
            out_s = raw[1].decode("utf-8", errors="replace") if isinstance(raw[1], bytes) else str(raw[1])
            err_s = raw[2].decode("utf-8", errors="replace") if isinstance(raw[2], bytes) else str(raw[2])
            return None, int(raw[0]), out_s, err_s
        return None, 0, str(raw), ""

    def inspect_axioms(
        self, ws_rec: WorkspaceRecord, module: str, declarations: Sequence[str], *,
        timeout_s: float = 60.0, sandbox: Sandbox, runner_override: Callable[..., Any] | None = None,
    ) -> dict[str, Any]:
        """Inspect kernel axioms for `declarations` in compiled `module` via Lean stdin."""
        mod, decls, t0 = validate_lean_module(module), [validate_lean_decl(d) for d in declarations], time.monotonic()
        driver = render_axioms_driver(mod, decls)
        with ws_rec.fs_lock:
            if ws_rec.reclaimed:
                raise ApiError(409, "workspace_reclaimed", f"workspace was reclaimed: {ws_rec.workspace_id}")
            if runner_override is not None:
                direct, rc, stdout, stderr = self._decode_runner_result(_invoke_axioms_override(runner_override, ws_rec, mod, decls, driver, timeout_s), mod, t0)
                ws_rec.last_used_mono = time.monotonic()
                if direct is not None:
                    return direct
            else:
                rc, stdout, stderr = _workspace_sandbox_run(
                    ws_rec, sandbox, [_lake_bin(ws_rec.project), "env", "lean", "--stdin"],
                    env={"LEAN_NUM_THREADS": "1"}, stdin_bytes=driver.encode("utf-8"),
                    timeout_s=timeout_s, timeout_code="axioms_timeout",
                )
                ws_rec.last_used_mono = time.monotonic()
        if rc != 0:
            raise ApiError(422, "axioms_failed", f"axioms inspection failed with exit code {rc}", details={"exit_code": rc, "stdout": stdout[-1000:], "stderr": stderr[-1000:]})
        results = parse_axioms_output(stdout, decls, module=mod)
        return {"ok": all(item.get("ok", False) for item in results.values()), "module": mod, "elapsed_s": round(time.monotonic() - t0, 4), "declarations": results}
