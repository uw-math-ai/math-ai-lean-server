"""Core data models, validation helpers, and structured errors for `lean-server`."""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime, timezone
import hashlib
from pathlib import Path
import re
from typing import Any, Mapping, Sequence

_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$")
_LEAN_MODULE_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$")
_LEAN_DECL_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")


class ValidationError(ValueError):
    """Raised when user-supplied identifiers, paths, or config values fail validation."""


class ApiError(Exception):
    """Structured HTTP API error with status code, machine-readable code, and retry hint."""

    def __init__(
        self,
        status: int,
        code: str,
        message: str,
        *,
        retryable: bool = False,
        details: Mapping[str, Any] | None = None,
    ) -> None:
        super().__init__(message)
        self.status = int(status)
        self.code = str(code)
        self.message = str(message)
        self.retryable = bool(retryable)
        self.details = dict(details) if details else {}

    def to_dict(self) -> dict[str, Any]:
        err: dict[str, Any] = {
            "code": self.code,
            "message": self.message,
            "retryable": self.retryable,
        }
        if self.details:
            err["details"] = self.details
        return {"ok": False, "error": err}


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def validate_identifier(value: str, label: str = "identifier") -> str:
    if not isinstance(value, str) or not _ID_RE.fullmatch(value) or value in (".", ".."):
        raise ValidationError(f"invalid {label}: {value!r}")
    return value


def validate_relpath(path: str) -> str:
    if not isinstance(path, str) or not path or "\x00" in path or "\\" in path:
        raise ValidationError(f"invalid relative path: {path!r}")
    if path.startswith("/"):
        raise ValidationError(f"path must be relative: {path!r}")
    parts = Path(path).parts
    if not parts or any(p in ("", ".", "..") for p in parts):
        raise ValidationError(f"path traversal is not allowed: {path!r}")
    if parts[0] in (".lake", ".git"):
        raise ValidationError(f"cannot write inside {parts[0]}: {path!r}")
    return "/".join(parts)


def validate_lean_module(name: str) -> str:
    if not isinstance(name, str) or not _LEAN_MODULE_RE.fullmatch(name):
        raise ValidationError(f"invalid Lean module name: {name!r}")
    return name


def validate_lean_decl(name: str) -> str:
    if not isinstance(name, str) or not _LEAN_DECL_RE.fullmatch(name):
        raise ValidationError(f"invalid Lean declaration name: {name!r}")
    return name


def read_toolchain_tag(project_dir: Path) -> str:
    tc_file = project_dir / "lean-toolchain"
    if not tc_file.is_file():
        raise ValidationError(f"missing lean-toolchain in {project_dir}")
    raw = tc_file.read_text(encoding="utf-8").strip()
    if not raw:
        raise ValidationError(f"empty lean-toolchain in {project_dir}")
    return raw.split(":", 1)[1].strip() if ":" in raw else raw


@dataclass(frozen=True)
class ProjectSpec:
    """Registered immutable base project or promoted snapshot layer."""

    name: str
    path: Path
    toolchain: str
    toolchain_dir: Path
    promoted: bool = False
    parent_project: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "path": str(self.path),
            "toolchain": self.toolchain,
            "toolchain_dir": str(self.toolchain_dir),
            "promoted": self.promoted,
            "parent_project": self.parent_project,
        }


@dataclass(frozen=True)
class LspDiagnostic:
    file: str
    line: int
    col: int
    end_line: int
    end_col: int
    severity: str
    message: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "file": self.file,
            "line": self.line,
            "col": self.col,
            "end_line": self.end_line,
            "end_col": self.end_col,
            "severity": self.severity,
            "message": self.message,
        }


@dataclass(frozen=True)
class LspCheckResult:
    file: str
    ok: bool
    diagnostics: tuple[LspDiagnostic, ...]
    elapsed_s: float
    recovered: bool = False

    def to_dict(self) -> dict[str, Any]:
        errors = sum(1 for d in self.diagnostics if d.severity == "error")
        warnings = sum(1 for d in self.diagnostics if d.severity == "warning")
        return {
            "file": self.file,
            "ok": self.ok,
            "error_count": errors,
            "warning_count": warnings,
            "elapsed_s": round(self.elapsed_s, 4),
            "lsp_elapsed_ms": round(self.elapsed_s * 1000.0, 2),
            "recovered": self.recovered,
            "diagnostics": [d.to_dict() for d in self.diagnostics],
        }


def summarize_check_results(results: Sequence[LspCheckResult], *, elapsed_s: float) -> dict[str, Any]:
    flat = [d.to_dict() for r in results for d in r.diagnostics]
    errors = sum(1 for d in flat if d["severity"] == "error")
    warnings = sum(1 for d in flat if d["severity"] == "warning")
    return {
        "ok": all(r.ok for r in results),
        "error_count": errors,
        "warning_count": warnings,
        "elapsed_ms": round(elapsed_s * 1000.0, 2),
        "lsp_elapsed_ms": round(sum(r.elapsed_s for r in results) * 1000.0, 2),
        "diagnostics": flat,
        "results": [r.to_dict() for r in results],
    }


@dataclass(frozen=True)
class ServerConfig:
    """Validated runtime configuration for `LeanServerEngine`."""

    work_root: Path
    projects: tuple[ProjectSpec, ...] = ()
    host: str = "127.0.0.1"
    port: int = 8765
    socket_path: Path | None = None
    bearer_token: str | None = None
    sandbox_mode: str = "auto"  # "auto" | "bwrap" | "direct"
    max_lsp_sessions: int | None = None  # None -> auto-sized from host RAM
    max_concurrent_checks: int | None = None
    ephemeral_slots_per_project: int | None = None
    lsp_threads_per_session: int | None = None
    lsp_max_memory_mb: int | None = None
    lsp_max_heartbeats: int | None = 400_000
    max_session_mem_mb: int | None = None
    memory_soft_limit_pct: int = 80
    memory_critical_limit_pct: int = 90
    lsp_idle_ttl_s: float = 300.0
    file_idle_ttl_s: float = 120.0
    workspace_ttl_s: float = 1800.0
    max_open_files: int = 12
    max_pending_checks_per_workspace: int = 8
    max_promoted_layers: int = 8
    ephemeral_cache_size: int = 256
    lsp_init_timeout_s: float = 180.0
    default_build_timeout_s: float = 600.0
    watchdog_interval_s: float = 2.0
    lsp_server_argv: tuple[str, ...] | None = None  # testing override
    extra_ro_binds: tuple[Path, ...] = ()

    def __post_init__(self) -> None:
        if self.sandbox_mode not in ("auto", "bwrap", "direct"):
            raise ValidationError(f"invalid sandbox_mode: {self.sandbox_mode!r}")
        if not (1 <= self.memory_soft_limit_pct < self.memory_critical_limit_pct <= 99):
            raise ValidationError("must satisfy 1 <= memory_soft_limit_pct < memory_critical_limit_pct <= 99")
        seen: set[str] = set()
        for p in self.projects:
            validate_identifier(p.name, "project name")
            if p.name in seen:
                raise ValidationError(f"duplicate project name: {p.name!r}")
            seen.add(p.name)
