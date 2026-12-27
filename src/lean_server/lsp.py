"""Persistent Lean 4 LSP session with strict framing, cancellation, and recovery."""

from __future__ import annotations

import json, os, selectors, subprocess, tempfile, threading, time
from collections import OrderedDict
from contextlib import suppress
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Sequence
from urllib.parse import unquote, urlparse

from .models import LspCheckResult, LspDiagnostic, ValidationError, sha256_bytes, validate_relpath
from .sandbox import Sandbox, terminate_process_tree

WATCHED_FILE_CREATED = 1
WATCHED_FILE_CHANGED = 2
WATCHED_FILE_DELETED = 3
MAX_LSP_CONTENT_LENGTH = 64 * 1024 * 1024
MAX_LSP_STDERR_BYTES = 1 * 1024 * 1024
_MAX_LSP_HEADER_BYTES = 64 * 1024
_SEVERITY_MAP: dict[int, str] = {1: "error", 2: "warning", 3: "information", 4: "hint"}


class LspCancelledError(RuntimeError):
    """Raised when an in-flight LSP operation is cancelled by its caller."""


class LspProtocolError(RuntimeError):
    """Raised on invalid or oversized LSP frames (non-retriable protocol error)."""


class _FatalFileProgressError(RuntimeError):
    """Internal signal that `$/lean/fileProgress` reported `kind == 2`."""


def utf16_len(text: str) -> int:
    """Return the exact UTF-16 code-unit length of `text` (handles non-BMP chars)."""
    return len(text.encode("utf-16-le")) // 2


def _incremental_text_change(old_text: str, new_text: str) -> dict[str, Any]:
    """Compute a line-aligned incremental LSP change so unchanged import headers stay cached."""
    old_lines, new_lines = old_text.splitlines(keepends=True), new_text.splitlines(keepends=True)
    prefix = 0
    for a, b in zip(old_lines, new_lines):
        if a != b:
            break
        prefix += 1
    if prefix == 0:
        return {"text": new_text}
    if old_lines and old_lines[-1].endswith(("\n", "\r")):
        end_line, end_char = len(old_lines), 0
    elif old_lines:
        end_line, end_char = len(old_lines) - 1, utf16_len(old_lines[-1])
    else:
        end_line, end_char = 0, 0
    return {"range": {"start": {"line": prefix, "character": 0}, "end": {"line": end_line, "character": end_char}}, "text": "".join(new_lines[prefix:])}


def _parse_diagnostics(rel_path: str, items: Sequence[Any]) -> tuple[LspDiagnostic, ...]:
    out: list[LspDiagnostic] = []
    for item in items:
        rng = item.get("range") or {}
        st = rng.get("start") or {}
        en = rng.get("end") or st
        sl, sc = int(st.get("line", 0)), int(st.get("character", 0))
        out.append(LspDiagnostic(
            file=rel_path, line=sl + 1, col=sc,
            end_line=int(en.get("line", sl)) + 1, end_col=int(en.get("character", sc)),
            severity=_SEVERITY_MAP.get(int(item.get("severity", 1)), "information"),
            message=str(item.get("message", "")),
        ))
    return tuple(out)


@dataclass
class _OpenDoc:
    rel_path: str
    uri: str
    version: int
    text: str
    sha256: str
    diagnostics: tuple[LspDiagnostic, ...] = ()
    elaborated: bool = False
    fatal_error: bool = False


class LeanLspSession:
    """Manages a single sandboxed `lake serve` LSP child process for one workspace."""

    def __init__(
        self, workspace_dir: Path, *, toolchain_dir: Path, sandbox: Sandbox,
        ro_paths: Sequence[Path] = (), lean_threads: int = 1, max_open_files: int = 12,
        init_timeout: float = 180.0, max_memory_mb: int | None = None,
        max_heartbeats: int | None = None, dependency_build_mode: str = "always",
        server_argv: Sequence[str] | None = None,
    ) -> None:
        self.workspace_dir = Path(workspace_dir).resolve()
        self.toolchain_dir, self.sandbox = Path(toolchain_dir), sandbox
        self.ro_paths = tuple(Path(p) for p in ro_paths)
        self.lean_threads, self.max_open_files = max(1, int(lean_threads)), max(1, int(max_open_files))
        self.init_timeout = float(init_timeout)
        self.max_memory_mb, self.max_heartbeats = max_memory_mb, max_heartbeats
        self.dependency_build_mode = str(dependency_build_mode)
        self.server_argv = tuple(server_argv) if server_argv is not None else None

        self._io_lock, self._proc_lock = threading.Lock(), threading.Lock()
        self._proc: subprocess.Popen[bytes] | None = None
        self._stderr_file: Any = None
        self._stderr_thread: threading.Thread | None = None
        self._stderr_tail, self._stderr_truncated = bytearray(), False
        self._started = self._needs_recycle = self._force_killed = False
        self._next_id = 1
        self._read_buf = bytearray()
        self._open_files: OrderedDict[str, _OpenDoc] = OrderedDict()
        self._uri_last_used: dict[str, float] = {}

    @property
    def pid(self) -> int | None:
        with self._proc_lock:
            return self._proc.pid if self._proc is not None else None

    @property
    def needs_recycle(self) -> bool:
        return self._needs_recycle

    def is_alive(self) -> bool:
        with self._proc_lock:
            return self._started and self._proc is not None and self._proc.poll() is None

    def _default_server_argv(self) -> list[str]:
        lake_exe = self.toolchain_dir / "bin" / "lake"
        argv = [
            str(lake_exe) if lake_exe.exists() else "lake",
            "serve", "--", "-j", str(self.lean_threads), "-Dweak.server.reportDelayMs=0",
        ]
        if self.max_memory_mb is not None:
            argv.extend(["-M", str(int(self.max_memory_mb))])
        if self.max_heartbeats is not None:
            argv.append(f"-Dweak.maxHeartbeats={int(self.max_heartbeats)}")
        return argv

    def _uri_for_relpath(self, rel_path: str) -> str:
        return (self.workspace_dir / validate_relpath(rel_path)).resolve().as_uri()

    def _relpath_from_uri(self, uri: str) -> str:
        if (doc := self._open_files.get(uri)) is not None:
            return doc.rel_path
        parsed = urlparse(uri)
        if parsed.scheme != "file":
            return uri
        p = Path(unquote(parsed.path)).resolve()
        try:
            return p.relative_to(self.workspace_dir).as_posix()
        except ValueError:
            return str(p)

    def _drain_stderr(self, pipe: Any, backing_file: Any) -> None:
        written = 0
        with suppress(Exception):
            while chunk := pipe.read(4096):
                if written < MAX_LSP_STDERR_BYTES:
                    keep = chunk[: MAX_LSP_STDERR_BYTES - written]
                    with suppress(OSError):
                        backing_file.write(keep)
                        backing_file.flush()
                    written += len(keep)
                    self._stderr_truncated |= len(keep) < len(chunk)
                else:
                    self._stderr_truncated = True
                self._stderr_tail.extend(chunk)
                del self._stderr_tail[:-4096]

    def _stderr_snippet(self) -> str:
        return self._stderr_tail.decode("utf-8", errors="replace").strip()[-1000:]

    def start(self) -> None:
        with self._io_lock:
            self._start_locked()

    def _start_locked(self) -> None:
        if self.is_alive():
            return
        self._cleanup_process(force=True)
        self._stderr_tail.clear()
        self._stderr_truncated = self._needs_recycle = self._force_killed = False
        argv = list(self.server_argv) if self.server_argv is not None else self._default_server_argv()
        proc = self.sandbox.popen(
            argv, cwd=self.workspace_dir, toolchain_dir=self.toolchain_dir,
            ro_paths=self.ro_paths, env={"LEAN_NUM_THREADS": str(self.lean_threads)},
        )
        stderr_file = tempfile.TemporaryFile(mode="w+b", prefix="lean-lsp-stderr-")
        with self._proc_lock:
            self._proc, self._stderr_file = proc, stderr_file
        if proc.stderr is not None:
            self._stderr_thread = threading.Thread(
                target=self._drain_stderr, args=(proc.stderr, stderr_file), name=f"lean-lsp-stderr-{proc.pid}", daemon=True
            )
            self._stderr_thread.start()
        try:
            init_params = {
                "processId": os.getpid(), "rootUri": self.workspace_dir.as_uri(),
                "capabilities": {"textDocument": {"publishDiagnostics": {"relatedInformation": True}}, "workspace": {"didChangeWatchedFiles": {"dynamicRegistration": False}}},
                "initializationOptions": {"editDelay": 0, "hasWidgets": False, "dependencyBuildMode": self.dependency_build_mode},
            }
            self._send_request("initialize", init_params, deadline=time.monotonic() + self.init_timeout)
            self._send_notification("initialized", {})
            with self._proc_lock:
                self._started = True
        except Exception:
            self._cleanup_process(force=True)
            raise

    def close(self) -> None:
        with self._io_lock:
            if self._proc is not None and self._proc.poll() is None and self._started:
                with suppress(Exception):
                    self._send_request("shutdown", None, deadline=time.monotonic() + 2.0)
                    self._send_notification("exit", None)
            self._cleanup_process(force=False)

    def force_kill(self) -> None:
        """Immediately terminate the LSP child process without waiting for `_io_lock`."""
        self._needs_recycle = self._force_killed = True
        with self._proc_lock:
            proc, stderr_file = self._proc, self._stderr_file
            self._proc = self._stderr_file = None
            self._started = False
        if proc is not None:
            terminate_process_tree(proc, grace_s=0.0)
            for stream in (proc.stdin, proc.stdout, proc.stderr):
                if stream is not None:
                    with suppress(Exception):
                        stream.close()
        if stderr_file is not None:
            with suppress(Exception):
                stderr_file.close()

    def _cleanup_process(self, *, force: bool) -> None:
        with self._proc_lock:
            proc, stderr_file = self._proc, self._stderr_file
            self._proc = self._stderr_file = None
            self._started = False
        self._open_files.clear()
        self._uri_last_used.clear()
        self._read_buf.clear()
        if proc is not None:
            for stream in (proc.stdin, proc.stdout):
                with suppress(OSError):
                    if stream is not None:
                        stream.close()
            terminate_process_tree(proc, grace_s=0.0 if force else 1.0)
            with suppress(OSError):
                if proc.stderr is not None:
                    proc.stderr.close()
        t, self._stderr_thread = self._stderr_thread, None
        if t is not None and t.is_alive():
            t.join(timeout=0.5)
        with suppress(OSError):
            if stderr_file is not None:
                stderr_file.close()

    def _fail_protocol(self, message: str) -> None:
        self._needs_recycle = True
        raise LspProtocolError(message)

    def _write_message(self, payload: dict[str, Any]) -> None:
        with self._proc_lock:
            proc = self._proc
        if proc is None or proc.stdin is None or proc.poll() is not None:
            self._needs_recycle = True
            raise RuntimeError(f"LSP process is not running: {self._stderr_snippet()}")
        body = json.dumps(payload, separators=(",", ":")).encode("utf-8")
        try:
            proc.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
            proc.stdin.flush()
        except OSError as exc:
            self._needs_recycle = True
            raise RuntimeError(f"failed writing to LSP stdin: {exc}") from exc

    def _send_notification(self, method: str, params: Any) -> None:
        msg: dict[str, Any] = {"jsonrpc": "2.0", "method": method}
        if params is not None:
            msg["params"] = params
        self._write_message(msg)

    def _try_parse_message(self) -> dict[str, Any] | None:
        if (sep_idx := self._read_buf.find(b"\r\n\r\n")) < 0:
            if len(self._read_buf) > _MAX_LSP_HEADER_BYTES:
                self._fail_protocol("LSP header section exceeds maximum size")
            return None
        content_length: int | None = None
        for raw_line in bytes(self._read_buf[:sep_idx]).split(b"\r\n"):
            if b":" in raw_line:
                k, v = raw_line.split(b":", 1)
                if k.strip().lower() == b"content-length":
                    try:
                        content_length = int(v.strip())
                    except ValueError:
                        self._fail_protocol(f"invalid Content-Length header: {v!r}")
        if content_length is None or content_length < 0 or content_length > MAX_LSP_CONTENT_LENGTH:
            self._fail_protocol(f"invalid or oversized LSP Content-Length: {content_length}")
        assert content_length is not None
        body_end = sep_idx + 4 + content_length
        if len(self._read_buf) < body_end:
            return None
        body_bytes = bytes(self._read_buf[sep_idx + 4 : body_end])
        del self._read_buf[:body_end]
        try:
            parsed = json.loads(body_bytes.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            self._fail_protocol(f"invalid JSON in LSP frame: {exc}")
        if not isinstance(parsed, dict):
            self._fail_protocol("LSP payload must be a JSON object")
        return parsed

    def _read_message(self, *, deadline: float, cancel_check: Callable[[], bool] | None = None) -> dict[str, Any]:
        with self._proc_lock:
            proc = self._proc
        if proc is None or proc.stdout is None:
            self._needs_recycle = True
            raise RuntimeError("LSP process is not started")
        fd = proc.stdout.fileno()
        while True:
            if cancel_check is not None and cancel_check():
                raise LspCancelledError("LSP operation cancelled")
            if (msg := self._try_parse_message()) is not None:
                return msg
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError("LSP operation timed out")
            with selectors.DefaultSelector() as sel:
                sel.register(fd, selectors.EVENT_READ)
                if not sel.select(timeout=min(remaining, 0.05 if cancel_check is not None else 0.25)):
                    continue
            try:
                chunk = os.read(fd, 65536)
            except OSError as exc:
                self._needs_recycle = True
                raise RuntimeError(f"LSP stdout read error: {exc}") from exc
            if not chunk:
                self._needs_recycle = True
                raise RuntimeError(f"LSP server exited unexpectedly (rc={proc.poll()}): {self._stderr_snippet()}")
            self._read_buf.extend(chunk)

    def _handle_incoming(self, msg: dict[str, Any], *, watch_uri: str | None = None) -> None:
        method = msg.get("method")
        if method is None:
            return
        if "id" in msg:
            with suppress(Exception):
                self._write_message({"jsonrpc": "2.0", "id": msg["id"], "result": None})
            return
        params = msg.get("params") or {}
        if method == "textDocument/publishDiagnostics":
            uri = params.get("uri")
            if isinstance(uri, str) and (doc := self._open_files.get(uri)) is not None:
                if (ver := params.get("version")) is None or ver == doc.version:
                    doc.diagnostics = _parse_diagnostics(self._relpath_from_uri(uri), params.get("diagnostics") or ())
        elif method == "$/lean/fileProgress":
            td = params.get("textDocument") or {}
            uri = td.get("uri")
            if isinstance(uri, str) and (doc := self._open_files.get(uri)) is not None:
                if (ver := td.get("version")) is not None and ver != doc.version:
                    return
                if any(int(i.get("kind", 1)) == 2 for i in (params.get("processing") or ()) if isinstance(i, dict)):
                    doc.fatal_error = True
                    if watch_uri == uri:
                        raise _FatalFileProgressError(f"fatal fileProgress (kind=2) for {doc.rel_path}")

    def _send_request(
        self, method: str, params: Any, *, deadline: float,
        cancel_check: Callable[[], bool] | None = None,
        doc_uri: str | None = None, watch_fatal_uri: str | None = None,
    ) -> Any:
        req_id = self._next_id
        self._next_id += 1
        payload: dict[str, Any] = {"jsonrpc": "2.0", "id": req_id, "method": method}
        if params is not None:
            payload["params"] = params
        self._write_message(payload)
        try:
            while True:
                msg = self._read_message(deadline=deadline, cancel_check=cancel_check)
                if "id" in msg and "method" not in msg:
                    if msg["id"] != req_id:
                        continue
                    if (err := msg.get("error")) is not None:
                        raise RuntimeError(f"LSP error for {method}: code={err.get('code')} message={err.get('message')}")
                    return msg.get("result")
                self._handle_incoming(msg, watch_uri=watch_fatal_uri)
        except (LspCancelledError, TimeoutError, _FatalFileProgressError) as exc:
            with suppress(Exception):
                self._send_notification("$/cancelRequest", {"id": req_id})
            if not isinstance(exc, _FatalFileProgressError) and doc_uri is not None:
                self._close_uri_locked(doc_uri)
            raise

    def _close_uri_locked(self, uri: str) -> bool:
        doc = self._open_files.pop(uri, None)
        self._uri_last_used.pop(uri, None)
        if doc is None:
            return False
        if self.is_alive():
            with suppress(Exception):
                self._send_notification("textDocument/didClose", {"textDocument": {"uri": uri}})
        return True

    def _open_or_update_locked(self, rel_path: str) -> _OpenDoc:
        clean = validate_relpath(rel_path)
        full_path = self.workspace_dir / clean
        raw = full_path.read_bytes()
        digest, text = sha256_bytes(raw), raw.decode("utf-8", errors="replace")
        uri, now = full_path.resolve().as_uri(), time.monotonic()
        if (doc := self._open_files.get(uri)) is None:
            doc = _OpenDoc(rel_path=clean, uri=uri, version=1, text=text, sha256=digest)
            self._open_files[uri], self._uri_last_used[uri] = doc, now
            while len(self._open_files) > self.max_open_files:
                if (victim := next((u for u in self._open_files if u != uri), None)) is None:
                    break
                self._close_uri_locked(victim)
            self._send_notification("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text}})
            return doc
        self._open_files.move_to_end(uri)
        self._uri_last_used[uri] = now
        if doc.sha256 != digest:
            change = _incremental_text_change(doc.text, text)
            doc.version += 1
            doc.text, doc.sha256, doc.diagnostics = text, digest, ()
            doc.elaborated = doc.fatal_error = False
            self._send_notification("textDocument/didChange", {"textDocument": {"uri": uri, "version": doc.version}, "contentChanges": [change]})
        return doc

    def _ensure_open(
        self, rel_path: str, *, deadline: float, cancel_check: Callable[[], bool] | None = None
    ) -> tuple[_OpenDoc, bool]:
        if not self.is_alive():
            self._start_locked()
        for attempt in range(2):
            try:
                doc = self._open_or_update_locked(rel_path)
                if doc.elaborated:
                    return (doc, False)
                self._send_request(
                    "textDocument/waitForDiagnostics", {"uri": doc.uri, "version": doc.version},
                    deadline=deadline, cancel_check=cancel_check, doc_uri=doc.uri, watch_fatal_uri=doc.uri,
                )
                if doc.fatal_error:
                    raise _FatalFileProgressError(f"fatal fileProgress (kind=2) for {doc.rel_path}")
                doc.elaborated = True
                return (doc, attempt > 0)
            except _FatalFileProgressError as exc:
                self._close_uri_locked(doc.uri)
                if attempt == 1:
                    self._needs_recycle = True
                    raise RuntimeError(f"Lean worker fatal error persisted after reopen: {rel_path}") from exc
            except RuntimeError as exc:
                if isinstance(exc, (LspCancelledError, LspProtocolError)) or self._force_killed or attempt == 1 or time.monotonic() >= deadline:
                    raise
                self._cleanup_process(force=True)
                self._start_locked()
        raise AssertionError("unreachable")

    def check(
        self, rel_path: str, *, timeout: float = 120.0, cancel_check: Callable[[], bool] | None = None
    ) -> LspCheckResult:
        clean, t0 = validate_relpath(rel_path), time.monotonic()
        with self._io_lock:
            doc, recovered = self._ensure_open(clean, deadline=t0 + max(0.0, float(timeout)), cancel_check=cancel_check)
            diags = doc.diagnostics
        ok = not any(d.severity == "error" for d in diags)
        return LspCheckResult(file=clean, ok=ok, diagnostics=diags, elapsed_s=time.monotonic() - t0, recovered=recovered)

    def _plain_goal_locked(
        self, doc: _OpenDoc, *, lsp_line: int, lsp_col: int, deadline: float, cancel_check: Callable[[], bool] | None
    ) -> list[str]:
        res = self._send_request(
            "$/lean/plainGoal",
            {"textDocument": {"uri": doc.uri}, "position": {"line": lsp_line, "character": lsp_col}},
            deadline=deadline, cancel_check=cancel_check, doc_uri=doc.uri,
        )
        goals = res.get("goals") if isinstance(res, dict) else None
        return [str(g) for g in goals] if isinstance(goals, list) else []

    def goal(
        self, rel_path: str, line: int, col: int, *, timeout: float = 30.0, cancel_check: Callable[[], bool] | None = None
    ) -> list[str]:
        """Query `$/lean/plainGoal` at 1-based `line` and 0-based UTF-16 `col`."""
        clean = validate_relpath(rel_path)
        if line < 1 or col < 0:
            raise ValidationError(f"invalid goal position: line={line}, col={col}")
        deadline = time.monotonic() + max(0.0, float(timeout))
        with self._io_lock:
            doc, _ = self._ensure_open(clean, deadline=deadline, cancel_check=cancel_check)
            return self._plain_goal_locked(doc, lsp_line=line - 1, lsp_col=col, deadline=deadline, cancel_check=cancel_check)

    def goal_for_line(
        self, rel_path: str, line: int, *, timeout: float = 30.0, cancel_check: Callable[[], bool] | None = None
    ) -> dict[str, Any]:
        """Return `{"goals_before": [...], "goals_after": [...]}` for 1-based `line`."""
        clean = validate_relpath(rel_path)
        if line < 1:
            raise ValidationError(f"line must be >= 1, got {line}")
        deadline = time.monotonic() + max(0.0, float(timeout))
        with self._io_lock:
            doc, _ = self._ensure_open(clean, deadline=deadline, cancel_check=cancel_check)
            lines = doc.text.splitlines()
            if line > len(lines):
                raise ValidationError(f"line {line} out of range for {clean} ({len(lines)} lines)")
            line_text = lines[line - 1]
            start_col = utf16_len(line_text[: len(line_text) - len(line_text.lstrip(" \t"))])
            before = self._plain_goal_locked(doc, lsp_line=line - 1, lsp_col=start_col, deadline=deadline, cancel_check=cancel_check)
            after = self._plain_goal_locked(doc, lsp_line=line - 1, lsp_col=utf16_len(line_text), deadline=deadline, cancel_check=cancel_check)
            return {"goals_before": before, "goals_after": after}

    def close_file(self, rel_path: str) -> None:
        uri = self._uri_for_relpath(rel_path)
        with self._io_lock:
            self._close_uri_locked(uri)

    def close_idle_files(self, max_idle_s: float, *, now: float | None = None) -> int:
        """Close open documents idle for at least `max_idle_s` seconds."""
        current = time.monotonic() if now is None else float(now)
        with self._io_lock:
            stale = [u for u in list(self._open_files) if (current - self._uri_last_used.get(u, 0.0)) >= max_idle_s]
            return sum(1 for u in stale if self._close_uri_locked(u))

    def notify_watched_files(self, changes: Sequence[tuple[str, int]], *, close_open_files: bool = False) -> None:
        with self._io_lock:
            if not self.is_alive():
                return
            if close_open_files:
                for uri in list(self._open_files):
                    self._close_uri_locked(uri)
            lsp_changes = [{"uri": self._uri_for_relpath(p), "type": int(t)} for p, t in changes]
            if not close_open_files and lsp_changes:
                for ch in lsp_changes:
                    if ch["type"] == WATCHED_FILE_DELETED:
                        self._close_uri_locked(ch["uri"])
                for doc in self._open_files.values():
                    doc.elaborated = False
            if lsp_changes:
                self._send_notification("workspace/didChangeWatchedFiles", {"changes": lsp_changes})
