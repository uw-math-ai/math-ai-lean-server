"""Self-contained stdlib helpers for running `lean-server` and native baselines in `benchmarks/`."""

from __future__ import annotations

from collections import OrderedDict, defaultdict, deque
from contextlib import suppress
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import selectors
import shutil
import signal
import subprocess
import threading
import time
from typing import Any, Callable, Mapping, Sequence
from urllib.parse import unquote, urlparse

WATCHED_FILE_CREATED = 1
WATCHED_FILE_CHANGED = 2
WATCHED_FILE_DELETED = 3

_STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
_AXIOMS_PREFIX = "AXIOMS_JSON:"
_SEVERITY_MAP = {1: "error", 2: "warning", 3: "information", 4: "hint"}
_REPO_ROOT = Path(__file__).resolve().parents[1]


def resolve_lean_server_bin(explicit: str | None = None) -> str:
    """Locate the Rust `lean-server` binary (explicit arg, env, cargo target, or PATH)."""
    for cand in (
        explicit,
        os.environ.get("LEAN_SERVER_BIN"),
        str(_REPO_ROOT / "target" / "release" / "lean-server"),
        str(_REPO_ROOT / "target" / "debug" / "lean-server"),
        shutil.which("lean-server"),
    ):
        if cand and Path(cand).is_file() and os.access(cand, os.X_OK):
            return str(Path(cand).resolve())
    raise SystemExit(
        "error: cannot find `lean-server` binary; build with `cargo build --release -p lean-daemon` "
        "or pass --lean-server-bin PATH"
    )


def read_toolchain_tag(project_dir: Path) -> str:
    tc_file = project_dir / "lean-toolchain"
    if not tc_file.is_file():
        raise ValueError(f"missing lean-toolchain in {project_dir}")
    raw = tc_file.read_text(encoding="utf-8").strip()
    if not raw:
        raise ValueError(f"empty lean-toolchain in {project_dir}")
    return raw.split(":", 1)[1].strip() if ":" in raw else raw


def read_host_memory_bytes() -> tuple[int, int]:
    """Read `(total_bytes, available_bytes)` from Linux `/proc/meminfo`."""
    vals: dict[str, int] = {}
    try:
        with open("/proc/meminfo", "r", encoding="utf-8", errors="replace") as f:
            for line in f:
                if ":" not in line:
                    continue
                key, rest = line.split(":", 1)
                parts = rest.split()
                if parts and parts[0].isdigit():
                    vals[key] = int(parts[0]) * 1024
    except OSError:
        return (0, 0)
    total = vals.get("MemTotal", 0)
    avail = vals.get("MemAvailable", vals.get("MemFree", 0) + vals.get("Buffers", 0) + vals.get("Cached", 0))
    return (total, min(avail, total) if total > 0 else avail)


def _collect_process_tree_pids(root_pid: int) -> list[int]:
    if root_pid <= 0 or not os.path.exists(f"/proc/{root_pid}"):
        return []
    children: dict[int, list[int]] = defaultdict(list)
    try:
        entries = os.listdir("/proc")
    except OSError:
        return [root_pid]
    for entry in entries:
        if not entry.isdigit():
            continue
        pid = int(entry)
        try:
            raw = Path(f"/proc/{pid}/stat").read_bytes()
        except OSError:
            continue
        rparen = raw.rfind(b")")
        if rparen >= 0:
            fields = raw[rparen + 2 :].split()
            if len(fields) >= 2 and fields[1].isdigit():
                children[int(fields[1])].append(pid)
    result: list[int] = []
    seen: set[int] = set()
    q: deque[int] = deque([root_pid])
    while q:
        cur = q.popleft()
        if cur in seen:
            continue
        seen.add(cur)
        result.append(cur)
        q.extend(c for c in children.get(cur, ()) if c not in seen)
    return result


def read_process_tree_pss_bytes(root_pid: int) -> int:
    """Sum Linux `/proc/<pid>/smaps_rollup` PSS bytes across `root_pid` and descendants."""
    total = 0
    for pid in _collect_process_tree_pids(root_pid):
        for name, first_only in (("smaps_rollup", True), ("smaps", False)):
            kb = 0
            try:
                with open(f"/proc/{pid}/{name}", "r", encoding="utf-8", errors="replace") as f:
                    for line in f:
                        if line.startswith("Pss:"):
                            parts = line.split()
                            if len(parts) >= 2:
                                val = int(parts[1])
                                if first_only:
                                    kb = val
                                    break
                                kb += val
                total += kb * 1024
                break
            except OSError:
                continue
    return total


def _lean_name_expr(name: str) -> str:
    expr = "Name.anonymous"
    for part in name.split("."):
        expr = f"(Name.str {expr} {json.dumps(part)})"
    return expr


def render_axioms_driver(module: str, declarations: Sequence[str]) -> str:
    decl_items = ", ".join(f"({json.dumps(d)}, {_lean_name_expr(d)})" for d in declarations)
    return (
        "import Lean\nopen Lean\nprivate def runAxiomsCheck : IO Unit := do\n"
        "  initSearchPath (← findSysroot)\n"
        f"  let modName : Name := {_lean_name_expr(module)}\n"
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


def parse_axioms_output(stdout: str, requested: Sequence[str], *, module: str) -> dict[str, dict[str, Any]]:
    payload: dict[str, Any] | None = None
    for line in reversed(stdout.splitlines()):
        s = line.strip()
        if s.startswith(_AXIOMS_PREFIX):
            parsed = json.loads(s[len(_AXIOMS_PREFIX) :])
            if isinstance(parsed, dict):
                payload = parsed
                break
    if payload is None:
        raise RuntimeError(f"failed to locate JSON axiom report in Lean output: {stdout[-500:]}")
    out: dict[str, dict[str, Any]] = {}
    for decl in requested:
        entry = payload.get(decl)
        if isinstance(entry, dict) and entry.get("ok"):
            ax = [str(a) for a in entry.get("axioms", ())]
            uses_sorry = "sorryAx" in ax
            nonstd = [a for a in ax if a not in _STANDARD_AXIOMS and a != "sorryAx"]
            out[decl] = {
                "ok": True, "module": module, "declaration": decl, "axioms": ax,
                "uses_sorry": uses_sorry, "nonstandard_axioms": nonstd,
                "clean": not uses_sorry and not nonstd,
            }
        else:
            err = entry.get("error", "unknown error") if isinstance(entry, dict) else f"missing {decl}"
            out[decl] = {
                "ok": False, "module": module, "declaration": decl, "axioms": [],
                "uses_sorry": False, "nonstandard_axioms": [], "clean": False, "error": str(err),
            }
    return out


class DirectSandbox:
    """Minimal direct subprocess launcher used by native `lake serve` baselines."""

    def popen(
        self, argv: Sequence[str], *, cwd: Path, toolchain_dir: Path, env: Mapping[str, str] = ()  # type: ignore[assignment]
    ) -> subprocess.Popen[bytes]:
        full_env = os.environ.copy()
        full_env["PATH"] = f"{toolchain_dir / 'bin'}:{full_env.get('PATH', '')}"
        full_env["LEAN_HOME"] = str(toolchain_dir)
        full_env.update(dict(env))
        return subprocess.Popen(
            list(argv), cwd=str(cwd), env=full_env,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            start_new_session=True,
        )


def _terminate_tree(proc: subprocess.Popen[bytes], *, grace_s: float = 1.0) -> None:
    if proc.poll() is not None:
        return
    for sig, wait_s in ((signal.SIGTERM, grace_s), (signal.SIGKILL, 2.0)):
        if sig == signal.SIGTERM and grace_s <= 0:
            continue
        with suppress(OSError):
            os.killpg(proc.pid, sig)
        try:
            proc.wait(timeout=wait_s)
            return
        except subprocess.TimeoutExpired:
            pass


def _utf16_len(text: str) -> int:
    return len(text.encode("utf-16-le")) // 2


def _incremental_change(old_text: str, new_text: str) -> dict[str, Any]:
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
        end_line, end_char = len(old_lines) - 1, _utf16_len(old_lines[-1])
    else:
        end_line, end_char = 0, 0
    return {
        "range": {"start": {"line": prefix, "character": 0}, "end": {"line": end_line, "character": end_char}},
        "text": "".join(new_lines[prefix:]),
    }


@dataclass(frozen=True)
class LspCheckResult:
    file: str
    ok: bool
    diagnostics: tuple[dict[str, Any], ...]
    elapsed_s: float


@dataclass
class _OpenDoc:
    rel_path: str
    uri: str
    version: int
    text: str
    sha256: str
    diagnostics: tuple[dict[str, Any], ...] = ()
    elaborated: bool = False
    fatal_error: bool = False


class LeanLspSession:
    """Direct `lake serve` LSP client used for the `native-worktrees` / Naive B baselines."""

    def __init__(
        self, workspace_dir: Path, *, toolchain_dir: Path, sandbox: DirectSandbox | None = None,
        lean_threads: int = 1, max_open_files: int = 12, init_timeout: float = 180.0,
        dependency_build_mode: str = "never",
    ) -> None:
        self.workspace_dir = Path(workspace_dir).resolve()
        self.toolchain_dir = Path(toolchain_dir)
        self.sandbox = sandbox or DirectSandbox()
        self.lean_threads = max(1, int(lean_threads))
        self.max_open_files = max(1, int(max_open_files))
        self.init_timeout = float(init_timeout)
        self.dependency_build_mode = str(dependency_build_mode)
        self._io_lock, self._proc_lock = threading.Lock(), threading.Lock()
        self._proc: subprocess.Popen[bytes] | None = None
        self._stderr_tail = bytearray()
        self._started = self._force_killed = False
        self._next_id = 1
        self._read_buf = bytearray()
        self._open_files: OrderedDict[str, _OpenDoc] = OrderedDict()

    @property
    def pid(self) -> int | None:
        with self._proc_lock:
            return self._proc.pid if self._proc is not None else None

    def is_alive(self) -> bool:
        with self._proc_lock:
            return self._started and self._proc is not None and self._proc.poll() is None

    def start(self) -> None:
        with self._io_lock:
            self._start_locked()

    def _start_locked(self) -> None:
        if self.is_alive():
            return
        self._cleanup(force=True)
        self._stderr_tail.clear()
        self._force_killed = False
        lake = self.toolchain_dir / "bin" / "lake"
        argv = [str(lake) if lake.exists() else "lake", "serve", "--", "-j", str(self.lean_threads), "-Dweak.server.reportDelayMs=0"]
        proc = self.sandbox.popen(argv, cwd=self.workspace_dir, toolchain_dir=self.toolchain_dir, env={"LEAN_NUM_THREADS": str(self.lean_threads)})
        with self._proc_lock:
            self._proc = proc
        if proc.stderr is not None:
            def _drain(pipe: Any) -> None:
                with suppress(Exception):
                    while chunk := pipe.read(4096):
                        self._stderr_tail.extend(chunk)
                        del self._stderr_tail[:-4096]
            threading.Thread(target=_drain, args=(proc.stderr,), daemon=True).start()
        try:
            self._send_request(
                "initialize",
                {
                    "processId": os.getpid(),
                    "rootUri": self.workspace_dir.as_uri(),
                    "capabilities": {"textDocument": {"publishDiagnostics": {"relatedInformation": True}}},
                    "initializationOptions": {"editDelay": 0, "hasWidgets": False, "dependencyBuildMode": self.dependency_build_mode},
                },
                deadline=time.monotonic() + self.init_timeout,
            )
            self._notify("initialized", {})
            with self._proc_lock:
                self._started = True
        except Exception:
            self._cleanup(force=True)
            raise

    def close(self) -> None:
        with self._io_lock:
            if self.is_alive():
                with suppress(Exception):
                    self._send_request("shutdown", None, deadline=time.monotonic() + 2.0)
                    self._notify("exit", None)
            self._cleanup(force=False)

    def force_kill(self) -> None:
        self._force_killed = True
        with self._proc_lock:
            proc, self._proc, self._started = self._proc, None, False
        if proc is not None:
            _terminate_tree(proc, grace_s=0.0)
            for s in (proc.stdin, proc.stdout, proc.stderr):
                with suppress(Exception):
                    if s is not None:
                        s.close()

    def _cleanup(self, *, force: bool) -> None:
        with self._proc_lock:
            proc, self._proc, self._started = self._proc, None, False
        self._open_files.clear()
        self._read_buf.clear()
        if proc is not None:
            for s in (proc.stdin, proc.stdout):
                with suppress(OSError):
                    if s is not None:
                        s.close()
            _terminate_tree(proc, grace_s=0.0 if force else 1.0)
            with suppress(OSError):
                if proc.stderr is not None:
                    proc.stderr.close()

    def _write(self, payload: dict[str, Any]) -> None:
        with self._proc_lock:
            proc = self._proc
        if proc is None or proc.stdin is None or proc.poll() is not None:
            raise RuntimeError(f"LSP process not running: {self._stderr_tail.decode('utf-8', 'replace')[-400:]}")
        body = json.dumps(payload, separators=(",", ":")).encode("utf-8")
        proc.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
        proc.stdin.flush()

    def _notify(self, method: str, params: Any) -> None:
        msg: dict[str, Any] = {"jsonrpc": "2.0", "method": method}
        if params is not None:
            msg["params"] = params
        self._write(msg)

    def _try_parse(self) -> dict[str, Any] | None:
        sep = self._read_buf.find(b"\r\n\r\n")
        if sep < 0:
            return None
        cl: int | None = None
        for line in bytes(self._read_buf[:sep]).split(b"\r\n"):
            if b":" in line:
                k, v = line.split(b":", 1)
                if k.strip().lower() == b"content-length":
                    cl = int(v.strip())
        if cl is None:
            raise RuntimeError("missing Content-Length header")
        end = sep + 4 + cl
        if len(self._read_buf) < end:
            return None
        raw = bytes(self._read_buf[sep + 4 : end])
        del self._read_buf[:end]
        return json.loads(raw.decode("utf-8"))

    def _read(self, *, deadline: float, cancel_check: Callable[[], bool] | None = None) -> dict[str, Any]:
        with self._proc_lock:
            proc = self._proc
        if proc is None or proc.stdout is None:
            raise RuntimeError("LSP process not started")
        fd = proc.stdout.fileno()
        while True:
            if cancel_check is not None and cancel_check():
                raise RuntimeError("LSP cancelled")
            if (msg := self._try_parse()) is not None:
                return msg
            rem = deadline - time.monotonic()
            if rem <= 0:
                raise TimeoutError("LSP operation timed out")
            with selectors.DefaultSelector() as sel:
                sel.register(fd, selectors.EVENT_READ)
                if not sel.select(timeout=min(rem, 0.1)):
                    continue
            chunk = os.read(fd, 65536)
            if not chunk:
                raise RuntimeError(f"LSP exited (rc={proc.poll()}): {self._stderr_tail.decode('utf-8', 'replace')[-400:]}")
            self._read_buf.extend(chunk)

    def _handle_incoming(self, msg: dict[str, Any]) -> None:
        method = msg.get("method")
        if method is None:
            return
        if "id" in msg:
            with suppress(Exception):
                self._write({"jsonrpc": "2.0", "id": msg["id"], "result": None})
            return
        params = msg.get("params") or {}
        if method == "textDocument/publishDiagnostics":
            uri = params.get("uri")
            if isinstance(uri, str) and (doc := self._open_files.get(uri)) is not None:
                if (ver := params.get("version")) is None or ver == doc.version:
                    doc.diagnostics = tuple(
                        {"severity": _SEVERITY_MAP.get(int(d.get("severity", 1)), "information"), "message": str(d.get("message", ""))}
                        for d in (params.get("diagnostics") or ())
                    )
        elif method == "$/lean/fileProgress":
            td = params.get("textDocument") or {}
            uri = td.get("uri")
            if isinstance(uri, str) and (doc := self._open_files.get(uri)) is not None:
                if (ver := td.get("version")) is None or ver == doc.version:
                    if any(int(i.get("kind", 1)) == 2 for i in (params.get("processing") or ()) if isinstance(i, dict)):
                        doc.fatal_error = True

    def _send_request(self, method: str, params: Any, *, deadline: float, cancel_check: Callable[[], bool] | None = None) -> Any:
        req_id = self._next_id
        self._next_id += 1
        payload: dict[str, Any] = {"jsonrpc": "2.0", "id": req_id, "method": method}
        if params is not None:
            payload["params"] = params
        self._write(payload)
        while True:
            msg = self._read(deadline=deadline, cancel_check=cancel_check)
            if "id" in msg and "method" not in msg:
                if msg["id"] != req_id:
                    continue
                if (err := msg.get("error")) is not None:
                    raise RuntimeError(f"LSP error for {method}: {err}")
                return msg.get("result")
            self._handle_incoming(msg)

    def _close_uri(self, uri: str) -> None:
        if self._open_files.pop(uri, None) is not None and self.is_alive():
            with suppress(Exception):
                self._notify("textDocument/didClose", {"textDocument": {"uri": uri}})

    def _ensure_open(self, rel_path: str, *, deadline: float, cancel_check: Callable[[], bool] | None = None) -> _OpenDoc:
        if not self.is_alive():
            self._start_locked()
        full = (self.workspace_dir / rel_path).resolve()
        raw = full.read_bytes()
        digest, text, uri = hashlib.sha256(raw).hexdigest(), raw.decode("utf-8", "replace"), full.as_uri()
        if (doc := self._open_files.get(uri)) is None:
            doc = _OpenDoc(rel_path=rel_path, uri=uri, version=1, text=text, sha256=digest)
            self._open_files[uri] = doc
            while len(self._open_files) > self.max_open_files:
                victim = next((u for u in self._open_files if u != uri), None)
                if victim is None:
                    break
                self._close_uri(victim)
            self._notify("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text}, "dependencyBuildMode": self.dependency_build_mode})
        else:
            self._open_files.move_to_end(uri)
            if doc.sha256 != digest:
                ch = _incremental_change(doc.text, text)
                doc.version += 1
                doc.text, doc.sha256, doc.diagnostics, doc.elaborated, doc.fatal_error = text, digest, (), False, False
                self._notify("textDocument/didChange", {"textDocument": {"uri": uri, "version": doc.version}, "contentChanges": [ch]})
        if not doc.elaborated:
            self._send_request("textDocument/waitForDiagnostics", {"uri": doc.uri, "version": doc.version}, deadline=deadline, cancel_check=cancel_check)
            doc.elaborated = True
        return doc

    def check(self, rel_path: str, *, timeout: float = 120.0, cancel_check: Callable[[], bool] | None = None) -> LspCheckResult:
        t0 = time.monotonic()
        with self._io_lock:
            doc = self._ensure_open(rel_path, deadline=t0 + max(0.0, float(timeout)), cancel_check=cancel_check)
            diags = doc.diagnostics
        ok = not any(d["severity"] == "error" for d in diags)
        return LspCheckResult(file=rel_path, ok=ok, diagnostics=diags, elapsed_s=time.monotonic() - t0)

    def goal_for_line(self, rel_path: str, line: int, *, timeout: float = 30.0) -> dict[str, Any]:
        deadline = time.monotonic() + max(0.0, float(timeout))
        with self._io_lock:
            doc = self._ensure_open(rel_path, deadline=deadline)
            line_text = doc.text.splitlines()[line - 1]
            start_col = _utf16_len(line_text[: len(line_text) - len(line_text.lstrip(" \t"))])
            def _q(col: int) -> list[str]:
                res = self._send_request("$/lean/plainGoal", {"textDocument": {"uri": doc.uri}, "position": {"line": line - 1, "character": col}}, deadline=deadline)
                return [str(g) for g in res.get("goals", ())] if isinstance(res, dict) and isinstance(res.get("goals"), list) else []
            return {"goals_before": _q(start_col), "goals_after": _q(_utf16_len(line_text))}

    def notify_watched_files(self, changes: Sequence[tuple[str, int]], *, close_open_files: bool = False) -> None:
        with self._io_lock:
            if not self.is_alive():
                return
            if close_open_files:
                for uri in list(self._open_files):
                    self._close_uri(uri)
            lsp_changes = [{"uri": (self.workspace_dir / p).resolve().as_uri(), "type": int(t)} for p, t in changes]
            if not close_open_files:
                for ch in lsp_changes:
                    if ch["type"] == WATCHED_FILE_DELETED:
                        self._close_uri(ch["uri"])
                for doc in self._open_files.values():
                    doc.elaborated = False
            if lsp_changes:
                self._notify("workspace/didChangeWatchedFiles", {"changes": lsp_changes})
