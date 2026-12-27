"""Unit tests for `lean_server.lsp` and `lean_server.pool` using a fake LSP server."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import threading
import time
import unittest

from lean_server.lsp import (
    MAX_LSP_CONTENT_LENGTH,
    MAX_LSP_STDERR_BYTES,
    WATCHED_FILE_CHANGED,
    LeanLspSession,
    LspCancelledError,
    LspProtocolError,
    utf16_len,
)
from lean_server.models import ApiError
from lean_server.pool import CheckGate, LspPool, WorkspaceMailbox
from lean_server.sandbox import DirectSandbox

_FAKE_LSP_SCRIPT = r"""
import json, os, sys, time

log_path = sys.argv[1]
mode = sys.argv[2] if len(sys.argv) > 2 else "normal"
stdin = sys.stdin.buffer
stdout = sys.stdout.buffer

def log_event(ev):
    with open(log_path, "a", encoding="utf-8") as f:
        f.write(json.dumps(ev) + "\n")

def send(obj):
    body = json.dumps(obj).encode("utf-8")
    stdout.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
    stdout.flush()

def read_msg():
    headers = {}
    while True:
        line = stdin.readline()
        if not line:
            return None
        if line in (b"\r\n", b"\n"):
            break
        k, v = line.decode("ascii").split(":", 1)
        headers[k.strip().lower()] = v.strip()
    n = int(headers["content-length"])
    body = stdin.read(n)
    if len(body) < n:
        return None
    return json.loads(body.decode("utf-8"))

docs = {}
fatal_counts = {}

while True:
    msg = read_msg()
    if msg is None:
        break
    method = msg.get("method")
    req_id = msg.get("id")
    params = msg.get("params") or {}
    log_event({"method": method, "id": req_id, "params": params})

    if method == "initialize":
        if mode == "spam_stderr":
            chunk = b"X" * 65536
            for _ in range(22):  # ~1.4 MiB > 1 MiB cap
                sys.stderr.buffer.write(chunk)
            sys.stderr.buffer.flush()
        send({"jsonrpc": "2.0", "id": req_id, "result": {"capabilities": {}}})
    elif method == "initialized":
        pass
    elif method == "shutdown":
        send({"jsonrpc": "2.0", "id": req_id, "result": None})
    elif method == "exit":
        break
    elif method == "textDocument/didOpen":
        td = params["textDocument"]
        docs[td["uri"]] = {"version": td["version"], "text": td["text"]}
    elif method == "textDocument/didChange":
        td = params["textDocument"]
        if td["uri"] in docs:
            docs[td["uri"]]["version"] = td["version"]
            docs[td["uri"]]["text"] = params["contentChanges"][-1]["text"]
    elif method == "textDocument/didClose":
        docs.pop(params["textDocument"]["uri"], None)
    elif method == "textDocument/waitForDiagnostics":
        uri = params["uri"]
        ver = params["version"]
        text = docs.get(uri, {}).get("text", "")

        if "OVERSIZED_FRAME" in text:
            stdout.write(f"Content-Length: {70 * 1024 * 1024}\r\n\r\n".encode("ascii"))
            stdout.flush()
            continue

        if "SLOW_WAIT" in text:
            # Do not reply; stay responsive on stdin so $/cancelRequest and didClose are logged immediately.
            continue

        if "SHARED_DEADLINE" in text:
            time.sleep(0.18)

        if "FATAL_ONCE" in text:
            fatal_counts[uri] = fatal_counts.get(uri, 0) + 1
            if fatal_counts[uri] == 1:
                send({
                    "jsonrpc": "2.0",
                    "method": "$/lean/fileProgress",
                    "params": {
                        "textDocument": {"uri": uri, "version": ver},
                        "processing": [{"range": {"start": {"line": 0, "character": 0}, "end": {"line": 1, "character": 0}}, "kind": 2}],
                    },
                })
                continue

        if "FATAL_ALWAYS" in text:
            send({
                "jsonrpc": "2.0",
                "method": "$/lean/fileProgress",
                "params": {
                    "textDocument": {"uri": uri, "version": ver},
                    "processing": [{"range": {"start": {"line": 0, "character": 0}, "end": {"line": 1, "character": 0}}, "kind": 2}],
                },
            })
            continue

        diags = []
        if "ERROR_HERE" in text:
            diags.append({
                "range": {"start": {"line": 0, "character": 4}, "end": {"line": 0, "character": 10}},
                "severity": 1,
                "message": "type mismatch",
            })
        if "WARN_HERE" in text:
            diags.append({
                "range": {"start": {"line": 1, "character": 2}, "end": {"line": 1, "character": 7}},
                "severity": 2,
                "message": "unused variable",
            })
        send({
            "jsonrpc": "2.0",
            "method": "textDocument/publishDiagnostics",
            "params": {"uri": uri, "version": ver, "diagnostics": diags},
        })
        send({
            "jsonrpc": "2.0",
            "method": "$/lean/fileProgress",
            "params": {"textDocument": {"uri": uri, "version": ver}, "processing": []},
        })
        send({"jsonrpc": "2.0", "id": req_id, "result": {}})
    elif method == "$/lean/plainGoal":
        uri = params["textDocument"]["uri"]
        pos = params["position"]
        text = docs.get(uri, {}).get("text", "")
        if "SHARED_DEADLINE" in text:
            time.sleep(0.18)
        goal_str = f"L{pos['line']}:C{pos['character']}"
        send({"jsonrpc": "2.0", "id": req_id, "result": {"goals": [goal_str]}})
    elif method == "$/cancelRequest":
        pass
    elif method == "workspace/didChangeWatchedFiles":
        pass
"""


class LspSessionTest(unittest.TestCase):
    def setUp(self) -> None:
        self._td = tempfile.TemporaryDirectory()
        self.root = Path(self._td.name)
        self.ws = self.root / "ws"
        self.ws.mkdir()
        self.tc = self.root / "tc"
        self.tc.mkdir()
        self.fake_script = self.root / "fake_lsp.py"
        self.fake_script.write_text(_FAKE_LSP_SCRIPT, encoding="utf-8")
        self.log_path = self.root / "events.jsonl"
        self.sandbox = DirectSandbox()

    def tearDown(self) -> None:
        self._td.cleanup()

    def _make_session(self, *, mode: str = "normal", max_open_files: int = 12) -> LeanLspSession:
        return LeanLspSession(
            self.ws,
            toolchain_dir=self.tc,
            sandbox=self.sandbox,
            max_open_files=max_open_files,
            init_timeout=10.0,
            dependency_build_mode="never",
            server_argv=[sys.executable, str(self.fake_script), str(self.log_path), mode],
        )

    def _read_events(self) -> list[dict]:
        if not self.log_path.exists():
            return []
        return [json.loads(line) for line in self.log_path.read_text(encoding="utf-8").splitlines() if line]

    def _wait_for_methods(self, expected: set[str], timeout: float = 2.0) -> list[str]:
        deadline = time.monotonic() + timeout
        while True:
            methods = [e["method"] for e in self._read_events()]
            if expected.issubset(methods) or time.monotonic() >= deadline:
                return methods
            time.sleep(0.02)

    def test_utf16_len(self) -> None:
        self.assertEqual(utf16_len(""), 0)
        self.assertEqual(utf16_len("abc"), 3)
        self.assertEqual(utf16_len("∀ x, x = x"), 10)
        self.assertEqual(utf16_len("𝔽"), 2)
        self.assertEqual(utf16_len("  exact 𝔽"), 10)

    def test_default_lake_serve_argv(self) -> None:
        sess = LeanLspSession(
            self.ws,
            toolchain_dir=self.tc,
            sandbox=self.sandbox,
            lean_threads=3,
            max_memory_mb=3072,
            max_heartbeats=400_000,
        )
        argv = sess._default_server_argv()
        self.assertIn("serve", argv)
        self.assertIn("--", argv)
        self.assertIn("-Dweak.server.reportDelayMs=0", argv)
        self.assertIn("-M", argv)
        self.assertEqual(argv[argv.index("-M") + 1], "3072")
        self.assertIn("-Dweak.maxHeartbeats=400000", argv)
        self.assertIn("-j", argv)
        self.assertEqual(argv[argv.index("-j") + 1], "3")

    def test_init_check_modify_and_warnings(self) -> None:
        f = self.ws / "Main.lean"
        f.write_text("theorem ok : True := trivial\n", encoding="utf-8")
        sess = self._make_session()
        try:
            sess.start()
            self.assertTrue(sess.is_alive())
            self.assertIsNotNone(sess.pid)

            events = self._read_events()
            init_ev = next(e for e in events if e["method"] == "initialize")
            self.assertEqual(
                init_ev["params"]["initializationOptions"],
                {"editDelay": 0, "hasWidgets": False, "dependencyBuildMode": "never"},
            )

            res = sess.check("Main.lean")
            self.assertTrue(res.ok)
            self.assertEqual(res.diagnostics, ())
            self.assertFalse(res.recovered)

            # Warning-only file is still ok=True (no regex classification).
            f.write_text("theorem w : True := by\n  WARN_HERE\n", encoding="utf-8")
            res_w = sess.check("Main.lean")
            self.assertTrue(res_w.ok)
            self.assertEqual(len(res_w.diagnostics), 1)
            self.assertEqual(res_w.diagnostics[0].severity, "warning")
            self.assertEqual(res_w.diagnostics[0].line, 2)
            self.assertEqual(res_w.diagnostics[0].col, 2)

            # Error file -> ok=False.
            f.write_text("def ERROR_HERE := 1\n", encoding="utf-8")
            res_e = sess.check("Main.lean")
            self.assertFalse(res_e.ok)
            self.assertEqual(res_e.diagnostics[0].severity, "error")
            self.assertEqual(res_e.diagnostics[0].line, 1)
            self.assertEqual(res_e.diagnostics[0].col, 4)
        finally:
            sess.close()
        self.assertFalse(sess.is_alive())

    def test_file_progress_kind2_reopen_recovery_and_persistent_failure(self) -> None:
        (self.ws / "FatalOnce.lean").write_text("-- FATAL_ONCE\n", encoding="utf-8")
        (self.ws / "FatalAlways.lean").write_text("-- FATAL_ALWAYS\n", encoding="utf-8")
        sess = self._make_session()
        try:
            res = sess.check("FatalOnce.lean", timeout=5.0)
            self.assertTrue(res.ok)
            self.assertTrue(res.recovered)
            self.assertFalse(sess.needs_recycle)

            with self.assertRaises(RuntimeError):
                sess.check("FatalAlways.lean", timeout=5.0)
            self.assertTrue(sess.needs_recycle)
        finally:
            sess.close()

    def test_cancel_and_timeout_send_cancel_request_and_did_close(self) -> None:
        (self.ws / "Slow.lean").write_text("-- SLOW_WAIT\n", encoding="utf-8")
        sess = self._make_session()
        try:
            calls = 0

            def cancel_soon() -> bool:
                nonlocal calls
                calls += 1
                return calls >= 2

            with self.assertRaises(LspCancelledError):
                sess.check("Slow.lean", timeout=5.0, cancel_check=cancel_soon)

            methods = self._wait_for_methods({"$/cancelRequest", "textDocument/didClose"})
            self.assertIn("$/cancelRequest", methods)
            self.assertIn("textDocument/didClose", methods)
            self.assertEqual(len(sess._open_files), 0)

            self.log_path.unlink(missing_ok=True)
            with self.assertRaises(TimeoutError):
                sess.check("Slow.lean", timeout=0.12)

            methods2 = self._wait_for_methods({"$/cancelRequest", "textDocument/didClose"})
            self.assertIn("$/cancelRequest", methods2)
            self.assertIn("textDocument/didClose", methods2)
        finally:
            sess.close()

    def test_goal_and_goal_for_line_utf16_and_shared_deadline(self) -> None:
        (self.ws / "Unicode.lean").write_text("theorem t : True := by\n  exact 𝔽\n", encoding="utf-8")
        (self.ws / "Shared.lean").write_text("-- SHARED_DEADLINE\n  trivial\n", encoding="utf-8")
        sess = self._make_session()
        try:
            g = sess.goal("Unicode.lean", 2, 10)
            self.assertEqual(g, ["L1:C10"])

            gline = sess.goal_for_line("Unicode.lean", 2)
            # "  exact 𝔽": leading indent = 2, utf16_len = 10 (Python len is 9).
            self.assertEqual(gline, {"goals_before": ["L1:C2"], "goals_after": ["L1:C10"]})

            # Single shared deadline: 0.18s waitForDiagnostics + 0.18s plainGoal > 0.25s total.
            with self.assertRaises(TimeoutError):
                sess.goal("Shared.lean", 2, 2, timeout=0.25)
        finally:
            sess.close()

    def test_oversized_frame_raises_protocol_error_without_retry(self) -> None:
        (self.ws / "Bad.lean").write_text("-- OVERSIZED_FRAME\n", encoding="utf-8")
        sess = self._make_session()
        try:
            with self.assertRaises(LspProtocolError):
                sess.check("Bad.lean", timeout=5.0)
            self.assertTrue(sess.needs_recycle)
        finally:
            sess.close()

    def test_bounded_stderr_does_not_block_and_caps_bytes(self) -> None:
        (self.ws / "Ok.lean").write_text("def x := 1\n", encoding="utf-8")
        sess = self._make_session(mode="spam_stderr")
        try:
            res = sess.check("Ok.lean", timeout=5.0)
            self.assertTrue(res.ok)
            time.sleep(0.05)
            self.assertTrue(sess._stderr_truncated)
            assert sess._stderr_file is not None
            sess._stderr_file.seek(0, 2)
            self.assertLessEqual(sess._stderr_file.tell(), MAX_LSP_STDERR_BYTES)
        finally:
            sess.close()

    def test_idle_files_lru_and_watched_files(self) -> None:
        for i in range(3):
            (self.ws / f"F{i}.lean").write_text(f"def x{i} := {i}\n", encoding="utf-8")
        sess = self._make_session(max_open_files=2)
        try:
            sess.check("F0.lean")
            sess.check("F1.lean")
            self.assertEqual(len(sess._open_files), 2)
            # Opening F2 evicts LRU F0.
            sess.check("F2.lean")
            self.assertEqual(len(sess._open_files), 2)
            open_rels = [d.rel_path for d in sess._open_files.values()]
            self.assertEqual(open_rels, ["F1.lean", "F2.lean"])

            # close_idle_files closes files older than max_idle_s.
            future = time.monotonic() + 500.0
            closed = sess.close_idle_files(120.0, now=future)
            self.assertEqual(closed, 2)
            self.assertEqual(len(sess._open_files), 0)

            sess.check("F1.lean")
            sess.notify_watched_files([("F1.lean", WATCHED_FILE_CHANGED)], close_open_files=True)
            self.assertEqual(len(sess._open_files), 0)
            methods = self._wait_for_methods({"workspace/didChangeWatchedFiles"})
            self.assertIn("workspace/didChangeWatchedFiles", methods)
        finally:
            sess.close()

    def test_force_kill_unblocks_inflight_check(self) -> None:
        (self.ws / "Hang.lean").write_text("-- SLOW_WAIT\n", encoding="utf-8")
        sess = self._make_session()
        sess.start()
        err_box: list[BaseException] = []

        def worker() -> None:
            try:
                sess.check("Hang.lean", timeout=10.0)
            except BaseException as exc:
                err_box.append(exc)

        t = threading.Thread(target=worker)
        t.start()
        time.sleep(0.15)
        sess.force_kill()
        t.join(timeout=2.0)
        self.assertFalse(t.is_alive())
        self.assertEqual(len(err_box), 1)
        self.assertTrue(sess.needs_recycle)
        sess.close()


class _DummySession:
    """Lightweight fake `LeanLspSession` for unit testing `LspPool` behavior."""

    _next_pid = 1000

    def __init__(self, key: str) -> None:
        _DummySession._next_pid += 1
        self.key = key
        self.pid = _DummySession._next_pid
        self._alive = False
        self.needs_recycle = False
        self.closed = False
        self.killed = False
        self.watched_calls: list[tuple[list[tuple[str, int]], bool]] = []
        self.idle_files_to_close = 2

    def start(self) -> None:
        self._alive = True

    def is_alive(self) -> bool:
        return self._alive

    def close(self) -> None:
        self._alive = False
        self.closed = True

    def force_kill(self) -> None:
        self._alive = False
        self.killed = True
        self.needs_recycle = True

    def close_idle_files(self, max_idle_s: float, *, now: float | None = None) -> int:
        c = self.idle_files_to_close
        self.idle_files_to_close = 0
        return c

    def notify_watched_files(
        self,
        changes: list[tuple[str, int]],
        *,
        close_open_files: bool = False,
    ) -> None:
        self.watched_calls.append((list(changes), close_open_files))


class PoolAndGatesTest(unittest.TestCase):
    def test_check_gate_bounds_and_overload(self) -> None:
        gate = CheckGate(1)
        self.assertEqual(gate.stats(), (0, 0))
        with gate.acquire(time.monotonic() + 1.0):
            self.assertEqual(gate.stats(), (1, 0))
            with self.assertRaises(ApiError) as ctx:
                with gate.acquire(time.monotonic() + 0.05):
                    pass
            self.assertEqual(ctx.exception.status, 503)
            self.assertEqual(ctx.exception.code, "server_overloaded")
            self.assertTrue(ctx.exception.retryable)
        self.assertEqual(gate.stats(), (0, 0))

    def test_workspace_mailbox_bounds(self) -> None:
        mb = WorkspaceMailbox()
        with mb.acquire("ws-1", 1):
            self.assertEqual(mb.pending("ws-1"), 1)
            with self.assertRaises(ApiError) as ctx:
                with mb.acquire("ws-1", 1):
                    pass
            self.assertEqual(ctx.exception.status, 503)
            self.assertEqual(ctx.exception.code, "workspace_overloaded")
            self.assertTrue(ctx.exception.retryable)
        self.assertEqual(mb.pending("ws-1"), 0)

    def test_lsp_pool_lru_busy_recycle_evict_and_metrics(self) -> None:
        created: list[_DummySession] = []

        def spawner(key: str) -> _DummySession:
            s = _DummySession(key)
            created.append(s)
            return s

        pool = LspPool(2, spawner, pss_reader=lambda pid: pid * 1024)  # type: ignore[arg-type]

        # Warm reuse for same key.
        with pool.acquire("a") as sa1:
            self.assertEqual(pool.stats(), (1, 1))
        with pool.acquire("a") as sa2:
            self.assertIs(sa1, sa2)

        with pool.acquire("b") as sb:
            self.assertEqual(pool.stats(), (2, 1))

        # LRU eviction of "a" when acquiring "c".
        with pool.acquire("c") as sc:
            self.assertTrue(sa1.closed)
            self.assertEqual(pool.stats(), (2, 1))
            self.assertIn(sc.pid, pool.active_pids())

        # Busy timeout when both slots held.
        with pool.acquire("b"), pool.acquire("c"):
            self.assertEqual(pool.stats(), (2, 2))
            self.assertFalse(pool.evict("b", only_if_idle=True))
            with self.assertRaises(ApiError) as ctx:
                with pool.acquire("d", timeout_s=0.05):
                    pass
            self.assertEqual(ctx.exception.status, 503)
            self.assertEqual(ctx.exception.code, "lsp_pool_busy")
            self.assertTrue(ctx.exception.retryable)

        # PSS map & notify_if_warm & close_idle_files_older_than.
        pss_map = pool.session_pss_map()
        self.assertEqual(set(pss_map.keys()), {"b", "c"})
        self.assertEqual(pss_map["b"], sb.pid * 1024)

        pool.notify_if_warm("b", [("Main.lean", WATCHED_FILE_CHANGED)], close_open_files=True)
        self.assertEqual(len(sb.watched_calls), 1)
        pool.notify_if_warm("nonexistent", [("Main.lean", WATCHED_FILE_CHANGED)])

        closed_files = pool.close_idle_files_older_than(10.0)
        self.assertEqual(closed_files, 4)

        # Recycle on needs_recycle.
        with pool.acquire("b") as sb_cur:
            sb_cur.needs_recycle = True
        self.assertTrue(sb_cur.closed)
        self.assertEqual(pool.stats(), (1, 0))

        # Idle eviction by age.
        evicted = pool.evict_idle_older_than(60.0, now=time.monotonic() + 100.0)
        self.assertEqual(evicted, 1)
        self.assertEqual(pool.stats(), (0, 0))

        # Force-kill busy session via evict(only_if_idle=False, force_kill=True).
        with pool.acquire("x") as sx:
            self.assertTrue(pool.evict("x", only_if_idle=False, force_kill=True))
            self.assertTrue(sx.killed)
        pool.evict_all()
        self.assertEqual(pool.stats(), (0, 0))


if __name__ == "__main__":
    unittest.main()
