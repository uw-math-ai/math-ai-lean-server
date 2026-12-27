"""End-to-end integration tests for LeanServerEngine + LeanHttpServer + LeanServerClient."""

from __future__ import annotations

import json
from pathlib import Path
import stat
import sys
import tempfile
import threading
import time
import unittest

from lean_server.client import ClientApiError, LeanServerClient
from lean_server.engine import LeanServerEngine
from lean_server.http_api import LeanHttpServer
from lean_server.models import ProjectSpec, ServerConfig

FAKE_LSP = r"""#!/usr/bin/env python3
import json, sys, urllib.parse

def read_msg():
    hdrs = {}
    while True:
        ln = sys.stdin.buffer.readline()
        if not ln:
            return None
        if ln in (b"\r\n", b"\n"):
            break
        k, v = ln.decode("ascii").split(":", 1)
        hdrs[k.strip().lower()] = v.strip()
    n = int(hdrs["content-length"])
    return json.loads(sys.stdin.buffer.read(n).decode("utf-8"))

def send_msg(obj):
    raw = json.dumps(obj).encode("utf-8")
    sys.stdout.buffer.write(f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii") + raw)
    sys.stdout.buffer.flush()

docs = {}
while True:
    m = read_msg()
    if m is None:
        break
    meth = m.get("method")
    mid = m.get("id")
    params = m.get("params") or {}
    if meth == "initialize":
        send_msg({"jsonrpc": "2.0", "id": mid, "result": {"capabilities": {}}})
    elif meth == "textDocument/didOpen":
        td = params["textDocument"]
        uri = td["uri"]
        txt = td["text"]
        docs[uri] = txt
        diags = []
        if "BAD_PROOF" in txt:
            diags.append({
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 9}},
                "severity": 1,
                "message": "type mismatch",
            })
        send_msg({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "diagnostics": diags}})
        send_msg({"jsonrpc": "2.0", "method": "$/lean/fileProgress", "params": {"textDocument": {"uri": uri}, "processing": []}})
    elif meth == "textDocument/didChange":
        uri = params["textDocument"]["uri"]
        txt = params["contentChanges"][-1]["text"]
        docs[uri] = txt
        diags = []
        if "BAD_PROOF" in txt:
            diags.append({
                "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 9}},
                "severity": 1,
                "message": "type mismatch",
            })
        send_msg({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "diagnostics": diags}})
        send_msg({"jsonrpc": "2.0", "method": "$/lean/fileProgress", "params": {"textDocument": {"uri": uri}, "processing": []}})
    elif meth == "textDocument/didClose":
        docs.pop(params["textDocument"]["uri"], None)
    elif meth == "textDocument/waitForDiagnostics":
        send_msg({"jsonrpc": "2.0", "id": mid, "result": {}})
    elif meth == "$/lean/plainGoal":
        pos = params["position"]
        goals = [] if pos["character"] > 0 else ["n : Nat\n|- n = n"]
        send_msg({"jsonrpc": "2.0", "id": mid, "result": {"goals": goals}})
    elif meth == "shutdown":
        send_msg({"jsonrpc": "2.0", "id": mid, "result": None})
    elif meth == "exit":
        break
"""


def _make_fake_project(root: Path, name: str = "demo") -> ProjectSpec:
    tc = root / "tc"
    (tc / "bin").mkdir(parents=True)
    # Fake `lake` binary for `build` tests
    lake = tc / "bin" / "lake"
    lake.write_text(
        "#!/usr/bin/env bash\n"
        "set -euo pipefail\n"
        "echo \"FAKE_LAKE_ARGV:$*\"\n"
        "echo \"FAKE_LAKE_THREADS=${LEAN_NUM_THREADS:-UNSET}\"\n"
        "if [[ \"$*\" == *\" -j \"* ]]; then echo 'error: unknown short option -j' >&2; exit 1; fi\n"
        "exit 0\n",
        encoding="utf-8",
    )
    lake.chmod(lake.stat().st_mode | stat.S_IXUSR)

    proj = root / f"proj_{name}"
    (proj / "Demo").mkdir(parents=True)
    (proj / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n", encoding="utf-8")
    (proj / "lakefile.toml").write_text('name = "demo"\n', encoding="utf-8")
    (proj / "Demo" / "Base.lean").write_text("theorem base : True := trivial\n", encoding="utf-8")
    olean = proj / ".lake" / "build" / "lib" / "lean" / "Demo" / "Base.olean"
    olean.parent.mkdir(parents=True, exist_ok=True)
    olean.write_bytes(b"fake-olean")
    (proj / ".lake" / "packages" / "pkg1").mkdir(parents=True, exist_ok=True)
    return ProjectSpec(name=name, path=proj, toolchain="v4.37.0-rc1", toolchain_dir=tc)


class EngineHttpIntegrationTests(unittest.TestCase):
    def test_full_tcp_auth_stateless_batch_workspace_and_layers(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = _make_fake_project(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_LSP, encoding="utf-8")

            def fake_axioms_runner(ws_rec, mod, decls, driver_src, timeout_s):
                _ = (ws_rec, mod, decls, timeout_s)
                assert "loadExts := false" in driver_src
                assert "CoreM (Array Name)" in driver_src
                return (
                    0,
                    'AXIOMS_JSON:{"good":{"ok":true,"axioms":[]},"gap":{"ok":true,"axioms":["sorryAx"]}}\n',
                    "",
                )

            cfg = ServerConfig(
                work_root=root / "work",
                projects=(proj,),
                host="127.0.0.1",
                port=0,
                socket_path=root / "work" / "api.sock",
                bearer_token="secret-tok-123",
                sandbox_mode="direct",
                max_lsp_sessions=2,
                max_concurrent_checks=2,
                ephemeral_slots_per_project=2,
                lsp_server_argv=(sys.executable, str(fake_lsp)),
            )
            engine = LeanServerEngine(cfg, axioms_runner=fake_axioms_runner)
            srv = LeanHttpServer(engine, cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                # 1. Auth enforced on TCP
                unauth = LeanServerClient(url=srv.url)
                with self.assertRaises(ClientApiError) as ctx_401:
                    unauth.health()
                self.assertEqual(ctx_401.exception.status, 401)

                cli = LeanServerClient(url=srv.url, token="secret-tok-123")
                h = cli.health()
                self.assertTrue(h["ok"])
                self.assertEqual(h["sandbox_mode"], "direct")

                # Unix socket also works in dual mode
                ucli = LeanServerClient(socket_path=cfg.socket_path, token="secret-tok-123")
                self.assertEqual(len(ucli.projects()), 1)

                # 2. Stateless check + cache hit + shadow guard
                r1 = cli.check("demo", "theorem ok1 : True := trivial\n")
                self.assertTrue(r1["ok"])
                self.assertFalse(r1["cache_hit"])
                r2 = cli.check("demo", "theorem ok1 : True := trivial\n")
                self.assertTrue(r2["ok"])
                self.assertTrue(r2["cache_hit"])

                with self.assertRaises(ClientApiError) as ctx_shadow:
                    cli.check("demo", "theorem hijack : True := trivial\n", file="Demo/Base.lean")
                self.assertEqual(ctx_shadow.exception.status, 400)

                # 3. Line-only goal (col=None) + explicit col goal
                g_line = cli.goal("demo", "theorem g (n : Nat) : n = n := by\n  rfl\n", 2)
                self.assertIn("goals_before", g_line)
                self.assertIn("goals_after", g_line)
                g_col = cli.goal("demo", "theorem g (n : Nat) : n = n := by\n  rfl\n", 2, 1)
                self.assertIn("goals", g_col)

                # 4. Batch check preserves order
                batch = cli.batch_check(
                    "demo",
                    [
                        {"content": "theorem b1 : True := trivial\n"},
                        {"content": "theorem b2 : False := BAD_PROOF\n"},
                        {"content": "theorem b3 : True := trivial\n"},
                    ],
                )
                self.assertFalse(batch["ok"])
                self.assertEqual([r["ok"] for r in batch["results"]], [True, False, True])

                # 5. Workspace sync, ghost-.olean purge, build invalidation, kernel axioms
                cli.sync(
                    "ws1",
                    "demo",
                    {
                        "Demo/A.lean": "def a : Nat := 1\n",
                        "Demo/B.lean": "import Demo.A\ntheorem b : a = 1 := rfl\n",
                    },
                )
                # Verify base-layer ghost .olean was purged because Demo/Base.lean wasn't in full sync
                ws_base_olean = cfg.work_root / "workspaces" / "ws1" / ".lake" / "build" / "lib" / "lean" / "Demo" / "Base.olean"
                self.assertFalse(ws_base_olean.exists())

                wchk = cli.ws_check("ws1", ["Demo/B.lean"])
                self.assertTrue(wchk["ok"])

                bld = cli.build("ws1", targets=["Demo.A"], invalidate_dependents_of=["Demo/A.lean"])
                self.assertTrue(bld["ok"])
                self.assertIn("Demo.B", bld["targets"])
                self.assertNotIn(" -j ", bld["log"])

                ax = cli.axioms("ws1", "Demo.B", ["good", "gap"])
                self.assertEqual(ax["declarations"]["good"]["axioms"], [])
                self.assertEqual(ax["declarations"]["gap"]["axioms"], ["sorryAx"])

                # 6. Immutable promote + duplicate 409 + ephemeral check on promoted + refcounted delete
                prom = cli.promote("ws1", name="demo-v1")
                self.assertEqual(prom["layer"]["name"], "demo-v1")
                with self.assertRaises(ClientApiError) as ctx_dup:
                    cli.promote("ws1", name="demo-v1")
                self.assertEqual(ctx_dup.exception.status, 409)

                r_prom = cli.check("demo-v1", "import Demo.B\ntheorem u : True := trivial\n")
                self.assertTrue(r_prom["ok"])

                # Base project cannot be deleted (403); promoted layer auto-reaps idle ephemeral slot
                with self.assertRaises(ClientApiError) as ctx_base:
                    cli.delete_layer("demo")
                self.assertEqual(ctx_base.exception.status, 403)

                del_res = cli.delete_layer("demo-v1")
                self.assertTrue(del_res["ok"])
                cli.delete_workspace("ws1")
            finally:
                srv.close()
                t.join(timeout=5.0)
                engine.shutdown()

    def test_close_without_serve_forever_does_not_deadlock(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = _make_fake_project(root)
            cfg = ServerConfig(
                work_root=root / "work",
                projects=(proj,),
                host="127.0.0.1",
                port=0,
                sandbox_mode="direct",
            )
            engine = LeanServerEngine(cfg)
            srv = LeanHttpServer(engine, cfg)
            t0 = time.monotonic()
            srv.close()
            engine.shutdown()
            self.assertLess(time.monotonic() - t0, 3.0)


if __name__ == "__main__":
    unittest.main()
