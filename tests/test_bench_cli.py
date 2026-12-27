"""Tests for `lean_server.bench` and `lean_server.cli` against a live fake server."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import threading
import unittest

from lean_server.bench import format_benchmark_markdown, run_benchmark
from lean_server.cli import build_parser, main as cli_main
from lean_server.client import LeanServerClient
from lean_server.engine import LeanServerEngine
from lean_server.http_api import LeanHttpServer
from lean_server.models import ServerConfig
from tests.test_engine_http import FAKE_LSP, _make_fake_project


class BenchAndCliTests(unittest.TestCase):
    def test_bench_and_cli_commands_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proj = _make_fake_project(root)
            fake_lsp = root / "fake_lsp.py"
            fake_lsp.write_text(FAKE_LSP, encoding="utf-8")

            cfg = ServerConfig(
                work_root=root / "work",
                projects=(proj,),
                host="127.0.0.1",
                port=0,
                sandbox_mode="direct",
                max_lsp_sessions=2,
                max_concurrent_checks=2,
                ephemeral_slots_per_project=2,
                lsp_server_argv=(sys.executable, str(fake_lsp)),
            )
            engine = LeanServerEngine(cfg)
            srv = LeanHttpServer(engine, cfg)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                cli = LeanServerClient(url=srv.url)
                report = run_benchmark(
                    cli,
                    project="demo",
                    concurrency_levels=(1, 2),
                    checks_per_level=4,
                    timeout_s=30.0,
                )
                self.assertEqual(len(report["sweep"]), 2)
                self.assertEqual(report["sweep"][0]["ok_count"], 4)
                self.assertEqual(report["sweep"][1]["ok_count"], 4)
                md = format_benchmark_markdown(report)
                self.assertIn("checks/min", md)

                # CLI health + projects + check + bench --json
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    rc = cli_main(["--url", srv.url, "health"])
                self.assertEqual(rc, 0)
                self.assertTrue(json.loads(out.getvalue())["ok"])

                sample = root / "Sample.lean"
                sample.write_text("theorem cli_ok : True := trivial\n", encoding="utf-8")
                out2 = io.StringIO()
                with contextlib.redirect_stdout(out2):
                    rc2 = cli_main(["--url", srv.url, "check", "--project", "demo", "--json", str(sample)])
                self.assertEqual(rc2, 0)
                self.assertTrue(json.loads(out2.getvalue())["ok"])

                out3 = io.StringIO()
                with contextlib.redirect_stdout(out3):
                    rc3 = cli_main([
                        "--url", srv.url, "bench",
                        "--project", "demo",
                        "--concurrency", "1,2",
                        "--checks-per-level", "2",
                        "--json",
                    ])
                self.assertEqual(rc3, 0)
                self.assertEqual(len(json.loads(out3.getvalue())["sweep"]), 2)
            finally:
                srv.close()
                t.join(timeout=5.0)
                engine.shutdown()

    def test_parser_builds_cleanly(self) -> None:
        parser = build_parser()
        args = parser.parse_args(["serve", "--project", "demo=/tmp/demo", "--port", "9000"])
        self.assertEqual(args.port, 9000)


if __name__ == "__main__":
    unittest.main()
