"""Unit tests for `lean_server.sandbox`."""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock

from lean_server.models import ValidationError
from lean_server.sandbox import (
    BwrapSandbox,
    DirectSandbox,
    _popen_on_persistent_thread,
    auto_size_concurrency,
    detect_sandbox,
    probe_bwrap,
    read_host_memory_bytes,
    read_open_fd_count,
    read_process_tree_max_vmas,
    read_process_tree_pss_bytes,
    terminate_process_tree,
)


class SandboxProbesTest(unittest.TestCase):
    def test_read_host_memory_bytes(self) -> None:
        total, avail = read_host_memory_bytes()
        self.assertGreater(total, 0)
        self.assertGreater(avail, 0)
        self.assertLessEqual(avail, total)

    def test_read_process_tree_pss_and_vmas(self) -> None:
        my_pid = os.getpid()
        pss = read_process_tree_pss_bytes(my_pid)
        vmas = read_process_tree_max_vmas(my_pid)
        self.assertGreater(pss, 0)
        self.assertGreater(vmas, 0)

        # Vanished or invalid PIDs return 0 safely.
        self.assertEqual(read_process_tree_pss_bytes(0), 0)
        self.assertEqual(read_process_tree_pss_bytes(-5), 0)
        self.assertEqual(read_process_tree_pss_bytes(999_999_999), 0)
        self.assertEqual(read_process_tree_max_vmas(999_999_999), 0)

    def test_read_process_tree_includes_descendants(self) -> None:
        proc = subprocess.Popen(
            [
                sys.executable,
                "-c",
                "import subprocess, sys, time; "
                "c = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(10)']); "
                "print('ready', flush=True); time.sleep(10)",
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            start_new_session=True,
        )
        try:
            assert proc.stdout is not None
            line = proc.stdout.readline()
            self.assertEqual(line.strip(), b"ready")
            pss_tree = read_process_tree_pss_bytes(proc.pid)
            self.assertGreater(pss_tree, 0)
            vmas = read_process_tree_max_vmas(proc.pid)
            self.assertGreater(vmas, 0)
        finally:
            os.killpg(proc.pid, 9)
            proc.wait(timeout=3.0)
            if proc.stdout:
                proc.stdout.close()

    def test_read_open_fd_count(self) -> None:
        before = read_open_fd_count()
        self.assertGreater(before, 0)
        with tempfile.TemporaryFile() as f:
            during = read_open_fd_count()
            self.assertGreaterEqual(during, before + 1)
            _ = f.fileno()
        after = read_open_fd_count()
        self.assertLess(after, during)

    def test_auto_size_concurrency_profiles(self) -> None:
        gib = 1024**3

        s15 = auto_size_concurrency(15 * gib, 8)
        self.assertEqual(s15["max_lsp_sessions"], 2)
        self.assertEqual(s15["lsp_threads_per_session"], 4)
        self.assertEqual(s15["max_concurrent_checks"], 2)
        self.assertEqual(s15["ephemeral_slots_per_project"], 2)
        self.assertEqual(s15["max_session_mem_mb"], 3456)

        s32 = auto_size_concurrency(32 * gib, 16)
        self.assertEqual(s32["max_lsp_sessions"], 6)
        self.assertEqual(s32["lsp_threads_per_session"], 2)

        s64 = auto_size_concurrency(64 * gib, 32)
        self.assertEqual(s64["max_lsp_sessions"], 13)

        s128 = auto_size_concurrency(128 * gib, 64)
        self.assertEqual(s128["max_lsp_sessions"], 27)

        small = auto_size_concurrency(4 * gib, 2)
        self.assertEqual(small["max_lsp_sessions"], 1)
        self.assertEqual(small["max_session_mem_mb"], 2048)


class SandboxExecutionTest(unittest.TestCase):
    def test_direct_sandbox_env_scrubbing_and_run(self) -> None:
        sb = DirectSandbox()
        self.assertEqual(sb.mode, "direct")
        with tempfile.TemporaryDirectory() as td:
            cwd = Path(td)
            tc = cwd / "toolchain"
            tc.mkdir()
            with mock.patch.dict(os.environ, {"UNRELATED_SECRET_VAR": "should_not_leak"}):
                cmd, env = sb.wrap_command(
                    ["lake", "serve"],
                    cwd=cwd,
                    toolchain_dir=tc,
                    env={"CUSTOM_FLAG": "yes"},
                )
            self.assertEqual(cmd, ["lake", "serve"])
            self.assertNotIn("UNRELATED_SECRET_VAR", env)
            self.assertEqual(env["LAKE_NO_CACHE"], "1")
            self.assertEqual(env["LAKE_ARTIFACT_CACHE"], "false")
            self.assertEqual(env["LEAN_HOME"], str(tc))
            self.assertEqual(env["TZ"], "UTC")
            self.assertTrue(env["PATH"].startswith(str(tc / "bin") + ":"))
            self.assertEqual(env["CUSTOM_FLAG"], "yes")

            rc, out, err = sb.run(
                [
                    sys.executable,
                    "-c",
                    "import os, sys; data = sys.stdin.read(); "
                    "print(os.environ.get('LAKE_NO_CACHE') + ':' + os.environ.get('UNRELATED_SECRET_VAR', 'NONE') + ':' + data)",
                ],
                cwd=cwd,
                toolchain_dir=tc,
                stdin_bytes=b"hello",
                timeout=10.0,
            )
            self.assertEqual(rc, 0)
            self.assertEqual(out.decode().strip(), "1:NONE:hello")
            self.assertEqual(err, b"")

    def test_direct_sandbox_timeout(self) -> None:
        sb = DirectSandbox()
        with tempfile.TemporaryDirectory() as td:
            cwd = Path(td)
            with self.assertRaises(subprocess.TimeoutExpired):
                sb.run(
                    [sys.executable, "-c", "import time; time.sleep(10)"],
                    cwd=cwd,
                    toolchain_dir=cwd,
                    timeout=0.15,
                )

    def test_bwrap_sandbox_wrap_command_args(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            cwd = root / "ws"
            tc = root / "tc"
            ro = root / "base_project"
            extra_ro = root / "extra_ro"
            rw = root / "rw_cache"
            for d in (cwd, tc, ro, extra_ro, rw):
                d.mkdir()

            sb = BwrapSandbox(extra_ro_binds=[extra_ro], bwrap_bin="/usr/bin/bwrap")
            self.assertEqual(sb.mode, "bwrap")
            cmd, _host_env = sb.wrap_command(
                ["lake", "serve", "--", "-Dweak.server.reportDelayMs=0"],
                cwd=cwd,
                toolchain_dir=tc,
                rw_paths=[rw],
                ro_paths=[ro],
                env={"LEAN_NUM_THREADS": "2"},
            )
            self.assertEqual(cmd[0], "/usr/bin/bwrap")
            for flag in (
                "--die-with-parent",
                "--unshare-net",
                "--unshare-ipc",
                "--unshare-uts",
                "--new-session",
                "--clearenv",
            ):
                self.assertIn(flag, cmd)

            def has_triple(a: str, b: str, c: str) -> bool:
                return any(cmd[i : i + 3] == [a, b, c] for i in range(len(cmd) - 2))

            self.assertTrue(has_triple("--ro-bind", str(tc), str(tc)))
            self.assertTrue(has_triple("--ro-bind", str(ro), str(ro)))
            self.assertTrue(has_triple("--ro-bind", str(extra_ro), str(extra_ro)))
            self.assertTrue(has_triple("--bind", str(cwd), str(cwd)))
            self.assertTrue(has_triple("--bind", str(rw), str(rw)))
            self.assertTrue(has_triple("--setenv", "LAKE_NO_CACHE", "1"))
            self.assertTrue(has_triple("--setenv", "LAKE_ARTIFACT_CACHE", "false"))
            self.assertTrue(has_triple("--setenv", "LEAN_HOME", str(tc)))
            self.assertTrue(has_triple("--setenv", "TZ", "UTC"))
            self.assertTrue(has_triple("--setenv", "LEAN_NUM_THREADS", "2"))

            # Verify --tmpfs /tmp precedes workspace --bind so /tmp-hosted workspaces stay accessible.
            tmpfs_idx = cmd.index("--tmpfs")
            bind_idx = cmd.index("--bind")
            self.assertLess(tmpfs_idx, bind_idx)

            chdir_idx = cmd.index("--chdir")
            self.assertEqual(cmd[chdir_idx + 1], str(cwd))
            sep_idx = cmd.index("--")
            self.assertEqual(cmd[sep_idx + 1 :], ["lake", "serve", "--", "-Dweak.server.reportDelayMs=0"])

    def test_detect_sandbox_modes(self) -> None:
        self.assertIsInstance(detect_sandbox("direct"), DirectSandbox)
        self.assertIsInstance(probe_bwrap(), bool)

        with mock.patch("lean_server.sandbox.probe_bwrap", return_value=True):
            self.assertIsInstance(detect_sandbox("auto"), BwrapSandbox)
            self.assertIsInstance(detect_sandbox("bwrap"), BwrapSandbox)

        with mock.patch("lean_server.sandbox.probe_bwrap", return_value=False):
            self.assertIsInstance(detect_sandbox("auto"), DirectSandbox)
            with self.assertRaises(RuntimeError):
                detect_sandbox("bwrap")

        with self.assertRaises(ValidationError):
            detect_sandbox("invalid")

    def test_bwrap_popen_uses_persistent_spawner_thread(self) -> None:
        observed: list[tuple[int, str]] = []

        def run_from_short_lived_thread() -> None:
            caller_tid = threading.get_ident()
            res = _popen_on_persistent_thread(
                lambda: (observed.append((threading.get_ident(), threading.current_thread().name)) or "ok")  # type: ignore[return-value,func-returns-value]
            )
            self.assertEqual(res, "ok")
            self.assertNotEqual(observed[0][0], caller_tid)

        t = threading.Thread(target=run_from_short_lived_thread)
        t.start()
        t.join(timeout=2.0)
        self.assertEqual(len(observed), 1)
        self.assertEqual(observed[0][1], "lean-server-bwrap-spawner")

        if probe_bwrap():
            sb = BwrapSandbox()
            proc_box: list[subprocess.Popen[bytes]] = []
            with tempfile.TemporaryDirectory() as td:
                cwd = Path(td)
                tc = cwd / "tc"
                tc.mkdir()

                def spawn_in_ephemeral_thread() -> None:
                    proc_box.append(
                        sb.popen([sys.executable, "-c", "import time; time.sleep(5)"], cwd=cwd, toolchain_dir=tc)
                    )

                st = threading.Thread(target=spawn_in_ephemeral_thread)
                st.start()
                st.join(timeout=5.0)
                self.assertEqual(len(proc_box), 1)
                proc = proc_box[0]
                try:
                    time.sleep(0.15)
                    self.assertIsNone(proc.poll(), "bwrap --die-with-parent child died when caller thread exited")
                finally:
                    terminate_process_tree(proc, grace_s=0.0)
                    for s in (proc.stdin, proc.stdout, proc.stderr):
                        if s is not None:
                            s.close()


if __name__ == "__main__":
    unittest.main()
