#!/usr/bin/env python3
"""Reproducible head-to-head benchmark runner for `lean-server`.

Compares `lean-server` against unmanaged `lake env lean` (Naive A), unmanaged
1-per-agent `lake serve` (Naive B), `leanprover-community/repl` (Kimina-style
env=0 worker pool), and `Pantograph` (`frontend.process` / `goal.start` +
`goal.tactic`) on the exact same Lean 4 / Mathlib project.

Uses Python 3.11+ stdlib, `python/lean_server_client.py`, and the compiled
`lean-server` binary. Every `lean-server` benchmark run disables the ephemeral
content-hash cache (`--ephemeral-cache-size 0`) and uses unique salted theorem
names per concurrency level so every check measures genuine Lean elaboration.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import contextmanager
import json
import math
import os
from pathlib import Path
import queue
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Callable, Iterator, Sequence
import uuid

_REPO_PYTHON = Path(__file__).resolve().parents[1] / "python"
_BENCH_DIR = Path(__file__).resolve().parent
for _p in (_REPO_PYTHON, _BENCH_DIR):
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from lean_server_client import LeanServerClient
from _bench_helpers import (
    DirectSandbox,
    LeanLspSession,
    read_host_memory_bytes,
    read_process_tree_pss_bytes,
    read_toolchain_tag,
    resolve_lean_server_bin,
)


def pct(vals: Sequence[float], q: float) -> float:
    if not vals:
        return 0.0
    ordered = sorted(vals)
    idx = max(0, min(len(ordered) - 1, math.ceil((q / 100.0) * len(ordered)) - 1))
    return round(ordered[idx], 1)


def total_pss_gb(pids: Sequence[int]) -> float:
    return round(sum(read_process_tree_pss_bytes(p) for p in pids if p) / (1024**3), 3)


def resolve_toolchain_dir(project_dir: Path, explicit: str | None) -> tuple[str, Path]:
    tag = read_toolchain_tag(project_dir)
    if explicit:
        tc = Path(explicit).expanduser().resolve()
        if not tc.is_dir():
            raise SystemExit(f"error: toolchain directory does not exist: {tc}")
        return tag, tc

    tc_file = project_dir / "lean-toolchain"
    raw_tc = tc_file.read_text(encoding="utf-8").strip() if tc_file.is_file() else ""
    tc_root = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")).expanduser() / "toolchains"
    candidates = [tc_root / f"leanprover--lean4---{tag}", tc_root / tag]
    if raw_tc:
        candidates.insert(0, tc_root / raw_tc.replace("/", "--").replace(":", "---"))
    for cand in candidates:
        if cand.is_dir():
            return tag, cand.resolve()
    if tc_root.is_dir():
        for entry in sorted(tc_root.iterdir()):
            if entry.is_dir() and (entry.name == tag or entry.name.endswith(f"---{tag}")):
                return tag, entry.resolve()
    raise SystemExit(
        f"error: cannot locate Lean toolchain {tag!r} for {project_dir}; pass --toolchain-dir PATH"
    )


class SystemSampler:
    def __init__(self, pid_fn: Callable[[], Sequence[int]], interval_s: float = 0.2) -> None:
        self._pid_fn = pid_fn
        self._interval_s = interval_s
        self._stop = threading.Event()
        self.peak_pss_gb = 0.0
        self.min_avail_gb = 999.0
        self._th = threading.Thread(target=self._loop, daemon=True)
        self._th.start()

    def _loop(self) -> None:
        while not self._stop.is_set():
            try:
                _, avail = read_host_memory_bytes()
                self.min_avail_gb = min(self.min_avail_gb, avail / (1024**3))
                pss = sum(read_process_tree_pss_bytes(p) for p in self._pid_fn() if p)
                self.peak_pss_gb = max(self.peak_pss_gb, pss / (1024**3))
            except Exception:
                pass
            self._stop.wait(self._interval_s)

    def stop(self) -> dict[str, float]:
        self._stop.set()
        self._th.join(timeout=2.0)
        return {
            "peak_pss_gb": round(self.peak_pss_gb, 3),
            "min_host_avail_gb": round(self.min_avail_gb, 3),
        }


@contextmanager
def managed_lean_server(
    *,
    project_dir: Path,
    toolchain_tag: str,
    toolchain_dir: Path,
    port: int,
    max_sessions: int,
    lsp_threads: int,
    sandbox: str,
    max_session_mem_mb: int,
    lean_server_bin: str | None = None,
) -> Iterator[tuple[str, str, int, dict[str, Any]]]:
    work_dir = Path(tempfile.mkdtemp(prefix="lean-server-h2h-"))
    token = f"h2h-{uuid.uuid4().hex}"
    tok_file = work_dir / "token"
    tok_file.write_text(token + "\n", encoding="utf-8")
    url = f"http://127.0.0.1:{port}"

    log_f = open(work_dir / "server.log", "w", encoding="utf-8")
    srv = subprocess.Popen(
        [
            resolve_lean_server_bin(lean_server_bin), "serve",
            "--host", "127.0.0.1",
            "--port", str(port),
            "--project", f"mathlib={project_dir}",
            "--toolchain", f"{toolchain_tag}={toolchain_dir}",
            "--work-root", str(work_dir),
            "--sandbox", sandbox,
            "--max-lsp-sessions", str(max_sessions),
            "--lsp-threads", str(lsp_threads),
            "--ephemeral-cache-size", "0",
            "--max-session-mem-mb", str(max_session_mem_mb),
            "--token-file", str(tok_file),
        ],
        stdout=log_f,
        stderr=subprocess.STDOUT,
    )
    try:
        cli = LeanServerClient(url=url, token=token, timeout_s=10.0)
        health: dict[str, Any] = {}
        for _ in range(100):
            if srv.poll() is not None:
                log_f.flush()
                tail = (work_dir / "server.log").read_text(encoding="utf-8", errors="replace")[-1000:]
                raise RuntimeError(f"lean-server exited early (rc={srv.returncode}):\n{tail}")
            try:
                health = cli.health()
                if health.get("ok"):
                    break
            except Exception:
                time.sleep(0.2)
        else:
            raise RuntimeError("lean-server did not become healthy in time")
        yield url, token, srv.pid, health
    finally:
        srv.terminate()
        try:
            srv.wait(timeout=10.0)
        except subprocess.TimeoutExpired:
            srv.kill()
            srv.wait(timeout=5.0)
        log_f.close()
        shutil.rmtree(work_dir, ignore_errors=True)


# ---------------------------------------------------------------------------
# Workload generators (salted & unique per concurrency level / run)
# ---------------------------------------------------------------------------

def make_full_mathlib_plans(n_agents: int, edits: int, *, salt: str) -> list[list[tuple[str, bool]]]:
    header = "import Mathlib\n\n"
    plans: list[list[tuple[str, bool]]] = []
    for a in range(n_agents):
        steps: list[tuple[str, bool]] = []
        for e in range(edits):
            c = a * 17 + e + 2
            name = f"fm_{salt}_n{n_agents}_a{a}_e{e}"
            if e % 3 == 1:
                body = f"theorem {name} (x y : Int) : (x + y) ^ 2 = x ^ 2 + y ^ 2 + {c} := by\n  ring\n"
                steps.append((header + body, False))
            elif e % 3 == 2:
                body = f"theorem {name} (a b : Rat) (h : a <= b) : {c} * a + 1 <= {c} * b + 1 := by\n  linarith\n"
                steps.append((header + body, True))
            else:
                body = (
                    f"theorem {name} (x y : Int) : "
                    f"(x + {c} * y) ^ 2 = x ^ 2 + {2 * c} * x * y + {c * c} * y ^ 2 := by\n"
                    f"  ring\n"
                )
                steps.append((header + body, True))
        plans.append(steps)
    return plans


def make_ring_plans(n_agents: int, edits: int, *, salt: str) -> list[list[tuple[str, bool]]]:
    header = "import Mathlib.Tactic.Ring\n\n"
    plans: list[list[tuple[str, bool]]] = []
    for a in range(n_agents):
        steps: list[tuple[str, bool]] = []
        for e in range(edits):
            c = a * 19 + e + 2
            name = f"ring_{salt}_n{n_agents}_a{a}_e{e}"
            if e % 3 == 1:
                body = f"theorem {name} (x y : Int) : (x + y) ^ 2 = x ^ 2 + y ^ 2 + {c} := by\n  ring\n"
                steps.append((header + body, False))
            else:
                body = (
                    f"theorem {name} (x y : Int) : "
                    f"(x + {c} * y) ^ 2 = x ^ 2 + {2 * c} * x * y + {c * c} * y ^ 2 := by\n"
                    f"  ring\n"
                )
                steps.append((header + body, True))
        plans.append(steps)
    return plans


def make_cmp_bodies(n_agents: int, checks_per_agent: int, *, salt: str) -> list[list[tuple[str, bool]]]:
    plans: list[list[tuple[str, bool]]] = []
    for a in range(n_agents):
        steps: list[tuple[str, bool]] = []
        for e in range(checks_per_agent):
            c = a * 31 + e + 2
            name = f"cmp_{salt}_a{a}_e{e}"
            if e % 4 == 1:
                body = f"theorem {name} (x y : Int) : (x + y) ^ 2 = x ^ 2 + y ^ 2 + {c} := by\n  ring\n"
                steps.append((body, False))
            elif e % 4 == 2:
                body = f"theorem {name} (a b : Rat) (h : a <= b) : {c} * a + 1 <= {c} * b + 1 := by\n  linarith\n"
                steps.append((body, True))
            elif e % 4 == 3:
                body = f"theorem {name} (n : Nat) : n + {c} = {c} + n := by\n  omega\n"
                steps.append((body, True))
            else:
                body = (
                    f"theorem {name} (x y : Int) : "
                    f"(x + {c} * y) ^ 2 = x ^ 2 + {2 * c} * x * y + {c * c} * y ^ 2 := by\n"
                    f"  ring\n"
                )
                steps.append((body, True))
        plans.append(steps)
    return plans


def make_longfile_plans(n_agents: int, edits: int, *, salt: str) -> list[list[tuple[str, bool]]]:
    plans: list[list[tuple[str, bool]]] = []
    for a in range(n_agents):
        prefix_lines: list[str] = []
        for k in range(24):
            c = a * 100 + k + 3
            bname = f"base_{salt}_{a}_{k}"
            if k % 4 == 0:
                prefix_lines.append(
                    f"theorem {bname} (x y z : Int) : "
                    f"(x + {c} * y + z) ^ 2 = x ^ 2 + {c * c} * y ^ 2 + z ^ 2 + {2 * c} * x * y + 2 * x * z + {2 * c} * y * z := by\n"
                    f"  ring\n"
                )
            elif k % 4 == 1:
                prefix_lines.append(
                    f"theorem {bname} (a b c : Rat) (h1 : a <= b) (h2 : b <= c) : "
                    f"{c} * a + 2 * b <= {c} * b + 2 * c := by\n"
                    f"  linarith\n"
                )
            elif k % 4 == 2:
                prefix_lines.append(
                    f"theorem {bname} (x y : Real) (hx : 0 <= x) (hy : 0 <= y) : "
                    f"0 <= x ^ 2 + {c} * x * y + y ^ 2 := by\n"
                    f"  nlinarith\n"
                )
            else:
                prefix_lines.append(
                    f"theorem {bname} (a b : Nat) (h : a <= b) : "
                    f"a + {c} <= b + {c} + a := by\n"
                    f"  omega\n"
                )
        prefix = "\n".join(prefix_lines) + "\n"
        steps: list[tuple[str, bool]] = []
        for e in range(edits):
            c = a * 17 + e + 2
            tname = f"target_{salt}_{a}_{e}"
            if e % 3 == 1:
                tail = f"theorem {tname} (x y : Int) : (x + y) ^ 2 = x ^ 2 + y ^ 2 + {c} := by\n  ring\n"
                steps.append((prefix + tail, False))
            else:
                tail = (
                    f"theorem {tname} (x y : Int) : "
                    f"(x + {c} * y) ^ 2 = x ^ 2 + {2 * c} * x * y + {c * c} * y ^ 2 := by\n"
                    f"  ring\n"
                )
                steps.append((prefix + tail, True))
        plans.append(steps)
    return plans


# ---------------------------------------------------------------------------
# Competitor process wrappers
# ---------------------------------------------------------------------------

def _read_blank_delimited_json(stdout: Any) -> dict[str, Any]:
    lines: list[str] = []
    while True:
        line = stdout.readline()
        if not line:
            if lines:
                break
            raise EOFError("repl closed stdout unexpectedly")
        if line.strip() == "":
            if lines:
                break
            continue
        lines.append(line)
    return json.loads("".join(lines))


def _base_env(toolchain_dir: Path, threads: int | None = None) -> dict[str, str]:
    env = os.environ.copy()
    env["PATH"] = f"{toolchain_dir / 'bin'}:{env.get('PATH', '')}"
    env["LAKE_NO_CACHE"] = "1"
    env["LAKE_ARTIFACT_CACHE"] = "false"
    if threads is not None:
        env["LEAN_NUM_THREADS"] = str(threads)
    return env


class ReplWorker:
    def __init__(self, project_dir: Path, toolchain_dir: Path, repl_bin: Path, threads: int = 2) -> None:
        self.proc = subprocess.Popen(
            [str(toolchain_dir / "bin" / "lake"), "env", str(repl_bin)],
            cwd=str(project_dir),
            env=_base_env(toolchain_dir, threads),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
            bufsize=1,
        )
        self.pid = self.proc.pid
        self.base_env = 0

    def init_mathlib(self) -> float:
        t0 = time.monotonic()
        assert self.proc.stdin and self.proc.stdout
        self.proc.stdin.write(json.dumps({"cmd": "import Mathlib"}) + "\n\n")
        self.proc.stdin.flush()
        resp = _read_blank_delimited_json(self.proc.stdout)
        if "env" not in resp:
            raise RuntimeError(f"repl init failed: {resp}")
        self.base_env = int(resp["env"])
        return time.monotonic() - t0

    def check_body(self, body: str) -> tuple[bool, float]:
        t0 = time.monotonic()
        assert self.proc.stdin and self.proc.stdout
        self.proc.stdin.write(json.dumps({"cmd": body, "env": self.base_env}) + "\n\n")
        self.proc.stdin.flush()
        resp = _read_blank_delimited_json(self.proc.stdout)
        dt_ms = (time.monotonic() - t0) * 1000.0
        msgs = resp.get("messages") or []
        has_err = any(m.get("severity") == "error" for m in msgs) or ("message" in resp and "env" not in resp)
        return (not has_err), dt_ms

    def close(self) -> None:
        try:
            if self.proc.stdin:
                self.proc.stdin.close()
        except Exception:
            pass
        self.proc.terminate()
        try:
            self.proc.wait(timeout=5.0)
        except subprocess.TimeoutExpired:
            self.proc.kill()


class PantographWorker:
    def __init__(self, project_dir: Path, toolchain_dir: Path, panto_bin: Path, imports: Sequence[str], threads: int = 2) -> None:
        self.proc = subprocess.Popen(
            [str(toolchain_dir / "bin" / "lake"), "env", str(panto_bin), *imports],
            cwd=str(project_dir),
            env=_base_env(toolchain_dir, threads),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
            bufsize=1,
        )
        self.pid = self.proc.pid

    def wait_ready(self) -> float:
        t0 = time.monotonic()
        assert self.proc.stdout
        line = self.proc.stdout.readline()
        if "ready." not in line:
            raise RuntimeError(f"Pantograph unexpected banner: {line!r}")
        return time.monotonic() - t0

    def send(self, cmd: str, payload: dict[str, Any]) -> dict[str, Any]:
        assert self.proc.stdin and self.proc.stdout
        self.proc.stdin.write(json.dumps({"cmd": cmd, "payload": payload}) + "\n")
        self.proc.stdin.flush()
        line = self.proc.stdout.readline()
        if not line:
            raise EOFError("Pantograph closed stdout")
        return json.loads(line)

    def check_body(self, body: str) -> tuple[bool, float]:
        t0 = time.monotonic()
        resp = self.send(
            "frontend.process",
            {"file": body, "readHeader": False, "inheritEnv": False, "newConstants": False},
        )
        dt_ms = (time.monotonic() - t0) * 1000.0
        if "error" in resp:
            raise RuntimeError(f"Pantograph protocol error: {resp}")
        units = resp.get("units") or []
        has_err = any(
            (isinstance(m, dict) and m.get("severity") == "error")
            or (isinstance(m, str) and "error:" in m.lower())
            for u in units
            for m in (u.get("messages") or [])
        )
        return (not has_err), dt_ms

    def close(self) -> None:
        try:
            if self.proc.stdin:
                self.proc.stdin.close()
        except Exception:
            pass
        self.proc.terminate()
        try:
            self.proc.wait(timeout=5.0)
        except subprocess.TimeoutExpired:
            self.proc.kill()


# ---------------------------------------------------------------------------
# Suite 1: Full `import Mathlib` (8 agents x 10 edits)
# ---------------------------------------------------------------------------

def _run_naive_a(project_dir: Path, toolchain_dir: Path, plans: list[list[tuple[str, bool]]]) -> dict[str, Any]:
    lake_bin = str(toolchain_dir / "bin" / "lake")
    env = _base_env(toolchain_dir)
    active_pids: set[int] = set()
    lock = threading.Lock()
    all_lats: list[float] = []
    warm_lats: list[float] = []
    ok_n = err_n = 0

    def agent(aid: int, steps: list[tuple[str, bool]]) -> None:
        nonlocal ok_n, err_n
        with tempfile.TemporaryDirectory(prefix=f"h2h-naive-a-{aid}-") as td:
            fp = Path(td) / f"Agent{aid}.lean"
            for idx, (content, expect_ok) in enumerate(steps):
                fp.write_text(content, encoding="utf-8")
                t0 = time.monotonic()
                proc = subprocess.Popen(
                    [lake_bin, "env", "lean", str(fp)],
                    cwd=str(project_dir),
                    env=env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                )
                with lock:
                    active_pids.add(proc.pid)
                try:
                    proc.communicate(timeout=180.0)
                    dt_ms = (time.monotonic() - t0) * 1000.0
                    got_ok = proc.returncode == 0
                    with lock:
                        all_lats.append(dt_ms)
                        if idx > 0:
                            warm_lats.append(dt_ms)
                        if got_ok == expect_ok:
                            ok_n += 1
                        else:
                            err_n += 1
                except Exception:
                    proc.kill()
                    with lock:
                        err_n += 1
                finally:
                    with lock:
                        active_pids.discard(proc.pid)

    sampler = SystemSampler(lambda: list(active_pids))
    t0 = time.monotonic()
    with ThreadPoolExecutor(max_workers=len(plans)) as ex:
        for fut in as_completed([ex.submit(agent, i, s) for i, s in enumerate(plans)]):
            fut.result()
    wall_s = time.monotonic() - t0
    mem = sampler.stop()
    total = sum(len(p) for p in plans)
    return {
        "system": "Naive A: lake env lean (per check)",
        "agents": len(plans),
        "total_checks": total,
        "correct": ok_n,
        "errors": err_n,
        "wall_s": round(wall_s, 2),
        "checks_per_min": round(ok_n / wall_s * 60.0, 1) if wall_s > 0 else 0.0,
        "p50_ms": pct(all_lats, 50),
        "warm_p50_ms": pct(warm_lats, 50),
        "p95_ms": pct(all_lats, 95),
        "warm_p95_ms": pct(warm_lats, 95),
        **mem,
    }


def _run_naive_b(
    project_dir: Path,
    toolchain_dir: Path,
    plans: list[list[tuple[str, bool]]],
    *,
    prefix: str,
    min_free_gb: float | None = None,
    hard_timeout_s: float = 180.0,
) -> dict[str, Any]:
    sandbox = DirectSandbox()
    sessions: list[LeanLspSession] = []
    lock = threading.Lock()
    abort_ev = threading.Event()
    stop_ev = threading.Event()
    all_lats: list[float] = []
    warm_lats: list[float] = []
    ok_n = err_n = 0
    default_threads = os.cpu_count() or 8
    peak_pss = 0.0
    min_avail = 999.0
    oom_triggered = False
    timed_out = False
    t_start = time.monotonic()

    def _force_reap_all() -> None:
        with lock:
            snap = list(sessions)
        for sess in snap:
            try:
                sess.force_kill()
            except Exception:
                pass

    def _guard_loop() -> None:
        nonlocal peak_pss, min_avail, oom_triggered, timed_out
        while not stop_ev.is_set():
            try:
                _, av = read_host_memory_bytes()
                av_gb = av / (1024**3)
                min_avail = min(min_avail, av_gb)
                with lock:
                    pids = [s.pid for s in sessions if s.pid]
                peak_pss = max(peak_pss, sum(read_process_tree_pss_bytes(p) for p in pids) / (1024**3))
                if min_free_gb is not None and av_gb < min_free_gb:
                    oom_triggered = True
                    abort_ev.set()
                    _force_reap_all()
                    return
                if min_free_gb is not None and (time.monotonic() - t_start) > hard_timeout_s:
                    timed_out = True
                    abort_ev.set()
                    _force_reap_all()
                    return
            except Exception:
                pass
            stop_ev.wait(0.25)

    guard_th = threading.Thread(target=_guard_loop, daemon=True)
    guard_th.start()

    def agent(aid: int, steps: list[tuple[str, bool]]) -> None:
        nonlocal ok_n, err_n
        fp = project_dir / f"{prefix}_{aid}.lean"
        sess = LeanLspSession(
            project_dir,
            toolchain_dir=toolchain_dir,
            sandbox=sandbox,
            lean_threads=default_threads,
            dependency_build_mode="never",
            init_timeout=hard_timeout_s,
        )
        with lock:
            sessions.append(sess)
        try:
            for idx, (content, expect_ok) in enumerate(steps):
                if abort_ev.is_set():
                    with lock:
                        err_n += 1
                    continue
                fp.write_text(content, encoding="utf-8")
                ts = time.monotonic()
                try:
                    res = sess.check(fp.name, timeout=hard_timeout_s, cancel_check=abort_ev.is_set)
                    dt_ms = (time.monotonic() - ts) * 1000.0
                    with lock:
                        all_lats.append(dt_ms)
                        if idx > 0:
                            warm_lats.append(dt_ms)
                        if res.ok == expect_ok:
                            ok_n += 1
                        else:
                            err_n += 1
                except Exception:
                    with lock:
                        err_n += 1
        finally:
            try:
                sess.force_kill() if abort_ev.is_set() else sess.close()
            except Exception:
                pass
            fp.unlink(missing_ok=True)

    with ThreadPoolExecutor(max_workers=len(plans)) as ex:
        for fut in as_completed([ex.submit(agent, i, s) for i, s in enumerate(plans)]):
            try:
                fut.result()
            except Exception:
                pass
    wall_s = time.monotonic() - t_start
    stop_ev.set()
    guard_th.join(timeout=2.0)
    total = sum(len(p) for p in plans)
    return {
        "system": f"Naive B: {len(plans)} unmanaged lake serve",
        "agents": len(plans),
        "total_checks": total,
        "correct": ok_n,
        "errors": err_n,
        "wall_s": round(wall_s, 2),
        "checks_per_min": round(ok_n / wall_s * 60.0, 1) if wall_s > 0 else 0.0,
        "p50_ms": pct(all_lats, 50),
        "warm_p50_ms": pct(warm_lats, 50),
        "p95_ms": pct(all_lats, 95),
        "warm_p95_ms": pct(warm_lats, 95),
        "peak_pss_gb": round(peak_pss, 3),
        "min_host_avail_gb": round(min_avail, 3),
        "oom_guard_triggered": oom_triggered,
        "timed_out": timed_out,
    }


def _run_lean_server_checks(
    url: str,
    token: str,
    srv_pid: int,
    plans: list[list[tuple[str, bool]]],
    *,
    label: str,
) -> dict[str, Any]:
    lock = threading.Lock()
    all_lats: list[float] = []
    warm_lats: list[float] = []
    lsp_lats: list[float] = []
    warm_lsp_lats: list[float] = []
    ok_n = err_n = 0

    def agent(steps: list[tuple[str, bool]]) -> None:
        nonlocal ok_n, err_n
        cli = LeanServerClient(url=url, token=token, timeout_s=180.0)
        for idx, (content, expect_ok) in enumerate(steps):
            t0 = time.monotonic()
            try:
                res = cli.check("mathlib", content, timeout_s=180.0)
                dt_ms = (time.monotonic() - t0) * 1000.0
                lsp_ms = float(res.get("lsp_elapsed_ms", dt_ms))
                with lock:
                    all_lats.append(dt_ms)
                    lsp_lats.append(lsp_ms)
                    if idx > 0:
                        warm_lats.append(dt_ms)
                        warm_lsp_lats.append(lsp_ms)
                    if bool(res["ok"]) == expect_ok:
                        ok_n += 1
                    else:
                        err_n += 1
            except Exception:
                with lock:
                    err_n += 1

    sampler = SystemSampler(lambda: [srv_pid])
    t0 = time.monotonic()
    with ThreadPoolExecutor(max_workers=len(plans)) as ex:
        for fut in as_completed([ex.submit(agent, s) for s in plans]):
            fut.result()
    wall_s = time.monotonic() - t0
    mem = sampler.stop()
    total = sum(len(p) for p in plans)
    return {
        "system": label,
        "agents": len(plans),
        "total_checks": total,
        "correct": ok_n,
        "errors": err_n,
        "wall_s": round(wall_s, 2),
        "checks_per_min": round(ok_n / wall_s * 60.0, 1) if wall_s > 0 else 0.0,
        "p50_ms": pct(all_lats, 50),
        "lsp_p50_ms": pct(lsp_lats, 50),
        "warm_p50_ms": pct(warm_lats, 50),
        "warm_lsp_p50_ms": pct(warm_lsp_lats, 50),
        "p95_ms": pct(all_lats, 95),
        "warm_p95_ms": pct(warm_lats, 95),
        **mem,
    }


def _warm_lean_server_pool(url: str, token: str, sessions: int, header: str, salt: str) -> float:
    t0 = time.monotonic()
    with ThreadPoolExecutor(max_workers=sessions) as ex:
        def _warm(i: int) -> None:
            cli = LeanServerClient(url=url, token=token, timeout_s=180.0)
            res = cli.check("mathlib", f"{header}\n\ntheorem _warm_{salt}_{i} : True := trivial\n", timeout_s=180.0)
            if not res.get("ok"):
                raise RuntimeError(f"warm-up check failed: {res}")
        for fut in as_completed([ex.submit(_warm, i) for i in range(sessions)]):
            fut.result()
    return time.monotonic() - t0


def run_suite_full_mathlib(args: argparse.Namespace, tag: str, tc_dir: Path, salt: str) -> list[dict[str, Any]]:
    plans = make_full_mathlib_plans(8, 10, salt=salt)
    print("=== Suite 1: Full `import Mathlib` (8 agents x 10 edits = 80 checks, uncached) ===", flush=True)
    with managed_lean_server(
        project_dir=args.project_dir, toolchain_tag=tag, toolchain_dir=tc_dir,
        port=args.port, max_sessions=args.max_sessions, lsp_threads=args.lsp_threads,
        sandbox=args.sandbox, max_session_mem_mb=args.max_session_mem_mb,
    ) as (url, tok, pid, _):
        r_ours = _run_lean_server_checks(
            url, tok, pid, plans,
            label=f"lean-server ({args.max_sessions} warm LSPs x {args.lsp_threads}t)",
        )
    print("lean-server:", json.dumps(r_ours), flush=True)
    r_b = _run_naive_b(args.project_dir, tc_dir, plans, prefix=f"H2HFullB_{salt}")
    print("Naive B:", json.dumps(r_b), flush=True)
    r_a = _run_naive_a(args.project_dir, tc_dir, plans)
    print("Naive A:", json.dumps(r_a), flush=True)
    return [r_a, r_b, r_ours]


def run_suite_scaling_ring(args: argparse.Namespace, tag: str, tc_dir: Path, salt: str) -> list[dict[str, Any]]:
    levels = (8, 16, 24, 32)
    print("=== Suite 2A: `import Mathlib.Tactic.Ring` Scaling (8/16/24/32 agents x 5 edits, uncached) ===", flush=True)
    results: list[dict[str, Any]] = []
    with managed_lean_server(
        project_dir=args.project_dir, toolchain_tag=tag, toolchain_dir=tc_dir,
        port=args.port + 1, max_sessions=args.max_sessions, lsp_threads=args.lsp_threads,
        sandbox=args.sandbox, max_session_mem_mb=args.max_session_mem_mb,
    ) as (url, tok, pid, _):
        for n in levels:
            plans = make_ring_plans(n, 5, salt=salt)
            r = _run_lean_server_checks(url, tok, pid, plans, label=f"lean-server ({args.max_sessions}-session pool)")
            results.append(r)
            print(f"lean-server n={n}:", json.dumps(r), flush=True)
    for n in levels:
        plans = make_ring_plans(n, 5, salt=f"{salt}b")
        r = _run_naive_b(args.project_dir, tc_dir, plans, prefix=f"H2HRingB_{salt}_{n}")
        results.append(r)
        print(f"Naive B n={n}:", json.dumps(r), flush=True)
    return results


def run_suite_scaling_mathlib(args: argparse.Namespace, tag: str, tc_dir: Path, salt: str) -> list[dict[str, Any]]:
    levels = (16, 24, 32)
    print("=== Suite 2B: Full `import Mathlib` Scaling (16/24/32 agents x 4 edits, uncached, OOM-guarded) ===", flush=True)
    results: list[dict[str, Any]] = []
    with managed_lean_server(
        project_dir=args.project_dir, toolchain_tag=tag, toolchain_dir=tc_dir,
        port=args.port + 2, max_sessions=args.max_sessions, lsp_threads=args.lsp_threads,
        sandbox=args.sandbox, max_session_mem_mb=args.max_session_mem_mb,
    ) as (url, tok, pid, _):
        cold_s = _warm_lean_server_pool(url, tok, args.max_sessions, "import Mathlib", salt)
        print(f"lean-server {args.max_sessions}-session cold boot: {cold_s:.2f}s", flush=True)
        for n in levels:
            plans = make_full_mathlib_plans(n, 4, salt=salt)
            r = _run_lean_server_checks(url, tok, pid, plans, label=f"lean-server ({args.max_sessions}-session pool, warm)")
            r["oom_guard_triggered"] = False
            r["timed_out"] = False
            results.append(r)
            print(f"lean-server n={n}:", json.dumps(r), flush=True)

    for n in levels:
        plans = make_full_mathlib_plans(n, 4, salt=f"{salt}b")
        r = _run_naive_b(
            args.project_dir, tc_dir, plans,
            prefix=f"H2HMathlibB_{salt}_{n}",
            min_free_gb=args.min_free_gb,
            hard_timeout_s=args.hard_timeout_s,
        )
        results.append(r)
        print(f"Naive B n={n}:", json.dumps(r), flush=True)
        if r.get("oom_guard_triggered") or r.get("timed_out"):
            print(f"Stopping Naive B escalation at n={n} (oom={r['oom_guard_triggered']}, timeout={r['timed_out']})", flush=True)
            break
    return results


def run_suite_repl_pantograph(args: argparse.Namespace, tag: str, tc_dir: Path, salt: str) -> dict[str, Any]:
    plans = make_cmp_bodies(8, 16, salt=salt)
    workers, threads = args.max_sessions, args.lsp_threads
    print(f"=== Suite 3A/3B: 128 Full-Mathlib Checks + 32 Goal Queries ({workers}w x {threads}t) ===", flush=True)
    checks: list[dict[str, Any]] = []
    goals: list[dict[str, Any]] = []

    with managed_lean_server(
        project_dir=args.project_dir, toolchain_tag=tag, toolchain_dir=tc_dir,
        port=args.port + 3, max_sessions=workers, lsp_threads=threads,
        sandbox=args.sandbox, max_session_mem_mb=args.max_session_mem_mb,
    ) as (url, tok, pid, _):
        cold_s = _warm_lean_server_pool(url, tok, workers, "import Mathlib", salt)
        pss_curve: dict[str, float] = {"0": total_pss_gb([pid])}
        lock = threading.Lock()
        done_n = ok_n = err_n = 0
        lats: list[float] = []
        lsp_lats: list[float] = []
        peak_pss = pss_curve["0"]

        def _ls_agent(steps: list[tuple[str, bool]]) -> None:
            nonlocal done_n, ok_n, err_n, peak_pss
            cli = LeanServerClient(url=url, token=tok, timeout_s=180.0)
            for body, expect_ok in steps:
                t0 = time.monotonic()
                res = cli.check("mathlib", "import Mathlib\n\n" + body, timeout_s=180.0)
                dt_ms = (time.monotonic() - t0) * 1000.0
                with lock:
                    done_n += 1
                    lats.append(dt_ms)
                    lsp_lats.append(float(res.get("lsp_elapsed_ms", dt_ms)))
                    if bool(res["ok"]) == expect_ok:
                        ok_n += 1
                    else:
                        err_n += 1
                    if done_n in (32, 64, 96, 128):
                        p_gb = total_pss_gb([pid])
                        pss_curve[str(done_n)] = p_gb
                        peak_pss = max(peak_pss, p_gb)

        t_w0 = time.monotonic()
        with ThreadPoolExecutor(max_workers=len(plans)) as ex:
            for fut in as_completed([ex.submit(_ls_agent, s) for s in plans]):
                fut.result()
        warm_s = time.monotonic() - t_w0

        cli = LeanServerClient(url=url, token=tok, timeout_s=180.0)
        g_lats: list[float] = []
        for i in range(32):
            c = i + 2
            src = (
                f"import Mathlib\n\n"
                f"theorem goal_{salt}_{i} (x y : Int) : "
                f"(x + {c} * y) ^ 2 = x ^ 2 + {2 * c} * x * y + {c * c} * y ^ 2 := by\n"
                f"  ring\n"
            )
            tg = time.monotonic()
            gres = cli.goal("mathlib", src, line=4, timeout_s=60.0)
            if not gres.get("ok"):
                raise RuntimeError(f"goal query failed: {gres}")
            g_lats.append((time.monotonic() - tg) * 1000.0)

        total = sum(len(p) for p in plans)
        r_ls = {
            "system": f"lean-server ({workers}w x {threads}t, ranged didChange, HTTP+auth)",
            "total_checks": total, "correct": ok_n, "errors": err_n,
            "cold_init_s": round(cold_s, 2), "warm_wall_s": round(warm_s, 2),
            "warm_checks_per_min": round(ok_n / warm_s * 60.0, 1),
            "warm_p50_ms": pct(lats, 50), "warm_lsp_p50_ms": pct(lsp_lats, 50), "warm_p95_ms": pct(lats, 95),
            "pss_curve_gb": pss_curve, "pss_growth_gb": round(pss_curve.get(str(total), peak_pss) - pss_curve["0"], 3),
            "peak_pss_gb": round(peak_pss, 3),
        }
        g_ls = {"system": "lean-server (POST /v1/goal)", "queries": len(g_lats), "p50_ms": pct(g_lats, 50), "p95_ms": pct(g_lats, 95)}
        checks.append(r_ls)
        goals.append(g_ls)
        print("lean-server 3A:", json.dumps(r_ls), flush=True)
        print("lean-server 3B:", json.dumps(g_ls), flush=True)

    if args.repl_bin:
        repl_path = Path(args.repl_bin).expanduser().resolve()
        pool_q: queue.Queue[ReplWorker] = queue.Queue()
        objs: list[ReplWorker] = []
        t0 = time.monotonic()
        with ThreadPoolExecutor(max_workers=workers) as ex:
            def _boot_r() -> ReplWorker:
                w = ReplWorker(args.project_dir, tc_dir, repl_path, threads=threads)
                w.init_mathlib()
                return w
            for fut in as_completed([ex.submit(_boot_r) for _ in range(workers)]):
                w = fut.result()
                objs.append(w)
                pool_q.put(w)
        cold_s = time.monotonic() - t0
        pids = [w.pid for w in objs]
        pss_curve = {"0": total_pss_gb(pids)}
        lock = threading.Lock()
        done_n = ok_n = err_n = 0
        lats = []
        peak_pss = pss_curve["0"]

        def _r_agent(steps: list[tuple[str, bool]]) -> None:
            nonlocal done_n, ok_n, err_n, peak_pss
            for body, expect_ok in steps:
                ts = time.monotonic()
                w = pool_q.get()
                try:
                    got_ok, _ = w.check_body(body)
                    dt_ms = (time.monotonic() - ts) * 1000.0
                finally:
                    pool_q.put(w)
                with lock:
                    done_n += 1
                    lats.append(dt_ms)
                    if got_ok == expect_ok:
                        ok_n += 1
                    else:
                        err_n += 1
                    if done_n in (32, 64, 96, 128):
                        p_gb = total_pss_gb(pids)
                        pss_curve[str(done_n)] = p_gb
                        peak_pss = max(peak_pss, p_gb)

        try:
            t_w0 = time.monotonic()
            with ThreadPoolExecutor(max_workers=len(plans)) as ex:
                for fut in as_completed([ex.submit(_r_agent, s) for s in plans]):
                    fut.result()
            warm_s = time.monotonic() - t_w0
        finally:
            for w in objs:
                w.close()
        total = sum(len(p) for p in plans)
        r_repl = {
            "system": f"leanprover-community/repl ({workers}w x {threads}t, env=0)",
            "total_checks": total, "correct": ok_n, "errors": err_n,
            "cold_init_s": round(cold_s, 2), "warm_wall_s": round(warm_s, 2),
            "warm_checks_per_min": round(ok_n / warm_s * 60.0, 1),
            "warm_p50_ms": pct(lats, 50), "warm_p95_ms": pct(lats, 95),
            "pss_curve_gb": pss_curve, "pss_growth_gb": round(pss_curve.get(str(total), peak_pss) - pss_curve["0"], 3),
            "peak_pss_gb": round(peak_pss, 3),
        }
        checks.append(r_repl)
        print("repl 3A:", json.dumps(r_repl), flush=True)
    else:
        print("note: skipping leanprover-community/repl (pass --repl-bin PATH to include)", flush=True)

    if args.pantograph_bin:
        panto_path = Path(args.pantograph_bin).expanduser().resolve()
        pool_q_p: queue.Queue[PantographWorker] = queue.Queue()
        objs_p: list[PantographWorker] = []
        t0 = time.monotonic()
        with ThreadPoolExecutor(max_workers=workers) as ex:
            def _boot_p() -> PantographWorker:
                w = PantographWorker(args.project_dir, tc_dir, panto_path, ["Mathlib"], threads=threads)
                w.wait_ready()
                return w
            for fut in as_completed([ex.submit(_boot_p) for _ in range(workers)]):
                w = fut.result()
                objs_p.append(w)
                pool_q_p.put(w)
        cold_s = time.monotonic() - t0
        pids = [w.pid for w in objs_p]
        pss_curve = {"0": total_pss_gb(pids)}
        lock = threading.Lock()
        done_n = ok_n = err_n = 0
        lats = []
        peak_pss = pss_curve["0"]

        def _p_agent(steps: list[tuple[str, bool]]) -> None:
            nonlocal done_n, ok_n, err_n, peak_pss
            for body, expect_ok in steps:
                ts = time.monotonic()
                w = pool_q_p.get()
                try:
                    got_ok, _ = w.check_body(body)
                    dt_ms = (time.monotonic() - ts) * 1000.0
                finally:
                    pool_q_p.put(w)
                with lock:
                    done_n += 1
                    lats.append(dt_ms)
                    if got_ok == expect_ok:
                        ok_n += 1
                    else:
                        err_n += 1
                    if done_n in (32, 64, 96, 128):
                        p_gb = total_pss_gb(pids)
                        pss_curve[str(done_n)] = p_gb
                        peak_pss = max(peak_pss, p_gb)

        p_goal_lats: list[float] = []
        try:
            t_w0 = time.monotonic()
            with ThreadPoolExecutor(max_workers=len(plans)) as ex:
                for fut in as_completed([ex.submit(_p_agent, s) for s in plans]):
                    fut.result()
            warm_s = time.monotonic() - t_w0
            w0 = objs_p[0]
            for i in range(32):
                c = i + 2
                tg = time.monotonic()
                s0 = w0.send("goal.start", {"expr": f"forall (x y : Int), (x + {c} * y) ^ 2 = x ^ 2 + {2 * c} * x * y + {c * c} * y ^ 2"})
                s1 = w0.send("goal.tactic", {"stateId": s0["stateId"], "goalId": 0, "tactic": "intro x y; ring"})
                if s1.get("goals") != []:
                    raise RuntimeError(f"unexpected Pantograph tactic result: {s1}")
                p_goal_lats.append((time.monotonic() - tg) * 1000.0)
        finally:
            for w in objs_p:
                w.close()
        total = sum(len(p) for p in plans)
        r_panto = {
            "system": f"Pantograph ({workers}w x {threads}t, frontend.process, inheritEnv=false)",
            "total_checks": total, "correct": ok_n, "errors": err_n,
            "cold_init_s": round(cold_s, 2), "warm_wall_s": round(warm_s, 2),
            "warm_checks_per_min": round(ok_n / warm_s * 60.0, 1),
            "warm_p50_ms": pct(lats, 50), "warm_p95_ms": pct(lats, 95),
            "pss_curve_gb": pss_curve, "pss_growth_gb": round(pss_curve.get(str(total), peak_pss) - pss_curve["0"], 3),
            "peak_pss_gb": round(peak_pss, 3),
        }
        g_panto = {"system": "Pantograph (goal.start + goal.tactic)", "queries": len(p_goal_lats), "p50_ms": pct(p_goal_lats, 50), "p95_ms": pct(p_goal_lats, 95)}
        checks.append(r_panto)
        goals.append(g_panto)
        print("Pantograph 3A:", json.dumps(r_panto), flush=True)
        print("Pantograph 3B:", json.dumps(g_panto), flush=True)
    else:
        print("note: skipping Pantograph (pass --pantograph-bin PATH to include)", flush=True)

    return {"checks": checks, "goals": goals}


def run_suite_longfile(args: argparse.Namespace, tag: str, tc_dir: Path, salt: str) -> list[dict[str, Any]]:
    n_agents = args.max_sessions
    plans = make_longfile_plans(n_agents, 8, salt=salt)
    print(f"=== Suite 3C: Iterative 25-Theorem File Editing ({n_agents} agents x 8 edits = {n_agents * 8} checks) ===", flush=True)
    results: list[dict[str, Any]] = []

    with managed_lean_server(
        project_dir=args.project_dir, toolchain_tag=tag, toolchain_dir=tc_dir,
        port=args.port + 4, max_sessions=n_agents, lsp_threads=args.lsp_threads,
        sandbox=args.sandbox, max_session_mem_mb=args.max_session_mem_mb,
    ) as (url, tok, _, _):
        with ThreadPoolExecutor(max_workers=n_agents) as ex:
            def _warm_ws(aid: int) -> None:
                cli = LeanServerClient(url=url, token=tok, timeout_s=180.0)
                ws = f"lf-{salt}-{aid}"
                cli.sync(ws, "mathlib", {"Work.lean": "import Mathlib\n\n" + plans[aid][0][0]}, full=True)
                res = cli.ws_check(ws, ["Work.lean"], timeout_s=180.0)
                if bool(res["ok"]) != plans[aid][0][1]:
                    raise RuntimeError(f"workspace warm check mismatch: {res}")
            for fut in as_completed([ex.submit(_warm_ws, i) for i in range(n_agents)]):
                fut.result()

        warm_lats: list[float] = []
        ok_n = err_n = 0
        lock = threading.Lock()

        def _ws_agent(aid: int, steps: list[tuple[str, bool]]) -> None:
            nonlocal ok_n, err_n
            cli = LeanServerClient(url=url, token=tok, timeout_s=180.0)
            ws = f"lf-{salt}-{aid}"
            for idx, (body, expect_ok) in enumerate(steps):
                t0 = time.monotonic()
                cli.sync(ws, "mathlib", {"Work.lean": "import Mathlib\n\n" + body}, full=False)
                res = cli.ws_check(ws, ["Work.lean"], timeout_s=180.0)
                dt_ms = (time.monotonic() - t0) * 1000.0
                with lock:
                    if idx > 0:
                        warm_lats.append(dt_ms)
                    if bool(res["ok"]) == expect_ok:
                        ok_n += 1
                    else:
                        err_n += 1

        t0 = time.monotonic()
        with ThreadPoolExecutor(max_workers=n_agents) as ex:
            for fut in as_completed([ex.submit(_ws_agent, i, s) for i, s in enumerate(plans)]):
                fut.result()
        wall_s = time.monotonic() - t0
        r_ls = {
            "system": "lean-server (workspace ranged didChange)",
            "correct": ok_n, "total": sum(len(p) for p in plans),
            "wall_s": round(wall_s, 2), "warm_edit_p50_ms": pct(warm_lats, 50), "warm_edit_p95_ms": pct(warm_lats, 95),
        }
        results.append(r_ls)
        print("lean-server 3C:", json.dumps(r_ls), flush=True)

    if args.repl_bin:
        repl_path = Path(args.repl_bin).expanduser().resolve()
        with ThreadPoolExecutor(max_workers=n_agents) as ex:
            def _boot_r() -> ReplWorker:
                w = ReplWorker(args.project_dir, tc_dir, repl_path, threads=args.lsp_threads)
                w.init_mathlib()
                return w
            workers_r = [f.result() for f in [ex.submit(_boot_r) for _ in range(n_agents)]]
        warm_lats = []
        ok_n = err_n = 0
        lock = threading.Lock()
        try:
            def _r_agent(aid: int, steps: list[tuple[str, bool]]) -> None:
                nonlocal ok_n, err_n
                w = workers_r[aid]
                for idx, (body, expect_ok) in enumerate(steps):
                    got_ok, dt_ms = w.check_body(body)
                    with lock:
                        if idx > 0:
                            warm_lats.append(dt_ms)
                        if got_ok == expect_ok:
                            ok_n += 1
                        else:
                            err_n += 1
            t0 = time.monotonic()
            with ThreadPoolExecutor(max_workers=n_agents) as ex:
                for fut in as_completed([ex.submit(_r_agent, i, s) for i, s in enumerate(plans)]):
                    fut.result()
            wall_s = time.monotonic() - t0
        finally:
            for w in workers_r:
                w.close()
        r_repl = {
            "system": "leanprover-community/repl (env=0, full re-elab)",
            "correct": ok_n, "total": sum(len(p) for p in plans),
            "wall_s": round(wall_s, 2), "warm_edit_p50_ms": pct(warm_lats, 50), "warm_edit_p95_ms": pct(warm_lats, 95),
        }
        results.append(r_repl)
        print("repl 3C:", json.dumps(r_repl), flush=True)
    else:
        print("note: skipping leanprover-community/repl (pass --repl-bin PATH to include)", flush=True)

    if args.pantograph_bin:
        panto_path = Path(args.pantograph_bin).expanduser().resolve()
        with ThreadPoolExecutor(max_workers=n_agents) as ex:
            def _boot_p() -> PantographWorker:
                w = PantographWorker(args.project_dir, tc_dir, panto_path, ["Mathlib"], threads=args.lsp_threads)
                w.wait_ready()
                return w
            workers_p = [f.result() for f in [ex.submit(_boot_p) for _ in range(n_agents)]]
        warm_lats = []
        ok_n = err_n = 0
        lock = threading.Lock()
        try:
            def _p_agent(aid: int, steps: list[tuple[str, bool]]) -> None:
                nonlocal ok_n, err_n
                w = workers_p[aid]
                for idx, (body, expect_ok) in enumerate(steps):
                    got_ok, dt_ms = w.check_body(body)
                    with lock:
                        if idx > 0:
                            warm_lats.append(dt_ms)
                        if got_ok == expect_ok:
                            ok_n += 1
                        else:
                            err_n += 1
            t0 = time.monotonic()
            with ThreadPoolExecutor(max_workers=n_agents) as ex:
                for fut in as_completed([ex.submit(_p_agent, i, s) for i, s in enumerate(plans)]):
                    fut.result()
            wall_s = time.monotonic() - t0
        finally:
            for w in workers_p:
                w.close()
        r_panto = {
            "system": "Pantograph (frontend.process, inheritEnv=false)",
            "correct": ok_n, "total": sum(len(p) for p in plans),
            "wall_s": round(wall_s, 2), "warm_edit_p50_ms": pct(warm_lats, 50), "warm_edit_p95_ms": pct(warm_lats, 95),
        }
        results.append(r_panto)
        print("Pantograph 3C:", json.dumps(r_panto), flush=True)
    else:
        print("note: skipping Pantograph (pass --pantograph-bin PATH to include)", flush=True)

    return results


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="head_to_head.py",
        description="Reproducible head-to-head benchmarks for lean-server vs Naive A/B, repl, and Pantograph.",
    )
    p.add_argument(
        "--suite",
        choices=("full-mathlib", "scaling-ring", "scaling-mathlib", "repl-pantograph", "longfile", "all"),
        default="full-mathlib",
        help="Benchmark suite to execute (default: full-mathlib)",
    )
    p.add_argument("--project-dir", required=True, type=Path, help="Path to Lean 4 / Mathlib project directory")
    p.add_argument("--toolchain-dir", default=None, help="Path to Lean toolchain dir (auto-detected via elan if omitted)")
    p.add_argument("--lean-server-bin", default=None, help="Path to lean-server binary (auto-detected if omitted)")
    p.add_argument("--repl-bin", default=None, help="Path to leanprover-community/repl binary (for repl-pantograph/longfile)")
    p.add_argument("--pantograph-bin", default=None, help="Path to Pantograph repl binary (for repl-pantograph/longfile)")
    p.add_argument("--max-sessions", type=int, default=4, help="Warm LSP sessions / competitor workers (default: 4)")
    p.add_argument("--lsp-threads", type=int, default=2, help="Lean threads per worker/session (default: 2)")
    p.add_argument("--sandbox", choices=("auto", "bwrap", "direct"), default="auto", help="Sandbox mode for lean-server (default: auto)")
    p.add_argument("--max-session-mem-mb", type=int, default=6144, help="PSS recycle threshold per session in MB (default: 6144)")
    p.add_argument("--min-free-gb", type=float, default=5.0, help="OOM-guard floor in GB for Naive B scaling (default: 5.0)")
    p.add_argument("--hard-timeout-s", type=float, default=130.0, help="Hard wall timeout in seconds for Naive B scaling (default: 130.0)")
    p.add_argument("--port", type=int, default=18501, help="Base TCP port for temporary lean-server instances (default: 18501)")
    p.add_argument("--json-out", default=None, type=Path, help="Optional path to write full JSON benchmark results")
    return p


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    args.project_dir = args.project_dir.expanduser().resolve()
    if not args.project_dir.is_dir():
        raise SystemExit(f"error: project directory does not exist: {args.project_dir}")
    if args.lean_server_bin:
        os.environ["LEAN_SERVER_BIN"] = args.lean_server_bin
    tag, tc_dir = resolve_toolchain_dir(args.project_dir, args.toolchain_dir)
    salt = uuid.uuid4().hex[:6]

    suites = (
        ("full-mathlib", "scaling-ring", "scaling-mathlib", "repl-pantograph", "longfile")
        if args.suite == "all"
        else (args.suite,)
    )
    report: dict[str, Any] = {
        "toolchain": tag,
        "project_dir": str(args.project_dir),
        "max_sessions": args.max_sessions,
        "lsp_threads": args.lsp_threads,
        "ephemeral_cache_size": 0,
        "salt": salt,
        "suites": {},
    }
    for suite in suites:
        if suite == "full-mathlib":
            report["suites"][suite] = run_suite_full_mathlib(args, tag, tc_dir, salt)
        elif suite == "scaling-ring":
            report["suites"][suite] = run_suite_scaling_ring(args, tag, tc_dir, salt)
        elif suite == "scaling-mathlib":
            report["suites"][suite] = run_suite_scaling_mathlib(args, tag, tc_dir, salt)
        elif suite == "repl-pantograph":
            report["suites"][suite] = run_suite_repl_pantograph(args, tag, tc_dir, salt)
        elif suite == "longfile":
            report["suites"][suite] = run_suite_longfile(args, tag, tc_dir, salt)

    if args.json_out:
        out_path = args.json_out.expanduser().resolve()
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
        print(f"Wrote JSON report to {out_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
