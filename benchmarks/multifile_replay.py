#!/usr/bin/env python3
"""Multi-file interdependent Mathlib library benchmark for `lean-server`.

Replays an identical, causally-ordered 3-phase multi-file library development
trace (with realistic edit -> error -> goal -> fix -> build -> publish cycles
and deterministic inter-request think times) across:

  1. `lean-server` (pooled warm LSPs, isolated workspaces, promoted snapshots)
  2. `native-worktrees` (git worktree + persistent `lake serve` per agent,
     shared prebuilt Mathlib `.lake/packages` and `.lake/build` propagation)
  3. `native-subprocess` (bounded `lake env lean` worker pool sharing prebuilt
     Mathlib `.lake/packages`, never OOMs; reports LSP goal fallback count)

All runs disable `lean-server`'s ephemeral content-hash cache and use unique
salted declarations. Final produced libraries are independently verified in a
fresh directory with `lake build` and `Lean.collectAxioms`.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import contextmanager
from dataclasses import dataclass
import json
import math
import os
from pathlib import Path
import random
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
    WATCHED_FILE_CHANGED,
    WATCHED_FILE_CREATED,
    parse_axioms_output,
    read_host_memory_bytes,
    read_process_tree_pss_bytes,
    read_toolchain_tag,
    render_axioms_driver,
    resolve_lean_server_bin,
)


def pct(vals: Sequence[float], q: float) -> float:
    if not vals:
        return 0.0
    ordered = sorted(vals)
    idx = max(0, min(len(ordered) - 1, math.ceil((q / 100.0) * len(ordered)) - 1))
    return round(ordered[idx], 1)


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
    raise SystemExit(f"error: cannot locate Lean toolchain {tag!r} for {project_dir}")


class SystemSampler:
    def __init__(self, pid_fn: Callable[[], Sequence[int]], interval_s: float = 0.25) -> None:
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


# ---------------------------------------------------------------------------
# Multi-file interdependent workload generator (deterministic per seed + n)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Step:
    kind: str  # "check" or "goal"
    rel_file: str
    content: str
    expected_ok: bool
    goal_line: int = 0
    think_s: float = 0.0


def _core_alg_v1(salt: str) -> list[Step]:
    rel = "BenchLib/CoreAlg.lean"
    bad1 = f"""import Mathlib
import BenchLib.Base

namespace BenchLib

def affineComp_{salt} (a₁ b₁ a₂ b₂ : ℤ) : ℤ × ℤ := (a₁ * a₂, a₁ * b₂ + b₁)

lemma scaleShift_comp_{salt} (a₁ b₁ a₂ b₂ x : ℤ) :
    scaleShift a₁ b₁ (scaleShift a₂ b₂ x) =
      scaleShift (affineComp_{salt} a₁ b₁ a₂ b₂).1 (affineComp_{salt} a₁ b₁ a₂ b₂).2 x := by
  simp [scaleShift, affineComp_{salt}]
  ring

lemma scaleShift_add_{salt} (a b x y : ℤ) :
    scaleShift a b (x + y) = scaleShift a b x + a * y + 1 := by
  simp [scaleShift]
  ring

end BenchLib
"""
    bad2 = f"""import Mathlib
import BenchLib.Base

namespace BenchLib

def affineComp_{salt} (a₁ b₁ a₂ b₂ : ℤ) : ℤ × ℤ := (a₁ * a₂, a₁ * b₂ + b₁)

lemma scaleShift_comp_{salt} (a₁ b₁ a₂ b₂ x : ℤ) :
    scaleShift a₁ b₁ (scaleShift a₂ b₂ x) =
      scaleShift (affineComp_{salt} a₁ b₁ a₂ b₂).1 (affineComp_{salt} a₁ b₁ a₂ b₂).2 x := by
  simp [scaleShift, affineComp_{salt}]
  ring

lemma scaleShift_add_{salt} (a b x y : ℤ) :
    scaleShift a b (x + y) = scaleShift a b x + a * y := by
  simp [scaleShift]
  omega

end BenchLib
"""
    good = f"""import Mathlib
import BenchLib.Base

namespace BenchLib

def affineComp_{salt} (a₁ b₁ a₂ b₂ : ℤ) : ℤ × ℤ := (a₁ * a₂, a₁ * b₂ + b₁)

lemma scaleShift_comp_{salt} (a₁ b₁ a₂ b₂ x : ℤ) :
    scaleShift a₁ b₁ (scaleShift a₂ b₂ x) =
      scaleShift (affineComp_{salt} a₁ b₁ a₂ b₂).1 (affineComp_{salt} a₁ b₁ a₂ b₂).2 x := by
  simp [scaleShift, affineComp_{salt}]
  ring

lemma scaleShift_add_{salt} (a b x y : ℤ) :
    scaleShift a b (x + y) = scaleShift a b x + a * y := by
  simp [scaleShift]
  ring

lemma affineComp_assoc_{salt} (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) :
    affineComp_{salt} (affineComp_{salt} a₁ b₁ a₂ b₂).1 (affineComp_{salt} a₁ b₁ a₂ b₂).2 a₃ b₃ =
      affineComp_{salt} a₁ b₁ (affineComp_{salt} a₂ b₂ a₃ b₃).1 (affineComp_{salt} a₂ b₂ a₃ b₃).2 := by
  simp [affineComp_{salt}]
  constructor <;> ring

lemma scaleShift_sub_{salt} (a b x y : ℤ) :
    scaleShift a b x - scaleShift a b y = a * (x - y) := by
  simp [scaleShift]
  ring

end BenchLib
"""
    return [
        Step("check", rel, bad1, False, think_s=0.0),
        Step("goal", rel, bad1, True, goal_line=17, think_s=0.4),
        Step("check", rel, bad2, False, think_s=0.6),
        Step("check", rel, good, True, think_s=0.6),
    ]


def _core_order_v1(salt: str) -> list[Step]:
    rel = "BenchLib/CoreOrder.lean"
    bad1 = f"""import Mathlib
import BenchLib.Base

namespace BenchLib

lemma scaleShift_mono_{salt} {{a b x y : ℤ}} (ha : 0 ≤ a) (hxy : x ≤ y) :
    scaleShift a b x ≤ scaleShift a b y := by
  simp only [scaleShift]
  linarith

end BenchLib
"""
    bad2 = f"""import Mathlib
import BenchLib.Base

namespace BenchLib

lemma scaleShift_mono_{salt} {{a b x y : ℤ}} (ha : 0 ≤ a) (hxy : x ≤ y) :
    scaleShift a b x ≤ scaleShift a b y := by
  simp only [scaleShift]
  nlinarith

lemma scaleShift_strictMono_{salt} {{a b x y : ℤ}} (ha : 0 < a) (hxy : x < y) :
    scaleShift a b x + 1 < scaleShift a b y := by
  simp only [scaleShift]
  nlinarith

end BenchLib
"""
    good = f"""import Mathlib
import BenchLib.Base

namespace BenchLib

lemma scaleShift_mono_{salt} {{a b x y : ℤ}} (ha : 0 ≤ a) (hxy : x ≤ y) :
    scaleShift a b x ≤ scaleShift a b y := by
  simp only [scaleShift]
  nlinarith

lemma scaleShift_strictMono_{salt} {{a b x y : ℤ}} (ha : 0 < a) (hxy : x < y) :
    scaleShift a b x < scaleShift a b y := by
  simp only [scaleShift]
  nlinarith

lemma scaleShift_nonneg_{salt} {{a b x : ℤ}} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    0 ≤ scaleShift a b x := by
  simp only [scaleShift]
  nlinarith

lemma scaleShift_bound_{salt} {{a b x u : ℤ}} (ha : 0 ≤ a) (hxu : x ≤ u) :
    scaleShift a b x ≤ a * u + b := by
  simp only [scaleShift]
  nlinarith

end BenchLib
"""
    return [
        Step("check", rel, bad1, False, think_s=0.2),
        Step("goal", rel, bad1, True, goal_line=9, think_s=0.4),
        Step("check", rel, bad2, False, think_s=0.6),
        Step("check", rel, good, True, think_s=0.6),
    ]


def _prep_steps(agent_idx: int, salt: str, rng: random.Random) -> list[Step]:
    rel = f"BenchLib/Prep_{agent_idx}.lean"
    c = agent_idx + 2
    bad = f"""import Mathlib
import BenchLib.Base

namespace BenchLib

lemma prep_shift_{salt}_{agent_idx} (x : ℤ) :
    scaleShift {c} {c + 1} x = {c} * x + {c + 2} := by
  simp [scaleShift]
  ring

end BenchLib
"""
    good = f"""import Mathlib
import BenchLib.Base

namespace BenchLib

lemma prep_shift_{salt}_{agent_idx} (x : ℤ) :
    scaleShift {c} {c + 1} x = {c} * x + {c + 1} := by
  simp [scaleShift]

lemma prep_zero_{salt}_{agent_idx} :
    scaleShift {c} {c + 1} 0 = {c + 1} := by
  exact scaleShift_zero {c} {c + 1}

end BenchLib
"""
    return [
        Step("check", rel, bad, False, think_s=round(rng.uniform(0.3, 1.2), 2)),
        Step("check", rel, good, True, think_s=round(rng.uniform(0.5, 1.5), 2)),
    ]


def _ext_v1_steps(agent_idx: int, salt: str, rng: random.Random) -> list[Step]:
    rel = f"BenchLib/Ext_{agent_idx}.lean"
    k = 2 * agent_idx + 3
    m = 3 * agent_idx + 5
    bad1 = f"""import Mathlib
import BenchLib.CoreAlg
import BenchLib.CoreOrder

namespace BenchLib

lemma ext_comp_{salt}_{agent_idx} (x : ℤ) :
    scaleShift {k} {m} (scaleShift 2 1 x) = scaleShift {2 * k} {k + m + 1} x := by
  rw [scaleShift_comp_{salt}]
  simp only [affineComp_{salt}, scaleShift]
  ring

end BenchLib
"""
    good1 = f"""import Mathlib
import BenchLib.CoreAlg
import BenchLib.CoreOrder

namespace BenchLib

lemma ext_comp_{salt}_{agent_idx} (x : ℤ) :
    scaleShift {k} {m} (scaleShift 2 1 x) = scaleShift {2 * k} {k + m} x := by
  rw [scaleShift_comp_{salt}]
  simp only [affineComp_{salt}, scaleShift]
  ring

lemma ext_mono_{salt}_{agent_idx} {{x y : ℤ}} (h : x ≤ y) :
    scaleShift {k} {m} x ≤ scaleShift {k} {m} y := by
  exact scaleShift_mono_{salt} (by omega) h

end BenchLib
"""
    good2 = (
        good1.replace("end BenchLib", "").rstrip()
        + f"""

lemma ext_step_bound_{salt}_{agent_idx} {{x y : ℤ}} (h : x ≤ y) :
    scaleShift {k} {m} (x + 1) ≤ {k} * (y + 1) + {m} := by
  have h1 : x + 1 ≤ y + 1 := by omega
  exact scaleShift_bound_{salt} (by omega) h1

lemma ext_nonneg_{salt}_{agent_idx} {{x : ℤ}} (hx : 0 ≤ x) :
    0 ≤ scaleShift {k} {m} x := by
  exact scaleShift_nonneg_{salt} (by omega) (by omega) hx

end BenchLib
"""
    )
    return [
        Step("check", rel, bad1, False, think_s=round(rng.uniform(0.2, 1.2), 2)),
        Step("goal", rel, bad1, True, goal_line=11, think_s=round(rng.uniform(0.3, 0.9), 2)),
        Step("check", rel, good1, True, think_s=round(rng.uniform(0.5, 1.4), 2)),
        Step("check", rel, good2, True, think_s=round(rng.uniform(0.5, 1.4), 2)),
    ]


def _core_alg_v2(salt: str) -> list[Step]:
    rel = "BenchLib/CoreAlg.lean"
    base_v1 = _core_alg_v1(salt)[-1].content.replace("end BenchLib", "").rstrip()
    bad = (
        base_v1
        + f"""

def quadShift_{salt} (a b c x : ℤ) : ℤ := a * x ^ 2 + b * x + c

lemma quadShift_ge_{salt} {{a b c x : ℤ}} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    c + 1 ≤ quadShift_{salt} a b c x := by
  simp only [quadShift_{salt}]
  nlinarith [sq_nonneg x]

end BenchLib
"""
    )
    good = (
        base_v1
        + f"""

def quadShift_{salt} (a b c x : ℤ) : ℤ := a * x ^ 2 + b * x + c

lemma quadShift_zero_{salt} (a b c : ℤ) : quadShift_{salt} a b c 0 = c := by
  simp [quadShift_{salt}]

lemma quadShift_ge_{salt} {{a b c x : ℤ}} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    c ≤ quadShift_{salt} a b c x := by
  simp only [quadShift_{salt}]
  nlinarith [sq_nonneg x]

end BenchLib
"""
    )
    return [
        Step("check", rel, bad, False, think_s=0.3),
        Step("check", rel, good, True, think_s=0.5),
    ]


def _ext_v2_steps(agent_idx: int, salt: str, v1_final: str, rng: random.Random) -> list[Step]:
    rel = f"BenchLib/Ext_{agent_idx}.lean"
    k = 2 * agent_idx + 3
    m = 3 * agent_idx + 5
    stem = v1_final.replace("end BenchLib", "").rstrip()
    bad = (
        stem
        + f"""

lemma ext_quad_lower_{salt}_{agent_idx} {{x : ℤ}} (hx : 0 ≤ x) :
    {m + 1} ≤ quadShift_{salt} {k} 1 {m} x := by
  exact quadShift_ge_{salt} (by omega) (by omega) hx

end BenchLib
"""
    )
    good = (
        stem
        + f"""

lemma ext_quad_lower_{salt}_{agent_idx} {{x : ℤ}} (hx : 0 ≤ x) :
    {m} ≤ quadShift_{salt} {k} 1 {m} x := by
  exact quadShift_ge_{salt} (by omega) (by omega) hx

end BenchLib
"""
    )
    return [
        Step("check", rel, bad, False, think_s=round(rng.uniform(0.2, 1.0), 2)),
        Step("check", rel, good, True, think_s=round(rng.uniform(0.4, 1.2), 2)),
    ]


def build_workload(n_agents: int, salt: str, seed: int) -> dict[str, Any]:
    rng = random.Random(seed + n_agents * 1009)
    core_alg_v1 = _core_alg_v1(salt)
    core_order_v1 = _core_order_v1(salt)
    preps = {i: _prep_steps(i, salt, rng) for i in range(2, n_agents)}
    exts_v1 = {i: _ext_v1_steps(i, salt, rng) for i in range(n_agents)}
    core_alg_v2 = _core_alg_v2(salt)
    exts_v2 = {i: _ext_v2_steps(i, salt, exts_v1[i][-1].content, rng) for i in range(n_agents)}
    return {
        "n_agents": n_agents,
        "salt": salt,
        "core_alg_v1": core_alg_v1,
        "core_order_v1": core_order_v1,
        "preps": preps,
        "exts_v1": exts_v1,
        "core_alg_v2": core_alg_v2,
        "exts_v2": exts_v2,
    }


def _copy_dir_fast(src: Path, dst: Path) -> None:
    if dst.exists() or dst.is_symlink():
        if dst.is_dir() and not dst.is_symlink():
            shutil.rmtree(dst)
        else:
            dst.unlink()
    proc = subprocess.run(
        ["cp", "-a", "--reflink=auto", str(src), str(dst)],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        check=False,
    )
    if proc.returncode != 0:
        shutil.copytree(src, dst, symlinks=True)


def _run_lake_env(
    cwd: Path,
    toolchain_dir: Path,
    args: Sequence[str],
    *,
    timeout_s: float = 180.0,
    lean_threads: int | None = None,
) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    tc_bin = str(toolchain_dir / "bin")
    env["PATH"] = f"{tc_bin}:{env.get('PATH', '')}"
    if lean_threads is not None:
        env["LEAN_NUM_THREADS"] = str(lean_threads)
    return subprocess.run(
        [str(toolchain_dir / "bin" / "lake"), *args],
        cwd=str(cwd),
        env=env,
        text=True,
        capture_output=True,
        timeout=timeout_s,
        check=False,
    )


def _check_axioms_local(
    cwd: Path,
    toolchain_dir: Path,
    module: str,
    declarations: Sequence[str],
    *,
    timeout_s: float = 90.0,
) -> dict[str, Any]:
    driver = render_axioms_driver(module, declarations)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(cwd), delete=False, encoding="utf-8") as tf:
        tf.write(driver)
        drv_path = Path(tf.name)
    try:
        proc = _run_lake_env(cwd, toolchain_dir, ["env", "lean", str(drv_path)], timeout_s=timeout_s)
        if proc.returncode != 0:
            return {"ok": False, "error": (proc.stderr or proc.stdout)[-400:]}
        parsed = parse_axioms_output(proc.stdout, declarations, module=module)
        all_clean = all(r.get("clean") for r in parsed.values())
        return {"ok": all_clean, "declarations": parsed}
    finally:
        drv_path.unlink(missing_ok=True)


def verify_final_library_independently(
    base_project: Path,
    toolchain_dir: Path,
    final_files: dict[str, str],
    salt: str,
    n_agents: int,
) -> dict[str, Any]:
    """Fresh standalone `lake build` + `Lean.collectAxioms` outside both backends."""
    t0 = time.monotonic()
    tmp = Path(tempfile.mkdtemp(prefix="bench-indep-verify-"))
    try:
        for cfg in ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"):
            if (base_project / cfg).is_file():
                shutil.copy2(base_project / cfg, tmp / cfg)
        (tmp / ".lake").mkdir(parents=True, exist_ok=True)
        os.symlink((base_project / ".lake" / "packages").resolve(), tmp / ".lake" / "packages")
        if (base_project / ".lake" / "build").is_dir():
            _copy_dir_fast(base_project / ".lake" / "build", tmp / ".lake" / "build")
        if (base_project / "BenchLib").is_dir():
            shutil.copytree(base_project / "BenchLib", tmp / "BenchLib")
        for rel, content in final_files.items():
            target = tmp / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(content, encoding="utf-8")
        imports = ["import BenchLib.Base", "import BenchLib.CoreAlg", "import BenchLib.CoreOrder"]
        imports.extend(f"import BenchLib.Ext_{i}" for i in range(n_agents))
        (tmp / "BenchLib.lean").write_text("\n".join(imports) + "\n", encoding="utf-8")

        build_proc = _run_lake_env(tmp, toolchain_dir, ["build", "BenchLib"], timeout_s=300.0)
        if build_proc.returncode != 0:
            return {
                "ok": False,
                "elapsed_s": round(time.monotonic() - t0, 2),
                "error": (build_proc.stderr or build_proc.stdout)[-600:],
            }
        ax_core = _check_axioms_local(
            tmp,
            toolchain_dir,
            "BenchLib.CoreAlg",
            [f"BenchLib.scaleShift_comp_{salt}", f"BenchLib.quadShift_ge_{salt}"],
        )
        sample_exts = sorted({0, n_agents // 2, n_agents - 1})
        ax_exts = {}
        for idx in sample_exts:
            ax_exts[f"Ext_{idx}"] = _check_axioms_local(
                tmp,
                toolchain_dir,
                f"BenchLib.Ext_{idx}",
                [f"BenchLib.ext_comp_{salt}_{idx}", f"BenchLib.ext_quad_lower_{salt}_{idx}"],
            )
        all_ok = bool(ax_core.get("ok")) and all(v.get("ok") for v in ax_exts.values())
        return {
            "ok": all_ok,
            "elapsed_s": round(time.monotonic() - t0, 2),
            "modules_built": len(imports),
            "axioms_core_ok": bool(ax_core.get("ok")),
            "axioms_ext_sample_ok": all(v.get("ok") for v in ax_exts.values()),
        }
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


# ---------------------------------------------------------------------------
# Backend 1: math-ai-lean-server
# ---------------------------------------------------------------------------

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
) -> Iterator[tuple[str, str, int]]:
    work_dir = Path(tempfile.mkdtemp(prefix="lean-server-mf-"))
    token = f"mf-{uuid.uuid4().hex}"
    tok_file = work_dir / "token"
    tok_file.write_text(token + "\n", encoding="utf-8")
    url = f"http://127.0.0.1:{port}"
    log_f = open(work_dir / "server.log", "w", encoding="utf-8")
    srv = subprocess.Popen(
        [
            resolve_lean_server_bin(lean_server_bin), "serve",
            "--host", "127.0.0.1",
            "--port", str(port),
            "--project", f"benchlib={project_dir}",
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
        cli = LeanServerClient(url=url, token=token, timeout_s=15.0)
        for _ in range(120):
            if srv.poll() is not None:
                log_f.flush()
                tail = (work_dir / "server.log").read_text(encoding="utf-8", errors="replace")[-1000:]
                raise RuntimeError(f"lean-server exited early (rc={srv.returncode}):\n{tail}")
            try:
                if cli.health().get("ok"):
                    break
            except Exception:
                time.sleep(0.2)
        else:
            raise RuntimeError("lean-server did not become healthy in time")
        yield url, token, srv.pid
    finally:
        srv.terminate()
        try:
            srv.wait(timeout=10.0)
        except subprocess.TimeoutExpired:
            srv.kill()
            srv.wait(timeout=5.0)
        log_f.close()
        shutil.rmtree(work_dir, ignore_errors=True)


def run_lean_server(
    workload: dict[str, Any],
    *,
    project_dir: Path,
    toolchain_tag: str,
    toolchain_dir: Path,
    port: int,
    max_sessions: int,
    lsp_threads: int,
    sandbox: str,
    max_session_mem_mb: int,
    think_scale: float,
    step_timeout_s: float,
    lean_server_bin: str | None = None,
) -> dict[str, Any]:
    n = workload["n_agents"]
    salt = workload["salt"]
    check_ms: list[float] = []
    lsp_ms: list[float] = []
    goal_ms: list[float] = []
    ops_total = 0
    ops_correct = 0
    errors: list[str] = []
    lock = threading.Lock()

    t_all = time.monotonic()
    with managed_lean_server(
        project_dir=project_dir,
        toolchain_tag=toolchain_tag,
        toolchain_dir=toolchain_dir,
        port=port,
        max_sessions=max_sessions,
        lsp_threads=lsp_threads,
        sandbox=sandbox,
        max_session_mem_mb=max_session_mem_mb,
        lean_server_bin=lean_server_bin,
    ) as (url, token, srv_pid):
        boot_s = round(time.monotonic() - t_all, 2)
        sampler = SystemSampler(lambda: [srv_pid])
        try:
            def run_steps_ephemeral(layer: str, steps: Sequence[Step]) -> None:
                nonlocal ops_total, ops_correct
                cli = LeanServerClient(url=url, token=token, timeout_s=step_timeout_s + 15.0)
                for st in steps:
                    if st.think_s > 0 and think_scale > 0:
                        time.sleep(st.think_s * think_scale)
                    t0 = time.monotonic()
                    try:
                        if st.kind == "check":
                            res = cli.check(layer, st.content, file="Scratch.lean", timeout_s=step_timeout_s)
                            dt = (time.monotonic() - t0) * 1000.0
                            ok = bool(res.get("ok")) == st.expected_ok
                            with lock:
                                ops_total += 1
                                ops_correct += int(ok)
                                check_ms.append(dt)
                                if "lsp_elapsed_ms" in res:
                                    lsp_ms.append(float(res["lsp_elapsed_ms"]))
                                if not ok:
                                    errors.append(f"check mismatch {st.rel_file}: got {res.get('ok')} expected {st.expected_ok}")
                        else:
                            res = cli.goal(layer, st.content, st.goal_line, file="Scratch.lean", timeout_s=min(60.0, step_timeout_s))
                            dt = (time.monotonic() - t0) * 1000.0
                            ok = bool(res.get("ok")) and bool(res.get("goals_before") or res.get("goals"))
                            with lock:
                                ops_total += 1
                                ops_correct += int(ok)
                                goal_ms.append(dt)
                                if not ok:
                                    errors.append(f"goal empty {st.rel_file}:{st.goal_line}")
                    except Exception as exc:
                        with lock:
                            ops_total += 1
                            errors.append(f"{st.kind} {st.rel_file}: {exc}")

            # Phase 1: concurrent upstream (agents 0,1) + prep (agents 2..n-1) on base layer
            t_p1 = time.monotonic()
            with ThreadPoolExecutor(max_workers=n) as ex:
                futs = [
                    ex.submit(run_steps_ephemeral, "benchlib", workload["core_alg_v1"]),
                    ex.submit(run_steps_ephemeral, "benchlib", workload["core_order_v1"]),
                ]
                for i in range(2, n):
                    futs.append(ex.submit(run_steps_ephemeral, "benchlib", workload["preps"][i]))
                for f in as_completed(futs):
                    f.result()
            phase1_s = round(time.monotonic() - t_p1, 2)
            print(f"  [lean-server n={n}] phase1={phase1_s}s ops={ops_correct}/{ops_total}", flush=True)

            # Publish V1: build CoreAlg + CoreOrder, check axioms, promote -> benchlib_v1
            t_pub1 = time.monotonic()
            admin = LeanServerClient(url=url, token=token, timeout_s=240.0)
            core_alg_v1_src = workload["core_alg_v1"][-1].content
            core_order_v1_src = workload["core_order_v1"][-1].content
            admin.sync(
                "ws-int",
                "benchlib",
                {"BenchLib/CoreAlg.lean": core_alg_v1_src, "BenchLib/CoreOrder.lean": core_order_v1_src},
                full=False,
            )
            b1 = admin.build("ws-int", targets=["BenchLib.CoreAlg", "BenchLib.CoreOrder"], old=True, timeout_s=180.0)
            if not b1.get("ok"):
                raise RuntimeError(f"publish v1 build failed: {b1}")
            ax1 = admin.axioms("ws-int", "BenchLib.CoreAlg", [f"BenchLib.scaleShift_comp_{salt}"])
            ax2 = admin.axioms("ws-int", "BenchLib.CoreOrder", [f"BenchLib.scaleShift_mono_{salt}"])
            if not (ax1.get("ok") and ax2.get("ok")):
                raise RuntimeError(f"publish v1 axioms failed: {ax1} {ax2}")
            admin.promote("ws-int", name="benchlib_v1")
            publish_v1_s = round(time.monotonic() - t_pub1, 2)
            print(f"  [lean-server n={n}] publish_v1={publish_v1_s}s", flush=True)

            # Phase 2: n concurrent downstream agents on benchlib_v1
            t_p2 = time.monotonic()
            with ThreadPoolExecutor(max_workers=n) as ex:
                futs = [ex.submit(run_steps_ephemeral, "benchlib_v1", workload["exts_v1"][i]) for i in range(n)]
                for f in as_completed(futs):
                    f.result()
            phase2_s = round(time.monotonic() - t_p2, 2)
            print(f"  [lean-server n={n}] phase2={phase2_s}s ops={ops_correct}/{ops_total}", flush=True)

            # Phase 3a: Upstream revision on existing compiled module CoreAlg (in ws-int) + Publish V2
            t_pub2 = time.monotonic()
            for st in workload["core_alg_v2"]:
                if st.think_s > 0 and think_scale > 0:
                    time.sleep(st.think_s * think_scale)
                t0 = time.monotonic()
                admin.sync("ws-int", "benchlib", {st.rel_file: st.content}, full=False)
                res = admin.ws_check("ws-int", [st.rel_file], timeout_s=step_timeout_s)
                dt = (time.monotonic() - t0) * 1000.0
                ok = bool(res.get("ok")) == st.expected_ok
                ops_total += 1
                ops_correct += int(ok)
                check_ms.append(dt)
                if not ok:
                    errors.append(f"v2 core check mismatch: got {res.get('ok')} expected {st.expected_ok}")
            b2 = admin.build(
                "ws-int",
                targets=["BenchLib.CoreAlg"],
                old=True,
                invalidate_dependents_of=["BenchLib/CoreAlg.lean"],
                timeout_s=180.0,
            )
            if not b2.get("ok"):
                raise RuntimeError(f"publish v2 build failed: {b2}")
            ax3 = admin.axioms("ws-int", "BenchLib.CoreAlg", [f"BenchLib.quadShift_ge_{salt}"])
            if not ax3.get("ok"):
                raise RuntimeError(f"publish v2 axioms failed: {ax3}")
            admin.promote("ws-int", name="benchlib_v2")
            admin.delete_workspace("ws-int")
            admin.delete_layer("benchlib_v1")
            publish_v2_s = round(time.monotonic() - t_pub2, 2)
            print(f"  [lean-server n={n}] publish_v2={publish_v2_s}s", flush=True)

            # Phase 3b: n concurrent downstream agents adapt to benchlib_v2
            t_p3 = time.monotonic()
            with ThreadPoolExecutor(max_workers=n) as ex:
                futs = [ex.submit(run_steps_ephemeral, "benchlib_v2", workload["exts_v2"][i]) for i in range(n)]
                for f in as_completed(futs):
                    f.result()
            phase3_s = round(time.monotonic() - t_p3, 2)
            print(f"  [lean-server n={n}] phase3={phase3_s}s ops={ops_correct}/{ops_total}", flush=True)
        finally:
            mem = sampler.stop()

    wall_s = round(time.monotonic() - t_all, 2)
    final_files = {
        "BenchLib/CoreAlg.lean": workload["core_alg_v2"][-1].content,
        "BenchLib/CoreOrder.lean": workload["core_order_v1"][-1].content,
        **{f"BenchLib/Ext_{i}.lean": workload["exts_v2"][i][-1].content for i in range(n)},
    }
    indep = verify_final_library_independently(project_dir, toolchain_dir, final_files, salt, n)

    return {
        "system": "lean-server",
        "n_agents": n,
        "status": "OK" if (ops_correct == ops_total and indep.get("ok") and not errors) else "PARTIAL",
        "ops_correct": ops_correct,
        "ops_total": ops_total,
        "wall_s": wall_s,
        "ops_per_min": round(ops_correct / (wall_s / 60.0), 1) if wall_s > 0 else 0.0,
        "boot_s": boot_s,
        "phase1_s": phase1_s,
        "publish_v1_s": publish_v1_s,
        "phase2_s": phase2_s,
        "publish_v2_s": publish_v2_s,
        "phase3_s": phase3_s,
        "check_p50_ms": pct(check_ms, 50),
        "check_p95_ms": pct(check_ms, 95),
        "lsp_p50_ms": pct(lsp_ms, 50),
        "goal_p50_ms": pct(goal_ms, 50),
        **mem,
        "independent_verify": indep,
        "errors_sample": errors[:5],
    }


# ---------------------------------------------------------------------------
# Backend 2: Tuned Native Git Worktrees + persistent `lake serve` per agent
# ---------------------------------------------------------------------------

def _init_worktree_repo(base_project: Path, run_root: Path) -> Path:
    main_repo = run_root / "main"
    shutil.copytree(base_project, main_repo, ignore=shutil.ignore_patterns(".lake", ".git"))
    (main_repo / ".lake").mkdir(parents=True, exist_ok=True)
    os.symlink((base_project / ".lake" / "packages").resolve(), main_repo / ".lake" / "packages")
    if (base_project / ".lake" / "build").is_dir():
        _copy_dir_fast(base_project / ".lake" / "build", main_repo / ".lake" / "build")
    subprocess.run(["git", "init", "-q"], cwd=main_repo, check=True)
    subprocess.run(["git", "config", "user.email", "bench@local"], cwd=main_repo, check=True)
    subprocess.run(["git", "config", "user.name", "Bench"], cwd=main_repo, check=True)
    subprocess.run(["git", "add", "-A"], cwd=main_repo, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "base"], cwd=main_repo, check=True)
    return main_repo


def _create_worktrees(main_repo: Path, run_root: Path, n_agents: int) -> list[Path]:
    wts: list[Path] = []
    pkgs_target = (main_repo / ".lake" / "packages").resolve()
    for i in range(n_agents):
        wt = run_root / f"wt-{i}"
        subprocess.run(
            ["git", "worktree", "add", "-q", "--detach", str(wt), "HEAD"],
            cwd=main_repo,
            check=True,
        )
        (wt / ".lake").mkdir(parents=True, exist_ok=True)
        os.symlink(pkgs_target, wt / ".lake" / "packages")
        if (main_repo / ".lake" / "build").is_dir():
            _copy_dir_fast(main_repo / ".lake" / "build", wt / ".lake" / "build")
        wts.append(wt)
    return wts


def _propagate_to_worktrees(main_repo: Path, worktrees: Sequence[Path], tracked_files: Sequence[str] = ()) -> None:
    """Fast-forward each worktree to main HEAD and sync shared `.lake/build`."""
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=main_repo, text=True).strip()
    src_build = main_repo / ".lake" / "build"
    for wt in worktrees:
        for rel in tracked_files:
            (wt / rel).unlink(missing_ok=True)
        subprocess.run(["git", "checkout", "-q", "-f", "--detach", rev], cwd=wt, check=True)
        if src_build.is_dir():
            _copy_dir_fast(src_build, wt / ".lake" / "build")


def run_native_worktrees(
    workload: dict[str, Any],
    *,
    project_dir: Path,
    toolchain_dir: Path,
    lsp_threads: int,
    think_scale: float,
    step_timeout_s: float,
    phase_timeout_s: float,
) -> dict[str, Any]:
    n = workload["n_agents"]
    salt = workload["salt"]
    run_root = Path(tempfile.mkdtemp(prefix=f"native-wt-n{n}-"))
    sandbox = DirectSandbox()
    check_ms: list[float] = []
    goal_ms: list[float] = []
    ops_total = 0
    ops_correct = 0
    errors: list[str] = []
    lock = threading.Lock()
    sessions: list[LeanLspSession | None] = [None] * n
    extra_pids: set[int] = set()
    timed_out = False

    def pids_fn() -> list[int]:
        out: list[int] = []
        for s in list(sessions):
            if s is not None and s.pid is not None:
                out.append(s.pid)
        with lock:
            out.extend(extra_pids)
        return out

    def run_tracked_lake(cwd: Path, args: Sequence[str], *, timeout_s: float = 180.0) -> subprocess.CompletedProcess[str]:
        env = os.environ.copy()
        env["PATH"] = f"{toolchain_dir / 'bin'}:{env.get('PATH', '')}"
        env["LEAN_NUM_THREADS"] = str(lsp_threads)
        proc = subprocess.Popen(
            [str(toolchain_dir / "bin" / "lake"), *args],
            cwd=str(cwd),
            env=env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        with lock:
            extra_pids.add(proc.pid)
        try:
            out, err = proc.communicate(timeout=timeout_s)
            return subprocess.CompletedProcess(proc.args, proc.returncode, out, err)
        finally:
            with lock:
                extra_pids.discard(proc.pid)

    sampler = SystemSampler(pids_fn)
    t_all = time.monotonic()
    boot_s = phase1_s = publish_v1_s = phase2_s = publish_v2_s = phase3_s = 0.0
    try:
        main_repo = _init_worktree_repo(project_dir, run_root)
        worktrees = _create_worktrees(main_repo, run_root, n)

        def start_session(idx: int) -> LeanLspSession:
            old = sessions[idx]
            if old is not None:
                try:
                    old.close()
                except Exception:
                    try:
                        old.force_kill()
                    except Exception:
                        pass
                sessions[idx] = None
            sess = LeanLspSession(
                worktrees[idx],
                toolchain_dir=toolchain_dir,
                sandbox=sandbox,
                lean_threads=lsp_threads,
                init_timeout=min(120.0, step_timeout_s),
                dependency_build_mode="never",
            )
            sess.start()
            sessions[idx] = sess
            return sess

        # Start 1 persistent lake serve per agent worktree
        with ThreadPoolExecutor(max_workers=n) as ex:
            futs = [ex.submit(start_session, i) for i in range(n)]
            for f in as_completed(futs, timeout=phase_timeout_s):
                f.result()
        boot_s = round(time.monotonic() - t_all, 2)

        def run_agent_steps(idx: int, steps: Sequence[Step]) -> None:
            nonlocal ops_total, ops_correct
            wt = worktrees[idx]
            sess = sessions[idx]
            assert sess is not None
            for st in steps:
                if st.think_s > 0 and think_scale > 0:
                    time.sleep(st.think_s * think_scale)
                target = wt / st.rel_file
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(st.content, encoding="utf-8")
                t0 = time.monotonic()
                try:
                    if st.kind == "check":
                        res = sess.check(st.rel_file, timeout=step_timeout_s)
                        dt = (time.monotonic() - t0) * 1000.0
                        ok = bool(res.ok) == st.expected_ok
                        with lock:
                            ops_total += 1
                            ops_correct += int(ok)
                            check_ms.append(dt)
                            if not ok:
                                errors.append(f"wt-{idx} check mismatch {st.rel_file}: got {res.ok} expected {st.expected_ok}")
                    else:
                        g = sess.goal_for_line(st.rel_file, st.goal_line, timeout=min(60.0, step_timeout_s))
                        dt = (time.monotonic() - t0) * 1000.0
                        ok = bool(g.get("goals_before") or g.get("goals"))
                        with lock:
                            ops_total += 1
                            ops_correct += int(ok)
                            goal_ms.append(dt)
                            if not ok:
                                errors.append(f"wt-{idx} empty goal {st.rel_file}:{st.goal_line}")
                except Exception as exc:
                    with lock:
                        ops_total += 1
                        errors.append(f"wt-{idx} {st.kind} {st.rel_file}: {exc}")

        # Phase 1
        t_p1 = time.monotonic()
        with ThreadPoolExecutor(max_workers=n) as ex:
            futs = [
                ex.submit(run_agent_steps, 0, workload["core_alg_v1"]),
                ex.submit(run_agent_steps, 1, workload["core_order_v1"]),
            ]
            for i in range(2, n):
                futs.append(ex.submit(run_agent_steps, i, workload["preps"][i]))
            for f in as_completed(futs, timeout=phase_timeout_s):
                f.result()
        phase1_s = round(time.monotonic() - t_p1, 2)
        print(f"  [native-wt n={n}] boot={boot_s}s phase1={phase1_s}s ops={ops_correct}/{ops_total}", flush=True)

        # Publish V1: commit to main, build CoreAlg & CoreOrder, verify axioms, propagate to worktrees + reload LSPs
        t_pub1 = time.monotonic()
        (main_repo / "BenchLib/CoreAlg.lean").write_text(workload["core_alg_v1"][-1].content, encoding="utf-8")
        (main_repo / "BenchLib/CoreOrder.lean").write_text(workload["core_order_v1"][-1].content, encoding="utf-8")
        subprocess.run(["git", "add", "BenchLib/CoreAlg.lean", "BenchLib/CoreOrder.lean"], cwd=main_repo, check=True)
        subprocess.run(["git", "commit", "-q", "-m", "v1"], cwd=main_repo, check=True)
        b1 = run_tracked_lake(main_repo, ["build", "BenchLib.CoreAlg", "BenchLib.CoreOrder"], timeout_s=180.0)
        if b1.returncode != 0:
            raise RuntimeError(f"native v1 build failed: {(b1.stderr or b1.stdout)[-400:]}")
        ax1 = _check_axioms_local(main_repo, toolchain_dir, "BenchLib.CoreAlg", [f"BenchLib.scaleShift_comp_{salt}"])
        ax2 = _check_axioms_local(main_repo, toolchain_dir, "BenchLib.CoreOrder", [f"BenchLib.scaleShift_mono_{salt}"])
        if not (ax1.get("ok") and ax2.get("ok")):
            raise RuntimeError(f"native v1 axioms failed: {ax1} {ax2}")
        _propagate_to_worktrees(main_repo, worktrees, ("BenchLib/CoreAlg.lean", "BenchLib/CoreOrder.lean"))
        # Notify all persistent LSPs about new upstream .olean/.lean files (no restart needed if Lean picks up new imports!)
        for s in sessions:
            if s is not None:
                s.notify_watched_files(
                    [("BenchLib/CoreAlg.lean", WATCHED_FILE_CREATED), ("BenchLib/CoreOrder.lean", WATCHED_FILE_CREATED)],
                    close_open_files=False,
                )
        publish_v1_s = round(time.monotonic() - t_pub1, 2)
        print(f"  [native-wt n={n}] publish_v1={publish_v1_s}s", flush=True)

        # Phase 2
        t_p2 = time.monotonic()
        with ThreadPoolExecutor(max_workers=n) as ex:
            futs = [ex.submit(run_agent_steps, i, workload["exts_v1"][i]) for i in range(n)]
            for f in as_completed(futs, timeout=phase_timeout_s):
                f.result()
        phase2_s = round(time.monotonic() - t_p2, 2)
        print(f"  [native-wt n={n}] phase2={phase2_s}s ops={ops_correct}/{ops_total}", flush=True)

        # Phase 3a: Upstream V2 edit on CoreAlg (agent 0) + rebuild + propagate + reload LSPs
        t_pub2 = time.monotonic()
        run_agent_steps(0, workload["core_alg_v2"])
        (main_repo / "BenchLib/CoreAlg.lean").write_text(workload["core_alg_v2"][-1].content, encoding="utf-8")
        subprocess.run(["git", "add", "BenchLib/CoreAlg.lean"], cwd=main_repo, check=True)
        subprocess.run(["git", "commit", "-q", "-m", "v2"], cwd=main_repo, check=True)
        b2 = run_tracked_lake(main_repo, ["build", "BenchLib.CoreAlg"], timeout_s=180.0)
        if b2.returncode != 0:
            raise RuntimeError(f"native v2 build failed: {(b2.stderr or b2.stdout)[-400:]}")
        ax3 = _check_axioms_local(main_repo, toolchain_dir, "BenchLib.CoreAlg", [f"BenchLib.quadShift_ge_{salt}"])
        if not ax3.get("ok"):
            raise RuntimeError(f"native v2 axioms failed: {ax3}")
        _propagate_to_worktrees(main_repo, worktrees, ("BenchLib/CoreAlg.lean", "BenchLib/CoreOrder.lean"))
        # Existing LSPs already loaded old CoreAlg.olean into memory; notify watched files & close open files so Lean re-imports updated .olean
        for s in sessions:
            if s is not None:
                s.notify_watched_files([("BenchLib/CoreAlg.lean", WATCHED_FILE_CHANGED)], close_open_files=True)
        publish_v2_s = round(time.monotonic() - t_pub2, 2)
        print(f"  [native-wt n={n}] publish_v2={publish_v2_s}s", flush=True)

        # Phase 3b: Downstream adaptation to V2
        t_p3 = time.monotonic()
        with ThreadPoolExecutor(max_workers=n) as ex:
            futs = [ex.submit(run_agent_steps, i, workload["exts_v2"][i]) for i in range(n)]
            for f in as_completed(futs, timeout=phase_timeout_s):
                f.result()
        phase3_s = round(time.monotonic() - t_p3, 2)
        print(f"  [native-wt n={n}] phase3={phase3_s}s ops={ops_correct}/{ops_total}", flush=True)
    except Exception as exc:
        timed_out = True
        errors.append(f"fatal: {exc}")
    finally:
        for i, s in enumerate(sessions):
            if s is not None:
                try:
                    s.force_kill()
                except Exception:
                    pass
                sessions[i] = None
        mem = sampler.stop()
        shutil.rmtree(run_root, ignore_errors=True)

    wall_s = round(time.monotonic() - t_all, 2)
    indep = {"ok": False, "skipped": True}
    if not timed_out:
        final_files = {
            "BenchLib/CoreAlg.lean": workload["core_alg_v2"][-1].content,
            "BenchLib/CoreOrder.lean": workload["core_order_v1"][-1].content,
            **{f"BenchLib/Ext_{i}.lean": workload["exts_v2"][i][-1].content for i in range(n)},
        }
        indep = verify_final_library_independently(project_dir, toolchain_dir, final_files, salt, n)

    return {
        "system": "native-worktrees",
        "n_agents": n,
        "status": "TIMEOUT/OOM" if timed_out else ("OK" if (ops_correct == ops_total and indep.get("ok") and not errors) else "PARTIAL"),
        "ops_correct": ops_correct,
        "ops_total": ops_total,
        "wall_s": wall_s,
        "ops_per_min": round(ops_correct / (wall_s / 60.0), 1) if wall_s > 0 else 0.0,
        "boot_s": boot_s,
        "phase1_s": phase1_s,
        "publish_v1_s": publish_v1_s,
        "phase2_s": phase2_s,
        "publish_v2_s": publish_v2_s,
        "phase3_s": phase3_s,
        "check_p50_ms": pct(check_ms, 50),
        "check_p95_ms": pct(check_ms, 95),
        "goal_p50_ms": pct(goal_ms, 50),
        **mem,
        "independent_verify": indep,
        "errors_sample": errors[:5],
    }


# ---------------------------------------------------------------------------
# Backend 3: Bounded Native Subprocess (`lake env lean`, capped worker pool)
# ---------------------------------------------------------------------------

def run_native_subprocess(
    workload: dict[str, Any],
    *,
    project_dir: Path,
    toolchain_dir: Path,
    max_workers: int,
    lean_threads: int,
    think_scale: float,
    step_timeout_s: float,
) -> dict[str, Any]:
    n = workload["n_agents"]
    salt = workload["salt"]
    run_root = Path(tempfile.mkdtemp(prefix=f"native-sub-n{n}-"))
    check_ms: list[float] = []
    ops_total = 0
    ops_correct = 0
    goal_fallbacks = 0
    errors: list[str] = []
    lock = threading.Lock()
    active_pids: set[int] = set()
    gate = threading.Semaphore(max_workers)

    sampler = SystemSampler(lambda: list(active_pids))
    t_all = time.monotonic()
    try:
        main_repo = _init_worktree_repo(project_dir, run_root)

        def run_one_lean(rel_file: str, content: str) -> tuple[bool, float]:
            target = main_repo / rel_file
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(content, encoding="utf-8")
            env = os.environ.copy()
            env["PATH"] = f"{toolchain_dir / 'bin'}:{env.get('PATH', '')}"
            env["LEAN_NUM_THREADS"] = str(lean_threads)
            t0 = time.monotonic()
            with gate:
                proc = subprocess.Popen(
                    [str(toolchain_dir / "bin" / "lake"), "env", "lean", "-j", str(lean_threads), rel_file],
                    cwd=str(main_repo),
                    env=env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
                with lock:
                    active_pids.add(proc.pid)
                try:
                    proc.communicate(timeout=step_timeout_s)
                    rc = proc.returncode
                finally:
                    with lock:
                        active_pids.discard(proc.pid)
            return rc == 0, (time.monotonic() - t0) * 1000.0

        def run_agent_steps(steps: Sequence[Step]) -> None:
            nonlocal ops_total, ops_correct, goal_fallbacks
            for st in steps:
                if st.think_s > 0 and think_scale > 0:
                    time.sleep(st.think_s * think_scale)
                if st.kind == "goal":
                    # `lake env lean` has no LSP plainGoal RPC; record fallback explicitly
                    with lock:
                        goal_fallbacks += 1
                    continue
                try:
                    passed, dt = run_one_lean(st.rel_file, st.content)
                    ok = passed == st.expected_ok
                    with lock:
                        ops_total += 1
                        ops_correct += int(ok)
                        check_ms.append(dt)
                        if not ok:
                            errors.append(f"sub check mismatch {st.rel_file}: got {passed} expected {st.expected_ok}")
                except Exception as exc:
                    with lock:
                        ops_total += 1
                        errors.append(f"sub {st.rel_file}: {exc}")

        t_p1 = time.monotonic()
        with ThreadPoolExecutor(max_workers=n) as ex:
            futs = [
                ex.submit(run_agent_steps, workload["core_alg_v1"]),
                ex.submit(run_agent_steps, workload["core_order_v1"]),
            ]
            for i in range(2, n):
                futs.append(ex.submit(run_agent_steps, workload["preps"][i]))
            for f in as_completed(futs):
                f.result()
        phase1_s = round(time.monotonic() - t_p1, 2)

        t_pub1 = time.monotonic()
        b1 = _run_lake_env(main_repo, toolchain_dir, ["build", "BenchLib.CoreAlg", "BenchLib.CoreOrder"], timeout_s=180.0, lean_threads=lean_threads)
        if b1.returncode != 0:
            raise RuntimeError(f"sub v1 build failed: {(b1.stderr or b1.stdout)[-400:]}")
        _check_axioms_local(main_repo, toolchain_dir, "BenchLib.CoreAlg", [f"BenchLib.scaleShift_comp_{salt}"])
        _check_axioms_local(main_repo, toolchain_dir, "BenchLib.CoreOrder", [f"BenchLib.scaleShift_mono_{salt}"])
        publish_v1_s = round(time.monotonic() - t_pub1, 2)

        t_p2 = time.monotonic()
        with ThreadPoolExecutor(max_workers=n) as ex:
            futs = [ex.submit(run_agent_steps, workload["exts_v1"][i]) for i in range(n)]
            for f in as_completed(futs):
                f.result()
        phase2_s = round(time.monotonic() - t_p2, 2)

        t_pub2 = time.monotonic()
        run_agent_steps(workload["core_alg_v2"])
        b2 = _run_lake_env(main_repo, toolchain_dir, ["build", "BenchLib.CoreAlg"], timeout_s=180.0, lean_threads=lean_threads)
        if b2.returncode != 0:
            raise RuntimeError(f"sub v2 build failed: {(b2.stderr or b2.stdout)[-400:]}")
        _check_axioms_local(main_repo, toolchain_dir, "BenchLib.CoreAlg", [f"BenchLib.quadShift_ge_{salt}"])
        publish_v2_s = round(time.monotonic() - t_pub2, 2)

        t_p3 = time.monotonic()
        with ThreadPoolExecutor(max_workers=n) as ex:
            futs = [ex.submit(run_agent_steps, workload["exts_v2"][i]) for i in range(n)]
            for f in as_completed(futs):
                f.result()
        phase3_s = round(time.monotonic() - t_p3, 2)
    finally:
        mem = sampler.stop()
        shutil.rmtree(run_root, ignore_errors=True)

    wall_s = round(time.monotonic() - t_all, 2)
    final_files = {
        "BenchLib/CoreAlg.lean": workload["core_alg_v2"][-1].content,
        "BenchLib/CoreOrder.lean": workload["core_order_v1"][-1].content,
        **{f"BenchLib/Ext_{i}.lean": workload["exts_v2"][i][-1].content for i in range(n)},
    }
    indep = verify_final_library_independently(project_dir, toolchain_dir, final_files, salt, n)

    return {
        "system": f"native-subprocess-{max_workers}w",
        "n_agents": n,
        "status": "OK" if (ops_correct == ops_total and indep.get("ok") and not errors) else "PARTIAL",
        "ops_correct": ops_correct,
        "ops_total": ops_total,
        "goal_fallbacks_skipped": goal_fallbacks,
        "wall_s": wall_s,
        "ops_per_min": round(ops_correct / (wall_s / 60.0), 1) if wall_s > 0 else 0.0,
        "boot_s": 0.0,
        "phase1_s": phase1_s,
        "publish_v1_s": publish_v1_s,
        "phase2_s": phase2_s,
        "publish_v2_s": publish_v2_s,
        "phase3_s": phase3_s,
        "check_p50_ms": pct(check_ms, 50),
        "check_p95_ms": pct(check_ms, 95),
        **mem,
        "independent_verify": indep,
        "errors_sample": errors[:5],
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Multi-file interdependent Mathlib benchmark for lean-server")
    ap.add_argument("--project-dir", type=Path, required=True)
    ap.add_argument("--toolchain-dir", type=str, default=None)
    ap.add_argument("--lean-server-bin", type=str, default=None)
    ap.add_argument("--concurrency", type=str, default="4,8,16,32")
    ap.add_argument("--systems", type=str, default="lean-server,native-worktrees,native-subprocess")
    ap.add_argument("--subprocess-max-n", type=int, default=16, help="Skip native-subprocess above this concurrency")
    ap.add_argument("--max-sessions", type=int, default=4)
    ap.add_argument("--lsp-threads", type=int, default=2)
    ap.add_argument("--max-session-mem-mb", type=int, default=8192)
    ap.add_argument("--sandbox", type=str, default="direct")
    ap.add_argument("--think-scale", type=float, default=1.0)
    ap.add_argument("--step-timeout-s", type=float, default=120.0)
    ap.add_argument("--phase-timeout-s", type=float, default=240.0)
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--port-base", type=int, default=18900)
    ap.add_argument("--json-out", type=Path, default=None)
    args = ap.parse_args()

    project_dir = args.project_dir.expanduser().resolve()
    toolchain_tag, toolchain_dir = resolve_toolchain_dir(project_dir, args.toolchain_dir)
    levels = [int(x.strip()) for x in args.concurrency.split(",") if x.strip()]
    systems = [x.strip() for x in args.systems.split(",") if x.strip()]
    total_ram_gb = round(read_host_memory_bytes()[0] / (1024**3), 2)

    all_results: list[dict[str, Any]] = []
    port = args.port_base
    for n in levels:
        for sys_name in systems:
            if sys_name == "native-subprocess" and n > args.subprocess_max_n:
                continue
            salt = uuid.uuid4().hex[:6]
            workload = build_workload(n, salt, args.seed)
            print(f"\n=== Running {sys_name} @ n={n} (salt={salt}) ===", flush=True)
            if sys_name == "lean-server":
                res = run_lean_server(
                    workload,
                    project_dir=project_dir,
                    toolchain_tag=toolchain_tag,
                    toolchain_dir=toolchain_dir,
                    port=port,
                    max_sessions=args.max_sessions,
                    lsp_threads=args.lsp_threads,
                    sandbox=args.sandbox,
                    max_session_mem_mb=args.max_session_mem_mb,
                    think_scale=args.think_scale,
                    step_timeout_s=args.step_timeout_s,
                    lean_server_bin=args.lean_server_bin,
                )
                port += 1
            elif sys_name == "native-worktrees":
                res = run_native_worktrees(
                    workload,
                    project_dir=project_dir,
                    toolchain_dir=toolchain_dir,
                    lsp_threads=args.lsp_threads,
                    think_scale=args.think_scale,
                    step_timeout_s=args.step_timeout_s,
                    phase_timeout_s=args.phase_timeout_s,
                )
            elif sys_name == "native-subprocess":
                res = run_native_subprocess(
                    workload,
                    project_dir=project_dir,
                    toolchain_dir=toolchain_dir,
                    max_workers=args.max_sessions,
                    lean_threads=args.lsp_threads,
                    think_scale=args.think_scale,
                    step_timeout_s=args.step_timeout_s,
                    lean_server_bin=args.lean_server_bin,
                )
            else:
                raise SystemExit(f"unknown system: {sys_name}")
            all_results.append(res)
            print(json.dumps(res, indent=2), flush=True)
            if args.json_out is not None:
                payload = {
                    "host": {
                        "cpu_count": os.cpu_count(),
                        "total_ram_gb": total_ram_gb,
                        "toolchain": toolchain_tag,
                    },
                    "config": {
                        "max_sessions": args.max_sessions,
                        "lsp_threads": args.lsp_threads,
                        "think_scale": args.think_scale,
                        "seed": args.seed,
                    },
                    "results": all_results,
                }
                args.json_out.parent.mkdir(parents=True, exist_ok=True)
                args.json_out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
