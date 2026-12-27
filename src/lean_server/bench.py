"""Built-in latency, cache, and concurrency benchmark harness for `lean-server`."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
import math
import threading
import time
from typing import Any, Mapping, Sequence
import uuid

from .client import ClientApiError, LeanServerClient
from .models import utc_now


def _normalize_import_header(import_header: str) -> str:
    lines = [ln.strip() for ln in import_header.splitlines() if ln.strip()]
    if not lines:
        return ""
    out: list[str] = []
    for ln in lines:
        if ln == "module" or ln.startswith(("import ", "public import ", "private import ", "meta import ")):
            out.append(ln)
        else:
            out.append(f"import {ln}")
    return "\n".join(out) + "\n\n"


def _make_snippet(header: str, name: str, idx: int) -> str:
    return f"{header}theorem {name} (a b : Nat) : a + b + {idx} = a + b + {idx} := rfl\n"


def _percentile(values: Sequence[float], pct: float) -> float | None:
    if not values:
        return None
    ordered = sorted(values)
    rank = max(0, min(len(ordered) - 1, math.ceil((pct / 100.0) * len(ordered)) - 1))
    return round(ordered[rank], 2)


def _find_numeric(payload: Any, keys: Sequence[str]) -> float | None:
    if not isinstance(payload, Mapping):
        return None
    for key in keys:
        val = payload.get(key)
        if isinstance(val, (int, float)) and not isinstance(val, bool):
            return float(val)
    for val in payload.values():
        if isinstance(val, Mapping):
            found = _find_numeric(val, keys)
            if found is not None:
                return found
    return None


def _extract_lsp_ms(resp: Mapping[str, Any]) -> float | None:
    for key in ("lsp_elapsed_ms", "elapsed_ms"):
        val = resp.get(key)
        if isinstance(val, (int, float)) and not isinstance(val, bool):
            return float(val)
    return None


def _run_probe(client: LeanServerClient, project: str, content: str, *, timeout_s: float) -> dict[str, Any]:
    t0 = time.monotonic()
    try:
        resp = client.check(project, content, timeout_s=timeout_s)
        return {
            "ok": bool(resp.get("ok", False)),
            "cached": bool(resp.get("cached", False)),
            "wall_ms": round((time.monotonic() - t0) * 1000.0, 2),
            "lsp_ms": _extract_lsp_ms(resp),
            "status": 200,
            "error": None,
        }
    except (ClientApiError, OSError) as exc:
        status = exc.status if isinstance(exc, ClientApiError) else 0
        return {
            "ok": False,
            "cached": False,
            "wall_ms": round((time.monotonic() - t0) * 1000.0, 2),
            "lsp_ms": None,
            "status": status,
            "error": str(exc),
        }


class _HealthSampler:
    """Polls `/v1/health` in the background to capture peak memory/VMA/FD metrics."""

    def __init__(self, client: LeanServerClient, interval_s: float = 0.25) -> None:
        self._client = client
        self._interval_s = interval_s
        self._stop = threading.Event()
        self._lock = threading.Lock()
        self.peak_pss_gb: float | None = None
        self.peak_child_vmas: int | None = None
        self.peak_open_fds: int | None = None
        self._thread = threading.Thread(target=self._run, name="lean-bench-sampler", daemon=True)

    def sample_once(self) -> None:
        try:
            health = self._client.health()
        except (ClientApiError, OSError):
            return
        pss = _find_numeric(health, ("process_pss_gb",))
        vmas = _find_numeric(health, ("peak_child_vmas", "child_vmas"))
        fds = _find_numeric(health, ("open_fds",))
        with self._lock:
            if pss is not None and (self.peak_pss_gb is None or pss > self.peak_pss_gb):
                self.peak_pss_gb = round(pss, 3)
            if vmas is not None and (self.peak_child_vmas is None or int(vmas) > self.peak_child_vmas):
                self.peak_child_vmas = int(vmas)
            if fds is not None and (self.peak_open_fds is None or int(fds) > self.peak_open_fds):
                self.peak_open_fds = int(fds)

    def _run(self) -> None:
        while not self._stop.is_set():
            self.sample_once()
            self._stop.wait(self._interval_s)

    def start(self) -> None:
        self.sample_once()
        self._thread.start()

    def stop(self) -> dict[str, Any]:
        self._stop.set()
        self._thread.join(timeout=2.0)
        self.sample_once()
        with self._lock:
            return {
                "peak_process_pss_gb": self.peak_pss_gb,
                "peak_child_vmas": self.peak_child_vmas,
                "peak_open_fds": self.peak_open_fds,
            }


def run_benchmark(
    client: LeanServerClient,
    *,
    project: str,
    import_header: str = "",
    concurrency_levels: Sequence[int] = (1, 2, 4, 8),
    checks_per_level: int = 8,
    timeout_s: float = 120.0,
) -> dict[str, Any]:
    """Run single-stream latency probes followed by a multi-concurrency sweep."""
    levels = [int(c) for c in concurrency_levels]
    if not levels or any(c <= 0 for c in levels):
        raise ValueError("concurrency_levels must contain positive integers")
    if checks_per_level <= 0:
        raise ValueError("checks_per_level must be positive")

    header = _normalize_import_header(import_header)
    nonce = uuid.uuid4().hex[:8]
    initial_health: dict[str, Any] = {}
    try:
        initial_health = client.health()
    except (ClientApiError, OSError):
        pass

    cold_src = _make_snippet(header, f"bench_cold_{nonce}", 1)
    inc_src = _make_snippet(header, f"bench_inc_{nonce}", 2)
    probes = {
        "cold": _run_probe(client, project, cold_src, timeout_s=timeout_s),
        "incremental": _run_probe(client, project, inc_src, timeout_s=timeout_s),
        "cache_hit": _run_probe(client, project, inc_src, timeout_s=timeout_s),
    }

    sweep: list[dict[str, Any]] = []
    for concurrency in levels:
        sampler = _HealthSampler(client)
        sampler.start()
        wall_ms: list[float] = []
        lsp_ms: list[float] = []
        ok_count = error_count = http_503_count = 0
        sample_error: str | None = None

        t_start = time.monotonic()
        with ThreadPoolExecutor(max_workers=concurrency) as pool:
            futs = [
                pool.submit(
                    _run_probe,
                    client,
                    project,
                    _make_snippet(header, f"bench_c{concurrency}_{i}_{nonce}", i + 10),
                    timeout_s=timeout_s,
                )
                for i in range(checks_per_level)
            ]
            for fut in as_completed(futs):
                res = fut.result()
                wall_ms.append(float(res["wall_ms"]))
                if res["lsp_ms"] is not None:
                    lsp_ms.append(float(res["lsp_ms"]))
                if res["ok"]:
                    ok_count += 1
                else:
                    error_count += 1
                    if sample_error is None and res["error"]:
                        sample_error = str(res["error"])
                    if res["status"] == 503:
                        http_503_count += 1

        wall_total_s = max(time.monotonic() - t_start, 1e-6)
        sweep.append(
            {
                "concurrency": concurrency,
                "total_checks": checks_per_level,
                "ok_count": ok_count,
                "error_count": error_count,
                "http_503_count": http_503_count,
                "sample_error": sample_error,
                "wall_total_s": round(wall_total_s, 3),
                "throughput_checks_per_min": round((ok_count / wall_total_s) * 60.0, 2),
                "wall_ms_p50": _percentile(wall_ms, 50.0),
                "wall_ms_p95": _percentile(wall_ms, 95.0),
                "lsp_ms_p50": _percentile(lsp_ms, 50.0),
                "lsp_ms_p95": _percentile(lsp_ms, 95.0),
                **sampler.stop(),
            }
        )

    return {
        "timestamp": utc_now(),
        "project": project,
        "import_header": header.strip(),
        "checks_per_level": checks_per_level,
        "concurrency_levels": levels,
        "health_snapshot": initial_health,
        "probes": probes,
        "sweep": sweep,
    }


def _fmt(val: Any) -> str:
    return "-" if val is None else str(val)


def format_benchmark_markdown(report: Mapping[str, Any]) -> str:
    """Render a benchmark report as a concise Markdown summary table."""
    lines: list[str] = [
        f"## `lean-server` Benchmark — `{report.get('project', 'unknown')}`",
        "",
        f"- **Timestamp:** {report.get('timestamp', '-')}",
        f"- **Import header:** `{report.get('import_header') or '(none)'}`",
        f"- **Checks per level:** {report.get('checks_per_level', '-')}",
    ]
    health = report.get("health_snapshot")
    if isinstance(health, Mapping) and health:
        cpu = _find_numeric(health, ("cpu_count", "cpus"))
        mem = _find_numeric(health, ("mem_total_gb", "total_mem_gb"))
        if cpu is not None or mem is not None:
            lines.append(
                f"- **Host:** {int(cpu) if cpu is not None else '?'} CPUs, {round(mem, 1) if mem is not None else '?'} GB RAM"
            )

    lines += [
        "",
        "### Phase 1 — Single-Stream Latency Probe",
        "",
        "| Probe | OK | Cached | Wall (ms) | LSP (ms) |",
        "| :--- | :---: | :---: | ---: | ---: |",
    ]
    probes = report.get("probes", {})
    for key, label in (("cold", "Cold"), ("incremental", "Incremental"), ("cache_hit", "Cache hit")):
        p = probes.get(key, {})
        lines.append(
            f"| {label} | {'yes' if p.get('ok') else 'no'} | {'yes' if p.get('cached') else 'no'} "
            f"| {_fmt(p.get('wall_ms'))} | {_fmt(p.get('lsp_ms'))} |"
        )

    lines += [
        "",
        "### Phase 2 — Concurrency Sweep",
        "",
        "| Concurrency | OK / Total | Throughput (checks/min) | Wall p50 / p95 (ms) | "
        "LSP p50 / p95 (ms) | Peak PSS (GB) | Peak VMAs | Peak FDs | Errors (503) |",
        "| ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |",
    ]
    for row in report.get("sweep", []):
        lines.append(
            f"| {row.get('concurrency')} | {row.get('ok_count')}/{row.get('total_checks')} "
            f"| {_fmt(row.get('throughput_checks_per_min'))} "
            f"| {_fmt(row.get('wall_ms_p50'))} / {_fmt(row.get('wall_ms_p95'))} "
            f"| {_fmt(row.get('lsp_ms_p50'))} / {_fmt(row.get('lsp_ms_p95'))} "
            f"| {_fmt(row.get('peak_process_pss_gb'))} | {_fmt(row.get('peak_child_vmas'))} "
            f"| {_fmt(row.get('peak_open_fds'))} | {row.get('error_count', 0)} ({row.get('http_503_count', 0)}) |"
        )
    return "\n".join(lines) + "\n"
