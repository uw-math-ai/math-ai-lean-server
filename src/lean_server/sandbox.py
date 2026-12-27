"""Host resource probes, concurrency auto-sizing, and process sandboxing."""

from __future__ import annotations

from collections import defaultdict, deque
import os
from pathlib import Path
import queue
import shutil
import signal
import subprocess
import threading
from types import MappingProxyType
from typing import Any, Callable, Mapping, Sequence

from .models import ValidationError

_EMPTY_ENV: Mapping[str, str] = MappingProxyType({})
_SPAWN_LOCK = threading.Lock()
_SPAWN_QUEUE: queue.Queue[tuple[Callable[[], subprocess.Popen[bytes]], threading.Event, list[Any]]] | None = None
_SPAWN_PID: int | None = None
_STANDARD_RO_BINDS: tuple[str, ...] = (
    "/usr", "/lib", "/lib64", "/bin", "/sbin",
    "/etc/alternatives", "/etc/ssl", "/etc/ld.so.cache",
    "/nix/store", "/run/current-system/sw",
)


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
    """Return `root_pid` and all descendant PIDs via `/proc` without spawning."""
    if root_pid <= 0 or not os.path.exists(f"/proc/{root_pid}"):
        return []
    children_map: dict[int, list[int]] = defaultdict(list)
    try:
        entries = os.listdir("/proc")
    except OSError:
        return [root_pid]
    for entry in entries:
        if not entry.isdigit():
            continue
        pid = int(entry)
        try:
            with open(f"/proc/{pid}/stat", "rb") as f:
                raw = f.read()
        except OSError:
            continue
        rparen = raw.rfind(b")")
        if rparen < 0:
            continue
        fields = raw[rparen + 2 :].split()
        if len(fields) >= 2 and fields[1].isdigit():
            children_map[int(fields[1])].append(pid)

    result: list[int] = []
    seen: set[int] = set()
    queue: deque[int] = deque([root_pid])
    while queue:
        cur = queue.popleft()
        if cur in seen:
            continue
        seen.add(cur)
        result.append(cur)
        for child in children_map.get(cur, ()):
            if child not in seen:
                queue.append(child)
    return result


def _read_pid_pss_bytes(pid: int) -> int:
    """Read Proportional Set Size (bytes) for a single PID."""
    for name, first_only in (("smaps_rollup", True), ("smaps", False)):
        total_kb = 0
        try:
            with open(f"/proc/{pid}/{name}", "r", encoding="utf-8", errors="replace") as f:
                for line in f:
                    if line.startswith("Pss:"):
                        parts = line.split()
                        if len(parts) >= 2:
                            val = int(parts[1])
                            if first_only:
                                return val * 1024
                            total_kb += val
            return total_kb * 1024
        except OSError:
            continue
    return 0


def read_process_tree_pss_bytes(root_pid: int) -> int:
    """Sum `/proc/<pid>/smaps_rollup` PSS bytes across `root_pid` and descendants."""
    return sum(_read_pid_pss_bytes(pid) for pid in _collect_process_tree_pids(root_pid))


def read_process_tree_max_vmas(root_pid: int) -> int:
    """Return max `/proc/<pid>/maps` line count across `root_pid` and descendants."""
    max_vmas = 0
    for pid in _collect_process_tree_pids(root_pid):
        try:
            with open(f"/proc/{pid}/maps", "rb") as f:
                max_vmas = max(max_vmas, f.read().count(b"\n"))
        except OSError:
            continue
    return max_vmas


def read_open_fd_count() -> int:
    """Return count of open file descriptors for the current process."""
    try:
        return len(os.listdir("/proc/self/fd"))
    except OSError:
        return 0


def auto_size_concurrency(total_ram_bytes: int, cpu_count: int) -> dict[str, int]:
    """Compute RAM- and CPU-aware defaults sized for 16 GiB workstations up to large servers."""
    ram_gb = max(0.0, float(total_ram_bytes)) / (1024**3)
    cpus = max(1, int(cpu_count))
    max_lsp_sessions = max(1, min(cpus // 2 or 1, int(max(1, (ram_gb - 4.0) // 4.5))))
    lsp_threads_per_session = max(1, min(4, cpus // max(1, max_lsp_sessions)))
    max_session_mem_mb = max(2048, int((ram_gb * 1024.0 * 0.45) // max(1, max_lsp_sessions)))
    return {
        "max_lsp_sessions": max_lsp_sessions,
        "lsp_threads_per_session": lsp_threads_per_session,
        "max_concurrent_checks": max_lsp_sessions,
        "ephemeral_slots_per_project": max_lsp_sessions,
        "max_session_mem_mb": max_session_mem_mb,
    }


def _build_scrubbed_env(
    toolchain_dir: Path,
    *,
    home_dir: str,
    extra_env: Mapping[str, str] | None = None,
) -> dict[str, str]:
    path_parts = [str(Path(toolchain_dir) / "bin"), "/usr/local/bin", "/usr/bin", "/bin"]
    if os.path.isdir("/run/current-system/sw/bin"):
        path_parts.append("/run/current-system/sw/bin")
    scrubbed: dict[str, str] = {
        "PATH": ":".join(path_parts),
        "LEAN_HOME": str(toolchain_dir),
        "LAKE_NO_CACHE": "1",
        "LAKE_ARTIFACT_CACHE": "false",
        "TZ": "UTC",
        "LANG": "C.UTF-8",
        "HOME": home_dir,
        "TMPDIR": "/tmp",
    }
    if extra_env:
        for k, v in extra_env.items():
            scrubbed[str(k)] = str(v)
    return scrubbed


def _spawn_worker(q: queue.Queue[Any]) -> None:
    while True:
        fn, done, out = q.get()
        try:
            out.append(fn())
            out.append(None)
        except BaseException as exc:
            out.append(None)
            out.append(exc)
        finally:
            done.set()


def _popen_on_persistent_thread(fn: Callable[[], subprocess.Popen[bytes]]) -> subprocess.Popen[bytes]:
    """Run `Popen` on a process-lifetime daemon thread so `PR_SET_PDEATHSIG`
    (used by `bwrap --die-with-parent`) binds to a persistent thread rather than
    ephemeral HTTP handler threads whose exit would SIGKILL the sandboxed child."""
    global _SPAWN_QUEUE, _SPAWN_PID
    pid = os.getpid()
    with _SPAWN_LOCK:
        if _SPAWN_QUEUE is None or _SPAWN_PID != pid:
            q: queue.Queue[Any] = queue.Queue()
            t = threading.Thread(target=_spawn_worker, args=(q,), name="lean-server-bwrap-spawner", daemon=True)
            t.start()
            _SPAWN_QUEUE = q
            _SPAWN_PID = pid
        q = _SPAWN_QUEUE
    done = threading.Event()
    out: list[Any] = []
    q.put((fn, done, out))
    done.wait()
    if out[1] is not None:
        raise out[1]
    return out[0]


def terminate_process_tree(proc: subprocess.Popen[bytes], *, grace_s: float = 1.0) -> None:
    """Terminate a process group cleanly, escalating to SIGKILL after `grace_s`."""
    if proc.poll() is not None:
        return
    for sig, wait_s in ((signal.SIGTERM, grace_s), (signal.SIGKILL, 2.0)):
        if sig == signal.SIGTERM and grace_s <= 0:
            continue
        try:
            os.killpg(proc.pid, sig)
        except OSError:
            try:
                proc.terminate() if sig == signal.SIGTERM else proc.kill()
            except OSError:
                pass
        try:
            proc.wait(timeout=wait_s)
            return
        except subprocess.TimeoutExpired:
            pass


class Sandbox:
    """Base process sandbox abstraction for Lean/Lake subprocesses."""

    mode: str = "direct"

    def wrap_command(
        self,
        argv: Sequence[str],
        *,
        cwd: Path,
        toolchain_dir: Path,
        rw_paths: Sequence[Path] = (),
        ro_paths: Sequence[Path] = (),
        env: Mapping[str, str] = _EMPTY_ENV,
    ) -> tuple[list[str], dict[str, str]]:
        raise NotImplementedError

    def popen(
        self,
        argv: Sequence[str],
        *,
        cwd: Path,
        toolchain_dir: Path,
        rw_paths: Sequence[Path] = (),
        ro_paths: Sequence[Path] = (),
        env: Mapping[str, str] = _EMPTY_ENV,
        stdin: Any = subprocess.PIPE,
        stdout: Any = subprocess.PIPE,
        stderr: Any = subprocess.PIPE,
    ) -> subprocess.Popen[bytes]:
        cmd, proc_env = self.wrap_command(
            argv, cwd=cwd, toolchain_dir=toolchain_dir, rw_paths=rw_paths, ro_paths=ro_paths, env=env
        )
        return subprocess.Popen(
            cmd, cwd=str(cwd), env=proc_env, stdin=stdin, stdout=stdout, stderr=stderr, start_new_session=True
        )

    def run(
        self,
        argv: Sequence[str],
        *,
        cwd: Path,
        toolchain_dir: Path,
        rw_paths: Sequence[Path] = (),
        ro_paths: Sequence[Path] = (),
        env: Mapping[str, str] = _EMPTY_ENV,
        stdin_bytes: bytes | None = None,
        timeout: float = 120.0,
    ) -> tuple[int, bytes, bytes]:
        proc = self.popen(
            argv, cwd=cwd, toolchain_dir=toolchain_dir, rw_paths=rw_paths, ro_paths=ro_paths, env=env
        )
        try:
            out, err = proc.communicate(input=stdin_bytes, timeout=timeout)
        except subprocess.TimeoutExpired:
            terminate_process_tree(proc, grace_s=0.5)
            try:
                proc.communicate(timeout=1.0)
            except Exception:
                pass
            raise
        return (int(proc.returncode or 0), out, err)


class DirectSandbox(Sandbox):
    """Runs subprocesses directly with scrubbed environment and isolated session."""

    mode: str = "direct"

    def __init__(self, *, extra_ro_binds: Sequence[Path] = ()) -> None:
        self.extra_ro_binds = tuple(Path(p) for p in extra_ro_binds)

    def wrap_command(
        self,
        argv: Sequence[str],
        *,
        cwd: Path,
        toolchain_dir: Path,
        rw_paths: Sequence[Path] = (),
        ro_paths: Sequence[Path] = (),
        env: Mapping[str, str] = _EMPTY_ENV,
    ) -> tuple[list[str], dict[str, str]]:
        proc_env = _build_scrubbed_env(Path(toolchain_dir), home_dir=str(cwd), extra_env=env if env else None)
        return ([str(a) for a in argv], proc_env)


class BwrapSandbox(Sandbox):
    """Bubblewrap sandbox with network/IPC/UTS isolation and explicit bind mounts."""

    mode: str = "bwrap"

    def __init__(self, *, extra_ro_binds: Sequence[Path] = (), bwrap_bin: str | None = None) -> None:
        self.extra_ro_binds = tuple(Path(p) for p in extra_ro_binds)
        self.bwrap_bin = bwrap_bin or shutil.which("bwrap") or "bwrap"

    def wrap_command(
        self,
        argv: Sequence[str],
        *,
        cwd: Path,
        toolchain_dir: Path,
        rw_paths: Sequence[Path] = (),
        ro_paths: Sequence[Path] = (),
        env: Mapping[str, str] = _EMPTY_ENV,
    ) -> tuple[list[str], dict[str, str]]:
        cwd_str = os.path.abspath(str(cwd))
        tc_path = Path(os.path.abspath(str(toolchain_dir)))
        inner_env = _build_scrubbed_env(tc_path, home_dir="/tmp", extra_env=env if env else None)
        cmd: list[str] = [
            self.bwrap_bin, "--die-with-parent", "--unshare-net", "--unshare-ipc", "--unshare-uts",
            "--new-session", "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp", "--clearenv",
        ]
        seen_ro: set[str] = set()
        for raw_p in _STANDARD_RO_BINDS:
            if raw_p not in seen_ro and os.path.exists(raw_p):
                seen_ro.add(raw_p)
                cmd.extend(["--ro-bind", raw_p, raw_p])
        for raw_p in (
            *(os.path.abspath(str(p)) for p in self.extra_ro_binds),
            str(tc_path),
            *(os.path.abspath(str(p)) for p in ro_paths),
        ):
            if raw_p not in seen_ro:
                seen_ro.add(raw_p)
                cmd.extend(["--ro-bind", raw_p, raw_p])
        seen_rw: set[str] = set()
        for raw_p in (cwd_str, *(os.path.abspath(str(p)) for p in rw_paths)):
            if raw_p not in seen_rw:
                seen_rw.add(raw_p)
                cmd.extend(["--bind", raw_p, raw_p])
        for key, val in sorted(inner_env.items()):
            cmd.extend(["--setenv", key, val])
        cmd.extend(["--chdir", cwd_str, "--", *(str(a) for a in argv)])
        return (cmd, {"PATH": os.environ.get("PATH", "/usr/bin:/bin")})

    def popen(
        self,
        argv: Sequence[str],
        *,
        cwd: Path,
        toolchain_dir: Path,
        rw_paths: Sequence[Path] = (),
        ro_paths: Sequence[Path] = (),
        env: Mapping[str, str] = _EMPTY_ENV,
        stdin: Any = subprocess.PIPE,
        stdout: Any = subprocess.PIPE,
        stderr: Any = subprocess.PIPE,
    ) -> subprocess.Popen[bytes]:
        cmd, proc_env = self.wrap_command(
            argv, cwd=cwd, toolchain_dir=toolchain_dir, rw_paths=rw_paths, ro_paths=ro_paths, env=env
        )
        return _popen_on_persistent_thread(
            lambda: subprocess.Popen(
                cmd, cwd=str(cwd), env=proc_env, stdin=stdin, stdout=stdout, stderr=stderr, start_new_session=True
            )
        )


def probe_bwrap(bwrap_bin: str | None = None) -> bool:
    """Verify `bwrap` binary exists and user namespaces work on this host."""
    exe = bwrap_bin or shutil.which("bwrap")
    if not exe:
        return False
    probe_cmd = (
        [exe, "--ro-bind", "/", "/", "--unshare-net", "--", "/bin/sh", "-c", "exit 0"]
        if os.path.exists("/bin/sh")
        else [exe, "--ro-bind", "/", "/", "--unshare-net", "--", "/usr/bin/env", "true"]
    )
    try:
        res = subprocess.run(
            probe_cmd, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=2.0
        )
        return res.returncode == 0
    except (OSError, subprocess.SubprocessError):
        return False


def detect_sandbox(mode: str = "auto", *, extra_ro_binds: Sequence[Path] = ()) -> Sandbox:
    """Select `BwrapSandbox` or `DirectSandbox` based on requested mode and host probe."""
    if mode == "direct":
        return DirectSandbox(extra_ro_binds=extra_ro_binds)
    if mode == "bwrap":
        if not probe_bwrap():
            raise RuntimeError("bwrap sandbox requested, but bubblewrap is unavailable or user namespaces are blocked")
        return BwrapSandbox(extra_ro_binds=extra_ro_binds)
    if mode == "auto":
        return BwrapSandbox(extra_ro_binds=extra_ro_binds) if probe_bwrap() else DirectSandbox(extra_ro_binds=extra_ro_binds)
    raise ValidationError(f"invalid sandbox mode: {mode!r}")
