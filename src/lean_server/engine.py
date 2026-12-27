"""Core orchestration engine for `lean-server`."""

from __future__ import annotations

from collections import OrderedDict
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from dataclasses import dataclass
import os
from pathlib import Path
import queue
import shutil
import socket
import threading
import time
from typing import Any, Callable, Iterator, Mapping, Sequence, TypeVar

from .lsp import LeanLspSession, LspCancelledError, LspProtocolError
from .models import (
    ApiError, ProjectSpec, ServerConfig, ValidationError,
    sha256_bytes, summarize_check_results, validate_relpath,
)
from .pool import CheckGate, LspPool, WorkspaceMailbox
from .projects import ProjectManager, has_base_module_olean, materialize_workspace_from_project
from .sandbox import (
    Sandbox, auto_size_concurrency, detect_sandbox, read_host_memory_bytes,
    read_open_fd_count, read_process_tree_max_vmas, read_process_tree_pss_bytes,
)
from .workspaces import WorkspaceManager, WorkspaceRecord, workspace_ro_paths, write_file_atomic

_T = TypeVar("_T")


def _prune_empty_parents(path: Path, stop_dir: Path) -> None:
    cur, stop = path.parent, stop_dir.resolve()
    while cur.resolve() != stop:
        try:
            cur.rmdir()
            cur = cur.parent
        except OSError:
            break


def _goal_response(
    project: ProjectSpec, rel_file: str, line: int, col: int | None,
    goal_data: Mapping[str, Any], elapsed_s: float, *, workspace_id: str | None = None,
) -> dict[str, Any]:
    resp: dict[str, Any] = {
        "ok": True, "project": project.name, "toolchain": project.toolchain,
        "file": rel_file, "line": line, "elapsed_ms": round(elapsed_s * 1000.0, 2), **goal_data,
    }
    if workspace_id is not None:
        resp["workspace_id"] = workspace_id
    if col is not None:
        resp["col"] = col
    return resp


def _query_goal(
    session: LeanLspSession, rel_file: str, line: int, col: int | None,
    deadline: float, cancel_check: Callable[[], bool] | None,
) -> dict[str, Any]:
    rem = max(0.05, deadline - time.monotonic())
    if col is None:
        return session.goal_for_line(rel_file, line, timeout=rem, cancel_check=cancel_check)
    goals = session.goal(rel_file, line, col, timeout=rem, cancel_check=cancel_check)
    return {"goals": goals, "goal_count": len(goals)}


@dataclass
class _EphemeralSlot:
    key: str
    project_name: str
    path: Path
    materialized: bool = False
    project_path: Path | None = None


class _EphemeralProjectSlots:
    """Bounded LIFO pool of ephemeral check slots for one project."""

    def __init__(self, project_name: str, base_dir: Path, count: int) -> None:
        self.project_name, self.base_dir = project_name, base_dir
        self.slots = [_EphemeralSlot(f"__ephemeral__:{project_name}:{i}", project_name, base_dir / f"slot-{i}") for i in range(max(1, count))]
        self.available: queue.LifoQueue[_EphemeralSlot] = queue.LifoQueue()
        for slot in self.slots:
            self.available.put(slot)


class LeanServerEngine:
    """Coordinates projects, workspaces, LSP pool, concurrency gates, cache, and watchdog."""

    def __init__(
        self, config: ServerConfig, *,
        memory_reader: Callable[[], tuple[int, int]] | None = None,
        session_pss_reader: Callable[[int], int] | None = None,
        axioms_runner: Callable[..., Any] | None = None,
        on_shutdown: Callable[[], None] | None = None,
    ) -> None:
        self.config = config
        self._memory_reader = memory_reader or read_host_memory_bytes
        self._session_pss_reader = session_pss_reader or read_process_tree_pss_bytes
        self._axioms_runner, self._on_shutdown = axioms_runner, on_shutdown
        self._started_mono, self._state = time.monotonic(), "ready"
        self._stop_event, self._shutdown_lock = threading.Event(), threading.Lock()
        self._ephemeral_root = self.config.work_root / "ephemeral"
        self._ephemeral_root.mkdir(parents=True, exist_ok=True)

        total_ram, _ = self._memory_reader()
        self._cpu_count = os.cpu_count() or 1
        auto = auto_size_concurrency(total_ram, self._cpu_count)
        self.max_lsp_sessions = auto["max_lsp_sessions"] if config.max_lsp_sessions is None else config.max_lsp_sessions
        self.lsp_threads_per_session = auto["lsp_threads_per_session"] if config.lsp_threads_per_session is None else config.lsp_threads_per_session
        self.max_concurrent_checks = self.max_lsp_sessions if config.max_concurrent_checks is None else config.max_concurrent_checks
        self.ephemeral_slots_per_project = self.max_lsp_sessions if config.ephemeral_slots_per_project is None else config.ephemeral_slots_per_project
        self.max_session_mem_mb = auto["max_session_mem_mb"] if config.max_session_mem_mb is None else config.max_session_mem_mb

        self.sandbox: Sandbox = detect_sandbox(config.sandbox_mode, extra_ro_binds=config.extra_ro_binds)
        self.project_manager = ProjectManager(config.projects, config.work_root, max_promoted_layers=config.max_promoted_layers)
        self.workspace_manager = WorkspaceManager(config.work_root)
        self.check_gate, self.mailbox = CheckGate(self.max_concurrent_checks), WorkspaceMailbox()

        self._ephemeral_lock = threading.RLock()
        self._ephemeral_pools: dict[str, _EphemeralProjectSlots] = {}
        self._ephemeral_slot_map: dict[str, tuple[_EphemeralSlot, ProjectSpec]] = {}
        self._cache_lock = threading.Lock()
        self._ephemeral_cache: OrderedDict[tuple[str, str, str, str], dict[str, Any]] = OrderedDict()
        self._cache_hits = self._cache_misses = 0

        self.lsp_pool = LspPool(self.max_lsp_sessions, self._spawn_lsp_session, pss_reader=self._session_pss_reader)
        self._watchdog_thread: threading.Thread | None = None
        if config.watchdog_interval_s > 0:
            self._watchdog_thread = threading.Thread(target=self._watchdog_loop, name="lean-server-watchdog", daemon=True)
            self._watchdog_thread.start()

    def _ensure_ready(self) -> None:
        if self._state != "ready":
            raise ApiError(503, "server_shutting_down", "server is shutting down", retryable=True)

    def _spawn_lsp_session(self, key: str) -> LeanLspSession:
        with self._ephemeral_lock:
            eph_info = self._ephemeral_slot_map.get(key)
        if eph_info is not None:
            slot, project = eph_info
            ws_dir, dep_mode = slot.path, "never"
        else:
            ws_rec = self.workspace_manager.get(key)
            project, ws_dir, dep_mode = ws_rec.project, ws_rec.path, "always"
        return LeanLspSession(
            ws_dir, toolchain_dir=project.toolchain_dir, sandbox=self.sandbox,
            ro_paths=workspace_ro_paths(ws_dir, project), lean_threads=self.lsp_threads_per_session,
            max_open_files=self.config.max_open_files, init_timeout=self.config.lsp_init_timeout_s,
            max_memory_mb=self.config.lsp_max_memory_mb, max_heartbeats=self.config.lsp_max_heartbeats,
            dependency_build_mode=dep_mode, server_argv=self.config.lsp_server_argv,
        )

    @contextmanager
    def _acquire_ephemeral_slot(
        self, project: ProjectSpec, *, deadline: float, cancel_check: Callable[[], bool] | None = None,
    ) -> Iterator[_EphemeralSlot]:
        with self._ephemeral_lock:
            pool = self._ephemeral_pools.get(project.name)
            if pool is None:
                pool = _EphemeralProjectSlots(project.name, self._ephemeral_root / project.name, self.ephemeral_slots_per_project)
                self._ephemeral_pools[project.name] = pool
        slot: _EphemeralSlot | None = None
        while slot is None:
            if cancel_check is not None and cancel_check():
                raise LspCancelledError("request cancelled while waiting for ephemeral slot")
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise ApiError(503, "ephemeral_slots_busy", f"all ephemeral slots for project {project.name!r} are busy", retryable=True)
            try:
                slot = pool.available.get(timeout=min(remaining, 0.05 if cancel_check is not None else 0.25))
            except queue.Empty:
                continue
        try:
            if not slot.materialized or slot.project_path != project.path or not slot.path.is_dir():
                shutil.rmtree(slot.path, ignore_errors=True)
                materialize_workspace_from_project(project, slot.path, seed_sources=True)
                slot.materialized, slot.project_path = True, project.path
            with self._ephemeral_lock:
                self._ephemeral_slot_map[slot.key] = (slot, project)
            yield slot
        finally:
            pool.available.put(slot)

    def _on_layer_removed(self, layer_name: str) -> None:
        with self._ephemeral_lock:
            pool = self._ephemeral_pools.pop(layer_name, None)
            slot_keys = [s.key for s in pool.slots] if pool is not None else []
            for key in slot_keys:
                self._ephemeral_slot_map.pop(key, None)
        for key in slot_keys:
            self.lsp_pool.evict(key, only_if_idle=False, force_kill=True)
        if pool is not None:
            shutil.rmtree(pool.base_dir, ignore_errors=True)
        with self._cache_lock:
            for k in [k for k in self._ephemeral_cache if k[0] == layer_name]:
                self._ephemeral_cache.pop(k, None)

    def _map_lsp_exception(self, exc: Exception, *, operation: str) -> ApiError:
        if isinstance(exc, TimeoutError):
            return ApiError(504, f"{operation}_timeout", str(exc), retryable=True)
        if isinstance(exc, LspProtocolError):
            return ApiError(502, "lsp_protocol_error", str(exc), retryable=False)
        return ApiError(503, "lsp_error", str(exc), retryable=True)

    def _prepare_ephemeral(self, project_name: str, content: str, file_name: str) -> tuple[ProjectSpec, str]:
        self._ensure_ready()
        if not isinstance(content, str):
            raise ValidationError("content must be a string")
        rel_file = validate_relpath(file_name)
        project = self.project_manager.get_project(project_name)
        if has_base_module_olean(project, rel_file):
            raise ApiError(400, "olean_shadow_conflict", f"ephemeral file {rel_file!r} shadows compiled base module in project {project.name!r}")
        return project, rel_file

    def _run_in_ephemeral_slot(
        self, project: ProjectSpec, rel_file: str, content: str, *, deadline: float,
        cancel_check: Callable[[], bool] | None, operation: str, fn: Callable[[LeanLspSession], _T],
    ) -> _T:
        with self.check_gate.acquire(deadline), self._acquire_ephemeral_slot(project, deadline=deadline, cancel_check=cancel_check) as slot:
            target = slot.path / rel_file
            write_file_atomic(target, content.encode("utf-8"))
            try:
                with self.lsp_pool.acquire(slot.key, timeout_s=max(0.05, deadline - time.monotonic())) as session:
                    try:
                        return fn(session)
                    finally:
                        if rel_file != "Scratch.lean":
                            try:
                                session.close_file(rel_file)
                            except Exception:
                                pass
            except (LspCancelledError, ApiError, ValidationError):
                raise
            except Exception as exc:
                raise self._map_lsp_exception(exc, operation=operation) from exc
            finally:
                if rel_file != "Scratch.lean":
                    target.unlink(missing_ok=True)
                    _prune_empty_parents(target, slot.path)

    def _run_in_workspace(
        self, ws_id: str, rel_files: Sequence[str], *, deadline: float,
        operation: str, fn: Callable[[LeanLspSession], _T],
    ) -> tuple[WorkspaceRecord, _T]:
        ws_rec = self.workspace_manager.get(ws_id)
        with self.mailbox.acquire(ws_id, self.config.max_pending_checks_per_workspace), self.check_gate.acquire(deadline):
            with ws_rec.fs_lock:
                if ws_rec.reclaimed:
                    raise ApiError(409, "workspace_reclaimed", f"workspace was reclaimed: {ws_id}")
                for rel in rel_files:
                    if not (ws_rec.path / rel).is_file():
                        raise ApiError(404, "file_not_found", f"file not found in workspace: {rel}")
            try:
                with self.lsp_pool.acquire(ws_id, timeout_s=max(0.05, deadline - time.monotonic())) as session:
                    out = fn(session)
            except (LspCancelledError, ApiError, ValidationError):
                raise
            except Exception as exc:
                raise self._map_lsp_exception(exc, operation=operation) from exc
            ws_rec.last_used_mono = time.monotonic()
        return ws_rec, out

    def health(self) -> dict[str, Any]:
        total_bytes, avail_bytes = self._memory_reader()
        try:
            pss_bytes = self._session_pss_reader(os.getpid())
        except Exception:
            pss_bytes = 0
        warm, busy = self.lsp_pool.stats()
        in_flight, queued = self.check_gate.stats()
        with self._cache_lock:
            cache_entries, cache_hits, cache_misses = len(self._ephemeral_cache), self._cache_hits, self._cache_misses
        total_gb = round(total_bytes / (1024**3), 3)
        return {
            "ok": self._state == "ready", "state": self._state, "host": socket.gethostname(), "cpu_count": self._cpu_count,
            "uptime_s": round(time.monotonic() - self._started_mono, 3), "projects": self.project_manager.list_projects(),
            "workspaces_count": self.workspace_manager.count(), "lsp_warm": warm, "lsp_busy": busy,
            "lsp_max_sessions": self.max_lsp_sessions, "checks_in_flight": in_flight, "checks_queued": queued,
            "ephemeral_cache_entries": cache_entries, "ephemeral_cache_hits": cache_hits, "ephemeral_cache_misses": cache_misses,
            "host_ram_total_gb": total_gb, "mem_total_gb": total_gb, "host_ram_available_gb": round(avail_bytes / (1024**3), 3),
            "process_pss_gb": round(pss_bytes / (1024**3), 3), "peak_child_vmas": read_process_tree_max_vmas(os.getpid()),
            "open_fds": read_open_fd_count(), "sandbox_mode": self.sandbox.mode, "lsp_threads_per_session": self.lsp_threads_per_session,
        }

    def projects(self) -> list[dict[str, Any]]:
        return self.project_manager.list_projects()

    def check_ephemeral(self, project_name: str, content: str, *, file_name: str = "Scratch.lean", timeout_s: float = 120.0, cancel_check: Callable[[], bool] | None = None) -> dict[str, Any]:
        t0 = time.monotonic()
        project, rel_file = self._prepare_ephemeral(project_name, content, file_name)
        cache_key = (project.name, str(project.path), rel_file, sha256_bytes(content.encode("utf-8")))
        if self.config.ephemeral_cache_size > 0:
            with self._cache_lock:
                cached = self._ephemeral_cache.get(cache_key)
                if cached is not None:
                    self._ephemeral_cache.move_to_end(cache_key)
                    self._cache_hits += 1
                    return {
                        **cached,
                        "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
                        "lsp_elapsed_ms": 0.0,
                        "cache_hit": True,
                        "cached": True,
                    }
                self._cache_misses += 1
        deadline = t0 + max(0.1, float(timeout_s))
        lsp_res = self._run_in_ephemeral_slot(
            project, rel_file, content, deadline=deadline, cancel_check=cancel_check, operation="check",
            fn=lambda s: s.check(rel_file, timeout=max(0.05, deadline - time.monotonic()), cancel_check=cancel_check),
        )
        summary = summarize_check_results([lsp_res], elapsed_s=time.monotonic() - t0)
        summary.update({"project": project.name, "toolchain": project.toolchain, "file": rel_file, "cache_hit": False, "cached": False})
        if self.config.ephemeral_cache_size > 0:
            with self._cache_lock:
                self._ephemeral_cache[cache_key] = dict(summary)
                self._ephemeral_cache.move_to_end(cache_key)
                while len(self._ephemeral_cache) > self.config.ephemeral_cache_size:
                    self._ephemeral_cache.popitem(last=False)
        return summary

    def goal_ephemeral(self, project_name: str, content: str, line: int, col: int | None = None, *, file_name: str = "Scratch.lean", timeout_s: float = 30.0, cancel_check: Callable[[], bool] | None = None) -> dict[str, Any]:
        project, rel_file = self._prepare_ephemeral(project_name, content, file_name)
        t0 = time.monotonic()
        deadline = t0 + max(0.1, float(timeout_s))
        goal_data = self._run_in_ephemeral_slot(
            project, rel_file, content, deadline=deadline, cancel_check=cancel_check, operation="goal",
            fn=lambda s: _query_goal(s, rel_file, line, col, deadline, cancel_check),
        )
        return _goal_response(project, rel_file, line, col, goal_data, time.monotonic() - t0)

    def batch_check(self, project_name: str, items: Sequence[Mapping[str, Any]], *, timeout_s: float = 120.0, max_workers: int | None = None, cancel_check: Callable[[], bool] | None = None) -> dict[str, Any]:
        self._ensure_ready()
        project, t0 = self.project_manager.get_project(project_name), time.monotonic()
        if not items:
            return {"ok": True, "project": project.name, "toolchain": project.toolchain, "count": 0, "passed": 0, "failed": 0, "elapsed_ms": 0.0, "results": []}
        if max_workers is not None and max_workers < 1:
            raise ValidationError("max_workers must be >= 1")
        cap = self.max_concurrent_checks if max_workers is None else min(self.max_concurrent_checks, max_workers)

        def _run_one(item: Mapping[str, Any]) -> dict[str, Any]:
            if not isinstance(item, Mapping) or not isinstance(item.get("content"), str):
                return ApiError(400, "invalid_item", "batch item must have string 'content'").to_dict()
            fname = item.get("file") or item.get("file_name") or "Scratch.lean"
            try:
                res = self.check_ephemeral(project.name, item["content"], file_name=str(fname), timeout_s=float(item.get("timeout_s", timeout_s)), cancel_check=cancel_check)
            except ApiError as exc:
                res = exc.to_dict()
            except ValidationError as exc:
                res = ApiError(400, "invalid_request", str(exc)).to_dict()
            return {**res, "id": item["id"]} if "id" in item else res

        with ThreadPoolExecutor(max_workers=max(1, min(len(items), cap)), thread_name_prefix="lean-batch") as pool:
            results = [f.result() for f in [pool.submit(_run_one, item) for item in items]]
        passed = sum(1 for r in results if r.get("ok"))
        return {"ok": passed == len(results), "project": project.name, "toolchain": project.toolchain, "count": len(results), "passed": passed, "failed": len(results) - passed, "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2), "results": results}

    def sync_workspace(self, ws_id: str, project_name: str, files: Mapping[str, str], *, deleted_files: Sequence[str] = (), full: bool = True) -> dict[str, Any]:
        self._ensure_ready()
        return self.workspace_manager.sync(
            ws_id, self.project_manager.get_project(project_name), files, deleted_files=deleted_files, full=full,
            on_file_events=lambda rec, ev: self.lsp_pool.notify_if_warm(rec.workspace_id, ev),
        )

    def check_workspace(self, ws_id: str, files: Sequence[str], *, timeout_s: float = 120.0, cancel_check: Callable[[], bool] | None = None) -> dict[str, Any]:
        self._ensure_ready()
        if not files:
            raise ValidationError("files must be non-empty")
        rel_files, t0 = [validate_relpath(f) for f in files], time.monotonic()
        deadline = t0 + max(0.1, float(timeout_s))
        ws_rec, results = self._run_in_workspace(
            ws_id, rel_files, deadline=deadline, operation="check",
            fn=lambda s: [s.check(rel, timeout=max(0.05, deadline - time.monotonic()), cancel_check=cancel_check) for rel in rel_files],
        )
        summary = summarize_check_results(results, elapsed_s=time.monotonic() - t0)
        summary.update({"workspace_id": ws_id, "project": ws_rec.project.name, "toolchain": ws_rec.project.toolchain})
        return summary

    def goal_workspace(self, ws_id: str, file_path: str, line: int, col: int | None = None, *, timeout_s: float = 30.0, cancel_check: Callable[[], bool] | None = None) -> dict[str, Any]:
        self._ensure_ready()
        rel_file, t0 = validate_relpath(file_path), time.monotonic()
        deadline = t0 + max(0.1, float(timeout_s))
        ws_rec, goal_data = self._run_in_workspace(
            ws_id, [rel_file], deadline=deadline, operation="goal",
            fn=lambda s: _query_goal(s, rel_file, line, col, deadline, cancel_check),
        )
        return _goal_response(ws_rec.project, rel_file, line, col, goal_data, time.monotonic() - t0, workspace_id=ws_id)

    def build_workspace(self, ws_id: str, *, targets: Sequence[str] = (), old: bool = True, timeout_s: float | None = None, invalidate_dependents_of: Sequence[str] | None = None) -> dict[str, Any]:
        self._ensure_ready()
        ws_rec = self.workspace_manager.get(ws_id)
        with self.mailbox.acquire(ws_id, self.config.max_pending_checks_per_workspace):
            self.lsp_pool.evict(ws_id, only_if_idle=False, force_kill=False)
            res = self.workspace_manager.build(
                ws_rec, targets=targets, old=old,
                timeout_s=self.config.default_build_timeout_s if timeout_s is None else float(timeout_s),
                invalidate_dependents_of=invalidate_dependents_of, sandbox=self.sandbox, lean_threads=self.lsp_threads_per_session,
            )
        return {**res, "workspace_id": ws_id, "project": ws_rec.project.name}

    def axioms_workspace(self, ws_id: str, module: str, declarations: Sequence[str], *, timeout_s: float = 60.0) -> dict[str, Any]:
        self._ensure_ready()
        ws_rec = self.workspace_manager.get(ws_id)
        with self.mailbox.acquire(ws_id, self.config.max_pending_checks_per_workspace):
            res = self.workspace_manager.inspect_axioms(
                ws_rec, module, declarations, timeout_s=timeout_s, sandbox=self.sandbox, runner_override=self._axioms_runner,
            )
        return {**res, "workspace_id": ws_id, "project": ws_rec.project.name}

    def promote_workspace(self, ws_id: str, *, name: str) -> dict[str, Any]:
        self._ensure_ready()
        spec = self.project_manager.promote_workspace(self.workspace_manager.get(ws_id), name, active_workspaces_fn=self.workspace_manager.list_active, on_evict_fn=self._on_layer_removed)
        return {"ok": True, "layer": spec.to_dict()}

    def delete_workspace(self, ws_id: str) -> dict[str, Any]:
        self._ensure_ready()
        self.workspace_manager.get(ws_id)
        self.lsp_pool.evict(ws_id, only_if_idle=False, force_kill=True)
        self.workspace_manager.delete(ws_id)
        return {"ok": True, "deleted": ws_id}

    def delete_layer(self, name: str) -> dict[str, Any]:
        self._ensure_ready()
        return self.project_manager.delete_layer(name, active_workspaces_fn=self.workspace_manager.list_active, reap_ephemeral_fn=self._on_layer_removed)

    def _memory_used_pct(self) -> float:
        total, avail = self._memory_reader()
        return 0.0 if total <= 0 else max(0.0, min(100.0, ((total - avail) / total) * 100.0))

    def run_watchdog_tick(self) -> None:
        if self.max_session_mem_mb and self.max_session_mem_mb > 0:
            cap = self.max_session_mem_mb * 1024 * 1024
            for key, pss in self.lsp_pool.session_pss_map().items():
                if pss > cap and not self.lsp_pool.evict(key, only_if_idle=True, force_kill=False):
                    self.lsp_pool.evict(key, only_if_idle=False, force_kill=True)
        used_pct = self._memory_used_pct()
        if used_pct >= self.config.memory_critical_limit_pct:
            for key, _ in sorted(self.lsp_pool.session_pss_map().items(), key=lambda kv: kv[1], reverse=True):
                self.lsp_pool.evict(key, only_if_idle=False, force_kill=True)
                if self._memory_used_pct() < self.config.memory_critical_limit_pct:
                    break
        elif used_pct >= self.config.memory_soft_limit_pct:
            for key, _ in sorted(self.lsp_pool.session_pss_map().items(), key=lambda kv: kv[1], reverse=True):
                if self.lsp_pool.evict(key, only_if_idle=True, force_kill=False) and self._memory_used_pct() < self.config.memory_soft_limit_pct:
                    break
        if self.config.file_idle_ttl_s > 0:
            self.lsp_pool.close_idle_files_older_than(self.config.file_idle_ttl_s)
        if self.config.lsp_idle_ttl_s > 0:
            self.lsp_pool.evict_idle_older_than(self.config.lsp_idle_ttl_s)
        if self.config.workspace_ttl_s > 0:
            for ws_id in self.workspace_manager.collect_expired(self.config.workspace_ttl_s):
                if self.mailbox.pending(ws_id) == 0:
                    self.lsp_pool.evict(ws_id, only_if_idle=True, force_kill=False)
                    if ws_id not in self.lsp_pool.session_pss_map():
                        self.workspace_manager.delete(ws_id)

    def _watchdog_loop(self) -> None:
        interval = max(0.05, float(self.config.watchdog_interval_s))
        while not self._stop_event.wait(interval):
            try:
                self.run_watchdog_tick()
            except Exception:
                pass

    def shutdown(self) -> None:
        with self._shutdown_lock:
            if self._state != "ready":
                return
            self._state = "shutting_down"
            self._stop_event.set()
        if self._watchdog_thread is not None and self._watchdog_thread.is_alive():
            self._watchdog_thread.join(timeout=3.0)
        self.lsp_pool.evict_all()
        if self._on_shutdown is not None:
            try:
                self._on_shutdown()
            except Exception:
                pass
        with self._shutdown_lock:
            self._state = "stopped"
