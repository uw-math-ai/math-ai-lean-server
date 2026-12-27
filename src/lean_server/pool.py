"""Concurrency gates, per-workspace mailboxes, and LRU-bounded LSP session pool."""

from __future__ import annotations

from collections import OrderedDict
from contextlib import contextmanager
from dataclasses import dataclass
import threading
import time
from typing import Callable, Iterator, Sequence

from .lsp import LeanLspSession
from .models import ApiError
from .sandbox import read_process_tree_pss_bytes


class CheckGate:
    """Bounded global concurrency semaphore with deadline-aware admission control."""

    def __init__(self, max_concurrent: int) -> None:
        if max_concurrent < 1:
            raise ValueError("max_concurrent must be >= 1")
        self._max_concurrent = int(max_concurrent)
        self._cond = threading.Condition()
        self._in_flight = 0
        self._queued = 0

    @contextmanager
    def acquire(self, deadline: float) -> Iterator[None]:
        with self._cond:
            if self._in_flight >= self._max_concurrent:
                self._queued += 1
                try:
                    while self._in_flight >= self._max_concurrent:
                        remaining = deadline - time.monotonic()
                        if remaining <= 0:
                            raise ApiError(503, "server_overloaded", "server check concurrency limit reached", retryable=True)
                        self._cond.wait(timeout=remaining)
                finally:
                    self._queued -= 1
            self._in_flight += 1
        try:
            yield
        finally:
            with self._cond:
                self._in_flight -= 1
                self._cond.notify()

    def stats(self) -> tuple[int, int]:
        """Return `(in_flight, queued)` counts."""
        with self._cond:
            return (self._in_flight, self._queued)


class WorkspaceMailbox:
    """Per-workspace bounded pending check counter to shed excessive per-workspace load."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._pending: dict[str, int] = {}

    @contextmanager
    def acquire(self, workspace_id: str, limit: int) -> Iterator[None]:
        with self._lock:
            cur = self._pending.get(workspace_id, 0)
            if limit < 1 or cur >= limit:
                raise ApiError(
                    503, "workspace_overloaded", f"workspace {workspace_id!r} exceeded pending check limit ({limit})", retryable=True
                )
            self._pending[workspace_id] = cur + 1
        try:
            yield
        finally:
            with self._lock:
                rem = self._pending.get(workspace_id, 1) - 1
                if rem <= 0:
                    self._pending.pop(workspace_id, None)
                else:
                    self._pending[workspace_id] = rem

    def pending(self, workspace_id: str) -> int:
        with self._lock:
            return self._pending.get(workspace_id, 0)


@dataclass
class _PoolEntry:
    key: str
    session: LeanLspSession | None
    busy: bool
    last_used: float


def _safe_close(session: LeanLspSession | None, *, force: bool = False) -> None:
    if session is None:
        return
    try:
        session.force_kill() if force else session.close()
    except Exception:
        if not force:
            try:
                session.force_kill()
            except Exception:
                pass


class LspPool:
    """LRU-bounded pool of warm `LeanLspSession` instances keyed by workspace/slot ID."""

    def __init__(
        self,
        max_sessions: int,
        spawner: Callable[[str], LeanLspSession],
        *,
        pss_reader: Callable[[int], int] = read_process_tree_pss_bytes,
    ) -> None:
        if max_sessions < 1:
            raise ValueError("max_sessions must be >= 1")
        self._max_sessions = int(max_sessions)
        self._spawner = spawner
        self._pss_reader = pss_reader
        self._cond = threading.Condition()
        self._entries: OrderedDict[str, _PoolEntry] = OrderedDict()

    @contextmanager
    def acquire(self, key: str, *, timeout_s: float = 30.0) -> Iterator[LeanLspSession]:
        deadline = time.monotonic() + max(0.0, float(timeout_s))
        evicted_session: LeanLspSession | None = None
        need_spawn = False
        entry: _PoolEntry

        with self._cond:
            while True:
                existing = self._entries.get(key)
                if existing is not None:
                    if not existing.busy:
                        existing.busy = True
                        self._entries.move_to_end(key)
                        entry = existing
                        sess = existing.session
                        if sess is None or not sess.is_alive() or sess.needs_recycle:
                            evicted_session, existing.session, need_spawn = sess, None, True
                        break
                    remaining = deadline - time.monotonic()
                    if remaining <= 0:
                        raise ApiError(503, "lsp_pool_busy", f"LSP session for {key!r} is busy", retryable=True)
                    self._cond.wait(timeout=remaining)
                    continue

                if len(self._entries) < self._max_sessions:
                    entry = _PoolEntry(key=key, session=None, busy=True, last_used=time.monotonic())
                    self._entries[key] = entry
                    need_spawn = True
                    break

                victim_key = next((k for k, e in self._entries.items() if not e.busy), None)
                if victim_key is not None:
                    evicted_session = self._entries.pop(victim_key).session
                    entry = _PoolEntry(key=key, session=None, busy=True, last_used=time.monotonic())
                    self._entries[key] = entry
                    need_spawn = True
                    break

                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise ApiError(503, "lsp_pool_busy", "all LSP sessions are busy", retryable=True)
                self._cond.wait(timeout=remaining)

        _safe_close(evicted_session)
        session: LeanLspSession | None = entry.session
        if need_spawn:
            spawned: LeanLspSession | None = None
            try:
                spawned = self._spawner(key)
                if not spawned.is_alive():
                    spawned.start()
            except Exception:
                with self._cond:
                    if self._entries.get(key) is entry:
                        self._entries.pop(key, None)
                    self._cond.notify_all()
                _safe_close(spawned)
                raise
            with self._cond:
                entry.session = spawned
            session = spawned

        assert session is not None
        to_close: LeanLspSession | None = None
        try:
            yield session
        finally:
            with self._cond:
                if self._entries.get(key) is entry:
                    if session.needs_recycle or not session.is_alive():
                        self._entries.pop(key, None)
                        to_close = session
                    else:
                        entry.busy = False
                        entry.last_used = time.monotonic()
                        self._entries.move_to_end(key)
                else:
                    to_close = session
                self._cond.notify_all()
            _safe_close(to_close)

    def evict(self, key: str, *, only_if_idle: bool = True, force_kill: bool = False) -> bool:
        with self._cond:
            entry = self._entries.get(key)
            if entry is None or (only_if_idle and entry.busy):
                return False
            self._entries.pop(key, None)
            self._cond.notify_all()
        _safe_close(entry.session, force=force_kill)
        return True

    def evict_idle_older_than(self, max_idle_s: float, *, now: float | None = None) -> int:
        current = time.monotonic() if now is None else float(now)
        with self._cond:
            stale = [k for k, e in self._entries.items() if not e.busy and (current - e.last_used) >= max_idle_s]
            victims = [self._entries.pop(k).session for k in stale]
            if victims:
                self._cond.notify_all()
        for sess in victims:
            _safe_close(sess)
        return len(victims)

    def close_idle_files_older_than(self, max_idle_s: float, *, now: float | None = None) -> int:
        current = time.monotonic() if now is None else float(now)
        reserved: list[tuple[str, _PoolEntry, LeanLspSession]] = []
        with self._cond:
            for k, e in self._entries.items():
                if not e.busy and e.session is not None and e.session.is_alive():
                    e.busy = True
                    reserved.append((k, e, e.session))
        total_closed = 0
        try:
            for _, _, sess in reserved:
                try:
                    total_closed += sess.close_idle_files(max_idle_s, now=current)
                except Exception:
                    pass
        finally:
            with self._cond:
                for k, e, _ in reserved:
                    if self._entries.get(k) is e:
                        e.busy = False
                self._cond.notify_all()
        return total_closed

    def evict_all(self) -> None:
        with self._cond:
            items = [(e.busy, e.session) for e in self._entries.values()]
            self._entries.clear()
            self._cond.notify_all()
        for was_busy, sess in items:
            _safe_close(sess, force=was_busy)

    def notify_if_warm(
        self, key: str, changes: Sequence[tuple[str, int]], *, close_open_files: bool = False
    ) -> None:
        deadline = time.monotonic() + 5.0
        entry: _PoolEntry | None = None
        sess: LeanLspSession | None = None
        with self._cond:
            while True:
                cur = self._entries.get(key)
                if cur is None or cur.session is None:
                    return
                if not cur.busy:
                    cur.busy, entry, sess = True, cur, cur.session
                    break
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    return
                self._cond.wait(timeout=remaining)
        try:
            if sess is not None and sess.is_alive():
                sess.notify_watched_files(changes, close_open_files=close_open_files)
        finally:
            with self._cond:
                if entry is not None and self._entries.get(key) is entry:
                    entry.busy = False
                self._cond.notify_all()

    def session_pss_map(self) -> dict[str, int]:
        with self._cond:
            snap = [(k, e.session.pid) for k, e in self._entries.items() if e.session and e.session.pid is not None]
        return {k: self._pss_reader(pid) for k, pid in snap}

    def active_pids(self) -> list[int]:
        with self._cond:
            return [e.session.pid for e in self._entries.values() if e.session and e.session.pid is not None]

    def stats(self) -> tuple[int, int]:
        """Return `(warm, busy)` session counts."""
        with self._cond:
            return (len(self._entries), sum(1 for e in self._entries.values() if e.busy))
