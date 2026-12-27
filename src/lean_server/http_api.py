"""HTTP/1.1 transport (TCP + Unix socket) for `lean-server`."""

from __future__ import annotations

from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import hmac
import json
import logging
import os
from pathlib import Path
import re
import select
import signal
import socket
import socketserver
import threading
from typing import Any, Callable, Mapping
from urllib.parse import unquote, urlsplit

from .lsp import LspCancelledError
from .models import ApiError, ServerConfig, ValidationError, validate_identifier

_LOG = logging.getLogger("lean_server.http")
_MAX_BODY_BYTES = 64 * 1024 * 1024  # 64 MiB
RouteHandler = Callable[[Any, dict[str, Any], dict[str, str], Callable[[], bool]], Any]


def _s(b: Mapping[str, Any], k: str, default: str | None = None) -> str:
    v = b.get(k)
    if v is None and default is not None:
        return default
    if not isinstance(v, str):
        raise ValidationError(f"field {k!r} must be a string")
    return v


def _i(b: Mapping[str, Any], k: str, *, req: bool = False) -> int | None:
    v = b.get(k)
    if v is None:
        if req:
            raise ValidationError(f"field {k!r} must be an integer")
        return None
    if isinstance(v, bool) or not isinstance(v, int):
        raise ValidationError(f"field {k!r} must be an integer")
    return v


def _t(b: Mapping[str, Any], k: str, default: float | None) -> float | None:
    v = b.get(k)
    if v is None:
        return default
    if isinstance(v, bool) or not isinstance(v, (int, float)) or v <= 0:
        raise ValidationError(f"field {k!r} must be a positive number")
    return float(v)


def _b(b: Mapping[str, Any], k: str, default: bool) -> bool:
    v = b.get(k)
    if v is None:
        return default
    if not isinstance(v, bool):
        raise ValidationError(f"field {k!r} must be a boolean")
    return v


def _sl(b: Mapping[str, Any], k: str, *, req: bool = False) -> list[str] | None:
    v = b.get(k)
    if v is None:
        if req:
            raise ValidationError(f"field {k!r} must be a list of strings")
        return None
    if not isinstance(v, list) or not all(isinstance(x, str) for x in v):
        raise ValidationError(f"field {k!r} must be a list of strings")
    return v


def _wid(p: Mapping[str, str]) -> str:
    return validate_identifier(unquote(p["ws_id"]), "workspace id")


def _h_batch(e: Any, b: dict[str, Any], _p: dict[str, str], c: Callable[[], bool]) -> Any:
    items = b.get("items")
    if not isinstance(items, list):
        raise ValidationError("field 'items' must be a list")
    return e.batch_check(_s(b, "project"), items, timeout_s=_t(b, "timeout_s", 120.0) or 120.0, max_workers=_i(b, "max_workers"), cancel_check=c)


def _h_ws_sync(e: Any, b: dict[str, Any], p: dict[str, str], _c: Callable[[], bool]) -> Any:
    files = b.get("files")
    if not isinstance(files, dict) or not all(isinstance(k, str) and isinstance(v, str) for k, v in files.items()):
        raise ValidationError("field 'files' must map paths to file contents")
    return e.sync_workspace(_wid(p), _s(b, "project"), files, deleted_files=tuple(_sl(b, "deleted_files") or ()), full=_b(b, "full", True))


_ROUTES: tuple[tuple[str, re.Pattern[str], RouteHandler], ...] = (
    ("GET", re.compile(r"^/v1/health$"), lambda e, _b, _p, _c: e.health()),
    ("GET", re.compile(r"^/v1/projects$"), lambda e, _b, _p, _c: {"ok": True, "projects": e.projects()}),
    ("POST", re.compile(r"^/v1/check$"), lambda e, b, _p, c: e.check_ephemeral(_s(b, "project"), _s(b, "content"), file_name=_s(b, "file", "Scratch.lean"), timeout_s=_t(b, "timeout_s", 120.0) or 120.0, cancel_check=c)),
    ("POST", re.compile(r"^/v1/goal$"), lambda e, b, _p, c: e.goal_ephemeral(_s(b, "project"), _s(b, "content"), _i(b, "line", req=True), _i(b, "col"), file_name=_s(b, "file", "Scratch.lean"), timeout_s=_t(b, "timeout_s", 30.0) or 30.0, cancel_check=c)),
    ("POST", re.compile(r"^/v1/batch/check$"), _h_batch),
    ("POST", re.compile(r"^/v1/workspaces/(?P<ws_id>[^/]+)/sync$"), _h_ws_sync),
    ("POST", re.compile(r"^/v1/workspaces/(?P<ws_id>[^/]+)/check$"), lambda e, b, p, c: e.check_workspace(_wid(p), _sl(b, "files", req=True), timeout_s=_t(b, "timeout_s", 120.0) or 120.0, cancel_check=c)),
    ("POST", re.compile(r"^/v1/workspaces/(?P<ws_id>[^/]+)/goal$"), lambda e, b, p, c: e.goal_workspace(_wid(p), _s(b, "file"), _i(b, "line", req=True), _i(b, "col"), timeout_s=_t(b, "timeout_s", 30.0) or 30.0, cancel_check=c)),
    ("POST", re.compile(r"^/v1/workspaces/(?P<ws_id>[^/]+)/build$"), lambda e, b, p, _c: e.build_workspace(_wid(p), targets=tuple(_sl(b, "targets") or ()), old=_b(b, "old", True), timeout_s=_t(b, "timeout_s", None), invalidate_dependents_of=_sl(b, "invalidate_dependents_of"))),
    ("POST", re.compile(r"^/v1/workspaces/(?P<ws_id>[^/]+)/axioms$"), lambda e, b, p, _c: e.axioms_workspace(_wid(p), _s(b, "module"), _sl(b, "declarations", req=True), timeout_s=_t(b, "timeout_s", 60.0) or 60.0)),
    ("POST", re.compile(r"^/v1/workspaces/(?P<ws_id>[^/]+)/promote$"), lambda e, b, p, _c: e.promote_workspace(_wid(p), name=_s(b, "name"))),
    ("DELETE", re.compile(r"^/v1/workspaces/(?P<ws_id>[^/]+)$"), lambda e, _b, p, _c: e.delete_workspace(_wid(p))),
    ("DELETE", re.compile(r"^/v1/layers/(?P<name>[^/]+)$"), lambda e, _b, p, _c: e.delete_layer(validate_identifier(unquote(p["name"]), "layer name"))),
)


class _ThreadingTCPServer(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = 128


class _ThreadingUnixServer(socketserver.ThreadingMixIn, socketserver.UnixStreamServer):
    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = 128

    def server_bind(self) -> None:
        super().server_bind()
        os.chmod(self.server_address, 0o600)
        self.server_name = "localhost"
        self.server_port = 0


def _make_handler(engine: Any, bearer_token: str | None) -> type[BaseHTTPRequestHandler]:
    token_bytes = bearer_token.encode("utf-8") if bearer_token else None

    class LeanRequestHandler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def address_string(self) -> str:
            addr = self.client_address
            return str(addr[0]) if isinstance(addr, tuple) and addr else "unix"

        def log_message(self, fmt: str, *args: Any) -> None:
            _LOG.debug("%s - %s", self.address_string(), fmt % args)

        def _client_disconnected(self) -> bool:
            sock = self.connection
            if sock is None:
                return True
            try:
                if not select.select([sock], [], [], 0.0)[0]:
                    return False
                return sock.recv(1, socket.MSG_PEEK | socket.MSG_DONTWAIT) == b""
            except BlockingIOError:
                return False
            except OSError:
                return True

        def _check_auth(self) -> None:
            if token_bytes is None:
                return
            scheme, sep, supplied = self.headers.get("Authorization", "").partition(" ")
            if not sep or scheme.lower() != "bearer" or not hmac.compare_digest(
                supplied.strip().encode("utf-8"), token_bytes
            ):
                raise ApiError(401, "unauthorized", "missing or invalid bearer token")

        def _read_json_body(self) -> dict[str, Any]:
            raw_len = self.headers.get("Content-Length")
            if raw_len is None:
                return {}
            try:
                length = int(raw_len)
            except ValueError as exc:
                raise ValidationError("invalid Content-Length header") from exc
            if length < 0:
                raise ValidationError("negative Content-Length header")
            if length > _MAX_BODY_BYTES:
                raise ApiError(413, "payload_too_large", f"request body exceeds {_MAX_BODY_BYTES} bytes")
            if length == 0:
                return {}
            try:
                parsed = json.loads(self.rfile.read(length).decode("utf-8"))
            except (UnicodeDecodeError, json.JSONDecodeError) as exc:
                raise ValidationError(f"invalid JSON body: {exc}") from exc
            if not isinstance(parsed, dict):
                raise ValidationError("JSON body must be an object")
            return parsed

        def _send_json(self, status: int, payload: Any, *, extra: Mapping[str, str] | None = None) -> None:
            data = json.dumps(payload, ensure_ascii=False).encode("utf-8")
            try:
                self.send_response(status)
                self.send_header("Content-Type", "application/json; charset=utf-8")
                self.send_header("Content-Length", str(len(data)))
                self.send_header("Connection", "close")
                for k, v in (extra or {}).items():
                    self.send_header(k, v)
                self.end_headers()
                self.wfile.write(data)
            except OSError:
                pass

        def _dispatch(self, method: str) -> None:
            path = urlsplit(self.path).path.rstrip("/") or "/"
            try:
                self._check_auth()
                handler: RouteHandler | None = None
                params: dict[str, str] = {}
                path_matched = False
                for r_method, pat, fn in _ROUTES:
                    m = pat.match(path)
                    if m is not None:
                        path_matched = True
                        if r_method == method:
                            handler, params = fn, m.groupdict()
                            break
                if handler is None:
                    if path_matched:
                        raise ApiError(405, "method_not_allowed", f"method {method} not allowed for {path}")
                    raise ApiError(404, "not_found", f"unknown route: {method} {path}")
                body = self._read_json_body() if method == "POST" else {}
                self._send_json(200, handler(engine, body, params, self._client_disconnected))
            except LspCancelledError as exc:
                self._send_json(499, ApiError(499, "client_closed", str(exc) or "request cancelled").to_dict())
            except ApiError as exc:
                self._send_json(exc.status, exc.to_dict(), extra={"WWW-Authenticate": "Bearer"} if exc.status == 401 else None)
            except (ValidationError, ValueError, TypeError) as exc:
                self._send_json(400, ApiError(400, "invalid_request", str(exc)).to_dict())
            except Exception as exc:  # noqa: BLE001
                _LOG.exception("unhandled error in %s %s", method, path)
                self._send_json(500, ApiError(500, "internal_error", str(exc)).to_dict())

        def do_GET(self) -> None: self._dispatch("GET")
        def do_POST(self) -> None: self._dispatch("POST")
        def do_DELETE(self) -> None: self._dispatch("DELETE")

    return LeanRequestHandler


class LeanHttpServer:
    """Multi-threaded HTTP/1.1 server supporting TCP, Unix sockets, and signal-safe shutdown."""

    def __init__(
        self,
        engine: Any,
        config: ServerConfig | None = None,
        *,
        host: str | None = None,
        port: int | None = None,
        socket_path: Path | str | None = None,
        bearer_token: str | None = None,
    ) -> None:
        cfg = config if config is not None else getattr(engine, "config", None)
        self.engine = engine
        self.host = host if host is not None else (cfg.host if cfg is not None else "127.0.0.1")
        self.port = port if port is not None else (cfg.port if cfg is not None else 8765)
        raw_sock = socket_path if socket_path is not None else (cfg.socket_path if cfg is not None else None)
        self.socket_path = Path(raw_sock) if raw_sock is not None else None
        self.bearer_token = bearer_token if bearer_token is not None else (cfg.bearer_token if cfg is not None else None)

        self._lock = threading.Lock()
        self._serving = self._closed = self._pipe_closed = False
        self._wake_r, self._wake_w = os.pipe()
        self._watcher: threading.Thread | None = None
        self._bg_thread: threading.Thread | None = None

        handler_cls = _make_handler(engine, self.bearer_token)
        serve_unix = self.socket_path is not None
        serve_tcp = not (serve_unix and self.host == "" and self.port == 0)
        self._tcp_server: _ThreadingTCPServer | None = None
        self._unix_server: _ThreadingUnixServer | None = None
        self._servers: list[socketserver.BaseServer] = []
        try:
            if serve_tcp:
                self._tcp_server = _ThreadingTCPServer((self.host, self.port), handler_cls)
                self._servers.append(self._tcp_server)
            if serve_unix and self.socket_path is not None:
                self.socket_path.parent.mkdir(parents=True, exist_ok=True)
                if self.socket_path.is_socket():
                    self.socket_path.unlink()
                elif self.socket_path.exists():
                    raise ValidationError(f"socket path exists and is not a socket: {self.socket_path}")
                self._unix_server = _ThreadingUnixServer(str(self.socket_path), handler_cls)
                self._servers.append(self._unix_server)
        except Exception:
            for srv in self._servers:
                srv.server_close()
            self._close_pipe()
            raise

    @property
    def server_port(self) -> int | None:
        return int(self._tcp_server.server_address[1]) if self._tcp_server is not None else None

    @property
    def url(self) -> str | None:
        return f"http://{self.host}:{self.server_port}" if self._tcp_server is not None else None

    def request_shutdown(self) -> None:
        try:
            os.write(self._wake_w, b"\x01")
        except OSError:
            pass

    def install_signal_handlers(self) -> None:
        if threading.current_thread() is threading.main_thread():
            for sig in (signal.SIGINT, signal.SIGTERM):
                signal.signal(sig, lambda _s, _f: self.request_shutdown())

    def _shutdown_all(self) -> None:
        for srv in self._servers:
            try:
                srv.shutdown()
            except Exception:  # noqa: BLE001
                pass

    def _watch_pipe(self) -> None:
        try:
            os.read(self._wake_r, 64)
        except OSError:
            return
        with self._lock:
            serving = self._serving
        if serving:
            self._shutdown_all()

    def serve_forever(self, *, poll_interval: float = 0.25) -> None:
        with self._lock:
            if self._closed:
                return
            self._serving = True
            self._watcher = threading.Thread(target=self._watch_pipe, name="lean-http-shutdown", daemon=True)
            self._watcher.start()

        aux: threading.Thread | None = None
        try:
            if self._tcp_server and self._unix_server:
                aux = threading.Thread(target=self._unix_server.serve_forever, kwargs={"poll_interval": poll_interval}, daemon=True)
                aux.start()
                self._tcp_server.serve_forever(poll_interval=poll_interval)
            elif self._servers:
                self._servers[0].serve_forever(poll_interval=poll_interval)
        finally:
            if aux is not None:
                if self._unix_server is not None:
                    self._unix_server.shutdown()
                aux.join(timeout=5.0)
            with self._lock:
                self._serving = False
                watcher = self._watcher
            self.request_shutdown()
            if watcher is not None and watcher is not threading.current_thread():
                watcher.join(timeout=2.0)

    def start_background(self) -> threading.Thread:
        t = threading.Thread(target=self.serve_forever, name="lean-http-serve", daemon=True)
        with self._lock:
            self._bg_thread = t
        t.start()
        return t

    def _close_pipe(self) -> None:
        with self._lock:
            if self._pipe_closed:
                return
            self._pipe_closed = True
        for fd in (self._wake_r, self._wake_w):
            try:
                os.close(fd)
            except OSError:
                pass

    def close(self, *, shutdown_engine: bool = True) -> None:
        with self._lock:
            if self._closed:
                return
            self._closed = True
            serving, watcher, bg = self._serving, self._watcher, self._bg_thread

        self.request_shutdown()
        if serving:
            self._shutdown_all()
        for t in (watcher, bg):
            if t is not None and t is not threading.current_thread():
                t.join(timeout=5.0)
        for srv in self._servers:
            try:
                srv.server_close()
            except Exception:  # noqa: BLE001
                pass
        if self.socket_path is not None and self.socket_path.is_socket():
            try:
                self.socket_path.unlink()
            except OSError:
                pass
        self._close_pipe()
        if shutdown_engine and hasattr(self.engine, "shutdown"):
            self.engine.shutdown()

    def __enter__(self) -> LeanHttpServer: return self
    def __exit__(self, *_exc: object) -> None: self.close()
