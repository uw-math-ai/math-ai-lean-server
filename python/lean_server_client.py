"""Zero-dependency stdlib Python 3.11+ client for `lean-server`."""

from __future__ import annotations

import http.client
import json
import os
from pathlib import Path
import socket
from typing import Any, Mapping, Sequence
from urllib.parse import quote, urlsplit


class ClientApiError(RuntimeError):
    """Structured error raised when `lean-server` returns a non-2xx HTTP response."""

    def __init__(
        self,
        status: int,
        code: str,
        message: str,
        *,
        blame: str = "server",
        retryable: bool = False,
        details: Mapping[str, Any] | None = None,
    ) -> None:
        super().__init__(f"HTTP {status} [{code}]: {message}")
        self.status = int(status)
        self.code = str(code)
        self.blame = str(blame)
        self.message = str(message)
        self.retryable = bool(retryable)
        self.details = dict(details) if details else {}


class _UnixHTTPConnection(http.client.HTTPConnection):
    def __init__(self, socket_path: Path, timeout: float) -> None:
        super().__init__("localhost", timeout=timeout)
        self._socket_path = str(socket_path)

    def connect(self) -> None:
        sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sock.settimeout(self.timeout)
        sock.connect(self._socket_path)
        self.sock = sock


class LeanServerClient:
    """Thread-safe HTTP/1.1 client for TCP (`http`/`https`) and Unix domain sockets."""

    def __init__(
        self,
        *,
        url: str | None = None,
        socket_path: Path | str | None = None,
        token: str | None = None,
        timeout_s: float = 180.0,
    ) -> None:
        self.socket_path: Path | None = None
        self.url: str | None = None
        self._scheme = "unix"
        self._host = "localhost"
        self._port: int | None = None
        self._base_path = ""

        env_url = os.environ.get("LEAN_SERVER_URL")
        env_sock = os.environ.get("LEAN_SERVER_SOCKET")
        if socket_path is not None:
            self.socket_path = Path(socket_path)
        elif url is None and env_url is None and env_sock:
            self.socket_path = Path(env_sock)
        else:
            resolved = url if url is not None else (env_url or "http://127.0.0.1:8765")
            parts = urlsplit(resolved)
            if parts.scheme not in ("http", "https") or not parts.hostname:
                raise ValueError(f"invalid lean-server URL: {resolved!r}")
            self.url = resolved.rstrip("/")
            self._scheme = parts.scheme
            self._host = parts.hostname
            self._port = parts.port
            self._base_path = parts.path.rstrip("/")

        self.token = token if token is not None else os.environ.get("LEAN_SERVER_TOKEN")
        self.timeout_s = float(timeout_s)

    def _open_connection(self, timeout_s: float) -> http.client.HTTPConnection:
        if self.socket_path is not None:
            return _UnixHTTPConnection(self.socket_path, timeout=timeout_s)
        if self._scheme == "https":
            return http.client.HTTPSConnection(self._host, self._port, timeout=timeout_s)
        return http.client.HTTPConnection(self._host, self._port, timeout=timeout_s)

    def _request(
        self,
        method: str,
        path: str,
        payload: Mapping[str, Any] | None = None,
        *,
        timeout_s: float | None = None,
    ) -> Any:
        eff_timeout = self.timeout_s if timeout_s is None else max(self.timeout_s, float(timeout_s) + 15.0)
        headers: dict[str, str] = {"Accept": "application/json"}
        if self.token:
            headers["Authorization"] = f"Bearer {self.token}"

        body_bytes: bytes | None = None
        if payload is not None:
            body_bytes = json.dumps(payload, ensure_ascii=False).encode("utf-8")
            headers["Content-Type"] = "application/json; charset=utf-8"
            headers["Content-Length"] = str(len(body_bytes))

        conn = self._open_connection(eff_timeout)
        try:
            conn.request(method, f"{self._base_path}{path}", body=body_bytes, headers=headers)
            resp = conn.getresponse()
            raw, status, reason = resp.read(), resp.status, resp.reason
        finally:
            conn.close()

        parsed: Any = None
        if raw:
            try:
                parsed = json.loads(raw.decode("utf-8"))
            except (UnicodeDecodeError, json.JSONDecodeError):
                parsed = None

        if status >= 400:
            if isinstance(parsed, dict) and isinstance(parsed.get("error"), dict):
                err = parsed["error"]
                raise ClientApiError(
                    status,
                    str(err.get("code", "api_error")),
                    str(err.get("message", reason)),
                    blame=str(err.get("blame", "client" if status < 500 else "server")),
                    retryable=bool(err.get("retryable", False)),
                    details=err.get("details") if isinstance(err.get("details"), dict) else None,
                )
            text = raw.decode("utf-8", errors="replace").strip() if raw else reason
            raise ClientApiError(status, "http_error", text or reason, retryable=status in (429, 502, 503, 504))

        if parsed is None:
            raise ClientApiError(status, "invalid_response", "server returned empty or non-JSON response")
        return parsed

    def health(self) -> dict[str, Any]:
        return dict(self._request("GET", "/v1/health"))

    def projects(self) -> list[dict[str, Any]]:
        data = self._request("GET", "/v1/projects")
        return list(data.get("projects") or data.get("layers") or [])

    def check(
        self,
        project: str,
        content: str,
        *,
        file: str = "Scratch.lean",
        timeout_s: float = 120.0,
        include_error_goals: bool = False,
        max_error_goals: int = 3,
    ) -> dict[str, Any]:
        body: dict[str, Any] = {"project": project, "content": content, "file": file, "timeout_s": timeout_s}
        if include_error_goals:
            body["include_error_goals"] = True
            body["max_error_goals"] = int(max_error_goals)
        return dict(self._request("POST", "/v1/check", body, timeout_s=timeout_s))

    def goal(
        self,
        project: str,
        content: str,
        line: int,
        col: int | None = None,
        *,
        file: str = "Scratch.lean",
        timeout_s: float = 30.0,
    ) -> dict[str, Any]:
        body: dict[str, Any] = {"project": project, "content": content, "line": line, "file": file, "timeout_s": timeout_s}
        if col is not None:
            body["col"] = col
        return dict(self._request("POST", "/v1/goal", body, timeout_s=timeout_s))

    def sync(
        self,
        ws_id: str,
        project: str,
        files: Mapping[str, str] | None = None,
        *,
        deleted_files: Sequence[str] = (),
        restore_to_base: Sequence[str] = (),
        full: bool = False,
    ) -> dict[str, Any]:
        body: dict[str, Any] = {"project": project, "full": bool(full)}
        if deleted_files:
            body["deleted_files"] = list(deleted_files)
        if restore_to_base:
            body["restore_to_base"] = list(restore_to_base)
        if files is not None:
            body["files"] = dict(files)
        return dict(self._request("POST", f"/v1/workspaces/{quote(ws_id, safe='')}/sync", body))

    def rebase(self, ws_id: str, project: str) -> dict[str, Any]:
        return dict(self._request("POST", f"/v1/workspaces/{quote(ws_id, safe='')}/rebase", {"layer": project}))

    def ws_check(
        self,
        ws_id: str,
        files: Sequence[str],
        *,
        timeout_s: float = 120.0,
        include_error_goals: bool = False,
        max_error_goals: int = 3,
    ) -> dict[str, Any]:
        body: dict[str, Any] = {"files": list(files), "timeout_s": timeout_s}
        if include_error_goals:
            body["include_error_goals"] = True
            body["max_error_goals"] = int(max_error_goals)
        return dict(self._request("POST", f"/v1/workspaces/{quote(ws_id, safe='')}/check", body, timeout_s=timeout_s))

    def ws_goal(
        self, ws_id: str, file: str, line: int, col: int | None = None, *, timeout_s: float = 30.0
    ) -> dict[str, Any]:
        body: dict[str, Any] = {"file": file, "line": line, "timeout_s": timeout_s}
        if col is not None:
            body["col"] = col
        return dict(self._request("POST", f"/v1/workspaces/{quote(ws_id, safe='')}/goal", body, timeout_s=timeout_s))

    def build(
        self,
        ws_id: str,
        *,
        targets: Sequence[str] = (),
        old: bool = True,
        timeout_s: float | None = None,
        invalidate_dependents_of: Sequence[str] | None = None,
    ) -> dict[str, Any]:
        body: dict[str, Any] = {"targets": list(targets), "old": bool(old)}
        if timeout_s is not None:
            body["timeout_s"] = timeout_s
        if invalidate_dependents_of is not None:
            body["invalidate_dependents_of"] = list(invalidate_dependents_of)
        return dict(self._request("POST", f"/v1/workspaces/{quote(ws_id, safe='')}/build", body, timeout_s=timeout_s))

    def axioms(self, ws_id: str, module: str, declarations: Sequence[str], *, timeout_s: float = 60.0) -> dict[str, Any]:
        body = {"module": module, "declarations": list(declarations), "timeout_s": timeout_s}
        return dict(self._request("POST", f"/v1/workspaces/{quote(ws_id, safe='')}/axioms", body, timeout_s=timeout_s))

    def promote(self, ws_id: str, *, name: str | None = None) -> dict[str, Any]:
        body = {} if name is None else {"name": name}
        return dict(self._request("POST", f"/v1/workspaces/{quote(ws_id, safe='')}/promote", body))

    def delete_workspace(self, ws_id: str) -> dict[str, Any]:
        return dict(self._request("DELETE", f"/v1/workspaces/{quote(ws_id, safe='')}"))

    def delete_layer(self, name: str) -> dict[str, Any]:
        return dict(self._request("DELETE", f"/v1/layers/{quote(name, safe='')}"))
