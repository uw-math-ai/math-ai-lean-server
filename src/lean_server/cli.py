"""Command-line interface for `lean-server`."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys
from typing import Any, Sequence

from .bench import format_benchmark_markdown, run_benchmark
from .client import ClientApiError, LeanServerClient
from .engine import LeanServerEngine
from .http_api import LeanHttpServer
from .models import ProjectSpec, ServerConfig, ValidationError, read_toolchain_tag, validate_identifier
from .projects import init_project_dir


def _parse_kv(spec: str, flag: str) -> tuple[str, str]:
    if "=" not in spec:
        raise ValidationError(f"{flag} expects NAME=PATH, got {spec!r}")
    key, val = (part.strip() for part in spec.split("=", 1))
    if not key or not val:
        raise ValidationError(f"{flag} expects non-empty NAME=PATH, got {spec!r}")
    return key, val


def _read_token_file(path: Path) -> str:
    token = path.expanduser().read_text(encoding="utf-8").strip()
    if not token:
        raise ValidationError(f"token file is empty: {path}")
    return token


def _resolve_toolchain_dir(project_dir: Path, overrides: dict[str, Path]) -> tuple[str, Path]:
    tc_file = project_dir / "lean-toolchain"
    raw_tc = tc_file.read_text(encoding="utf-8").strip() if tc_file.is_file() else ""
    tag = read_toolchain_tag(project_dir)
    for key in (tag, raw_tc):
        if key in overrides:
            return tag, overrides[key]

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
    raise ValidationError(
        f"cannot locate Lean toolchain {tag!r} for {project_dir}; "
        f"install via elan or pass --toolchain {tag}=/path/to/toolchain"
    )


def _resolve_projects(raw_projects: Sequence[str], raw_toolchains: Sequence[str]) -> tuple[ProjectSpec, ...]:
    tc_map: dict[str, Path] = {}
    for item in raw_toolchains:
        tag, path_str = _parse_kv(item, "--toolchain")
        tc_path = Path(path_str).expanduser().resolve()
        if not tc_path.is_dir():
            raise ValidationError(f"toolchain directory does not exist: {tc_path}")
        tc_map[tag] = tc_path
        if ":" in tag:
            tc_map[tag.split(":", 1)[1].strip()] = tc_path

    specs: list[ProjectSpec] = []
    for item in raw_projects:
        name, path_str = _parse_kv(item, "--project")
        validate_identifier(name, "project name")
        proj_path = Path(path_str).expanduser().resolve()
        if not proj_path.is_dir():
            raise ValidationError(f"project directory does not exist: {proj_path}")
        tag, tc_dir = _resolve_toolchain_dir(proj_path, tc_map)
        specs.append(ProjectSpec(name=name, path=proj_path, toolchain=tag, toolchain_dir=tc_dir))
    return tuple(specs)


def _make_client(args: argparse.Namespace) -> LeanServerClient:
    token = getattr(args, "token", None)
    token_file = getattr(args, "token_file", None)
    if token is None and token_file is not None:
        token = _read_token_file(Path(token_file))
    return LeanServerClient(url=getattr(args, "url", None), socket_path=getattr(args, "socket", None), token=token)


def _parse_line_col(spec: str) -> tuple[int, int | None]:
    if ":" in spec:
        line_s, col_s = spec.split(":", 1)
        return int(line_s), int(col_s)
    return int(spec), None


def _print_json(obj: Any) -> None:
    print(json.dumps(obj, indent=2, ensure_ascii=False))


def _print_diagnostics(resp: dict[str, Any]) -> None:
    status = "OK" if resp.get("ok") else "FAILED"
    cached = " (cached)" if resp.get("cached") else ""
    ms = resp.get("elapsed_ms", resp.get("lsp_elapsed_ms", 0))
    print(f"{status}{cached} in {ms} ms (errors={resp.get('error_count', 0)}, warnings={resp.get('warning_count', 0)})")
    for d in resp.get("diagnostics", []):
        print(f"  {d.get('file')}:{d.get('line')}:{d.get('col')}: {d.get('severity')}: {d.get('message')}")


def _cmd_serve(args: argparse.Namespace) -> int:
    projects = _resolve_projects(args.project, args.toolchain)
    bearer = _read_token_file(Path(args.token_file)) if args.token_file else args.token
    config = ServerConfig(
        work_root=Path(args.work_root).expanduser().resolve(),
        projects=projects,
        host=args.host,
        port=args.port,
        socket_path=Path(args.socket).expanduser().resolve() if args.socket else None,
        bearer_token=bearer,
        sandbox_mode=args.sandbox,
        max_lsp_sessions=args.max_lsp_sessions,
        max_concurrent_checks=args.max_concurrent_checks,
        lsp_threads_per_session=args.lsp_threads,
        lsp_max_memory_mb=args.lsp_max_memory_mb,
        lsp_max_heartbeats=args.lsp_max_heartbeats,
        max_session_mem_mb=args.max_session_mem_mb,
        lsp_idle_ttl_s=args.lsp_idle_ttl,
        file_idle_ttl_s=args.file_idle_ttl,
        ephemeral_cache_size=args.ephemeral_cache_size,
    )
    server = LeanHttpServer(LeanServerEngine(config), config)
    server.install_signal_handlers()
    endpoints = [ep for ep in (server.url, str(server.socket_path) if server.socket_path else None) if ep]
    proj_names = ", ".join(p.name for p in projects) or "(none)"
    print(f"lean-server listening on {' and '.join(endpoints)} | projects: {proj_names}", flush=True)
    try:
        server.serve_forever()
    finally:
        server.close()
    return 0


def _cmd_health(args: argparse.Namespace) -> int:
    _print_json(_make_client(args).health())
    return 0


def _cmd_projects(args: argparse.Namespace) -> int:
    items = _make_client(args).projects()
    if args.json:
        _print_json(items)
        return 0
    if not items:
        print("No projects registered.")
        return 0
    for item in items:
        kind = "layer" if item.get("promoted") else "project"
        print(f"{item.get('name')} ({kind})  toolchain={item.get('toolchain')}  path={item.get('path')}")
    return 0


def _cmd_check(args: argparse.Namespace) -> int:
    if args.stdin or args.file == "-":
        content, file_name = sys.stdin.read(), args.file_name or "Scratch.lean"
    elif args.file:
        p = Path(args.file)
        content, file_name = p.read_text(encoding="utf-8"), args.file_name or p.name
    else:
        raise ValidationError("provide a Lean file path or --stdin")

    resp = _make_client(args).check(args.project, content, file=file_name, timeout_s=args.timeout)
    _print_json(resp) if args.json else _print_diagnostics(resp)
    return 0 if resp.get("ok") else 1


def _cmd_goal(args: argparse.Namespace) -> int:
    if args.stdin:
        if len(args.position) != 1:
            raise ValidationError("with --stdin, provide LINE or LINE:COL")
        content, file_name = sys.stdin.read(), args.file_name or "Scratch.lean"
        line, col = _parse_line_col(args.position[0])
    else:
        if len(args.position) != 2:
            raise ValidationError("provide FILE and LINE[:COL] (or use --stdin LINE[:COL])")
        src_path, pos_spec = args.position
        if src_path == "-":
            content, file_name = sys.stdin.read(), args.file_name or "Scratch.lean"
        else:
            p = Path(src_path)
            content, file_name = p.read_text(encoding="utf-8"), args.file_name or p.name
        line, col = _parse_line_col(pos_spec)

    resp = _make_client(args).goal(args.project, content, line, col, file=file_name, timeout_s=args.timeout)
    if args.json:
        _print_json(resp)
    elif isinstance(resp.get("goals"), list) and resp["goals"]:
        for idx, g in enumerate(resp["goals"], 1):
            print(f"--- Goal {idx} ---\n{g}")
    elif isinstance(resp.get("rendered"), str):
        print(resp["rendered"])
    else:
        _print_json(resp)
    return 0 if resp.get("ok", True) else 1


def _cmd_batch_check(args: argparse.Namespace) -> int:
    items: list[dict[str, Any]] = []
    if args.files:
        items = [{"file": Path(fp).name, "content": Path(fp).read_text(encoding="utf-8")} for fp in args.files]
    else:
        for idx, line in enumerate(sys.stdin, 1):
            if not line.strip():
                continue
            obj = json.loads(line)
            if not isinstance(obj, dict) or not isinstance(obj.get("content"), str):
                raise ValidationError(f"JSONL line {idx} must be an object with string 'content'")
            items.append(obj)
    if not items:
        raise ValidationError("no items provided (pass file paths or JSONL on stdin)")

    resp = _make_client(args).batch_check(args.project, items, timeout_s=args.timeout, max_workers=args.max_workers)
    if args.json:
        _print_json(resp)
    else:
        results = resp.get("results", [])
        ok_n = sum(1 for r in results if isinstance(r, dict) and r.get("ok"))
        print(f"Batch: {ok_n}/{len(results)} passed (elapsed_ms={resp.get('elapsed_ms', '-')})")
    return 0 if resp.get("ok") else 1


def _cmd_project_init(args: argparse.Namespace) -> int:
    res = init_project_dir(
        Path(args.dest).expanduser().resolve(),
        repo_url=args.repo,
        toolchain=args.toolchain,
        fetch_cache=not args.no_cache,
    )
    _print_json(res)
    return 0


def _cmd_bench(args: argparse.Namespace) -> int:
    levels = [int(x.strip()) for x in args.concurrency.split(",") if x.strip()]
    report = run_benchmark(
        _make_client(args),
        project=args.project,
        import_header=args.import_header,
        concurrency_levels=levels,
        checks_per_level=args.checks_per_level,
        timeout_s=args.timeout,
    )
    _print_json(report) if args.json else print(format_benchmark_markdown(report), end="")
    return 0


def _add_conn_flags(parser: argparse.ArgumentParser, *, suppress: bool) -> None:
    d = argparse.SUPPRESS if suppress else None
    parser.add_argument("--url", default=d, help="Server URL (default: $LEAN_SERVER_URL or http://127.0.0.1:8765)")
    parser.add_argument("--socket", default=d, help="Unix domain socket path")
    parser.add_argument("--token", default=d, help="Bearer token (default: $LEAN_SERVER_TOKEN)")
    parser.add_argument("--token-file", default=d, help="Path to file containing bearer token")


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="lean-server", description="Sandboxed Lean 4 compile & incremental LSP server")
    _add_conn_flags(parser, suppress=False)
    sub = parser.add_subparsers(dest="command", required=True)

    p_serve = sub.add_parser("serve", help="Start the Lean HTTP/Unix server")
    p_serve.add_argument("--work-root", default=".lean-server-work", help="Runtime scratch/workspace directory")
    p_serve.add_argument("--host", default="127.0.0.1", help="TCP bind host (default: 127.0.0.1)")
    p_serve.add_argument("--port", type=int, default=8765, help="TCP bind port (default: 8765)")
    p_serve.add_argument("--socket", default=argparse.SUPPRESS, help="Optional Unix domain socket path")
    p_serve.add_argument("--token", default=argparse.SUPPRESS, help="Optional bearer token")
    p_serve.add_argument("--token-file", default=argparse.SUPPRESS, help="Path to file containing bearer token")
    p_serve.add_argument("--sandbox", choices=("auto", "bwrap", "direct"), default="auto", help="Sandbox backend")
    p_serve.add_argument("--project", action="append", default=[], metavar="NAME=PATH", help="Register Lean project (repeatable)")
    p_serve.add_argument("--toolchain", action="append", default=[], metavar="TAG=PATH", help="Toolchain override (repeatable)")
    p_serve.add_argument("--max-lsp-sessions", type=int, default=None, help="Max concurrent LSP sessions")
    p_serve.add_argument("--max-concurrent-checks", type=int, default=None, help="Max concurrent check requests")
    p_serve.add_argument("--lsp-threads", type=int, default=None, help="Threads per Lean LSP session")
    p_serve.add_argument("--lsp-max-memory-mb", type=int, default=None, help="Optional Lean -M memory limit per session (MB; omit for PSS watchdog only)")
    p_serve.add_argument("--lsp-max-heartbeats", type=int, default=400_000, help="Lean maxHeartbeats per session")
    p_serve.add_argument("--max-session-mem-mb", type=int, default=None, help="PSS recycle threshold per session (MB)")
    p_serve.add_argument("--lsp-idle-ttl", type=float, default=300.0, help="Idle LSP session TTL (seconds)")
    p_serve.add_argument("--file-idle-ttl", type=float, default=120.0, help="Idle open file TTL (seconds)")
    p_serve.add_argument("--ephemeral-cache-size", type=int, default=256, help="Ephemeral content-hash LRU size")
    p_serve.set_defaults(func=_cmd_serve)

    p_health = sub.add_parser("health", help="Query server health and host metrics")
    _add_conn_flags(p_health, suppress=True)
    p_health.set_defaults(func=_cmd_health)

    p_proj = sub.add_parser("projects", help="List registered projects and promoted layers")
    _add_conn_flags(p_proj, suppress=True)
    p_proj.add_argument("--json", action="store_true", help="Output raw JSON")
    p_proj.set_defaults(func=_cmd_projects)

    p_chk = sub.add_parser("check", help="Type-check a single Lean file or stdin snippet")
    _add_conn_flags(p_chk, suppress=True)
    p_chk.add_argument("--project", required=True, help="Registered project name")
    p_chk.add_argument("--stdin", action="store_true", help="Read Lean source from stdin")
    p_chk.add_argument("--file-name", default=None, help="Virtual file name (default: Scratch.lean)")
    p_chk.add_argument("--timeout", type=float, default=120.0, help="Timeout in seconds")
    p_chk.add_argument("--json", action="store_true", help="Output raw JSON")
    p_chk.add_argument("file", nargs="?", help="Path to Lean file (or '-')")
    p_chk.set_defaults(func=_cmd_check)

    p_goal = sub.add_parser("goal", help="Inspect tactic goal state at LINE or LINE:COL")
    _add_conn_flags(p_goal, suppress=True)
    p_goal.add_argument("--project", required=True, help="Registered project name")
    p_goal.add_argument("--stdin", action="store_true", help="Read Lean source from stdin")
    p_goal.add_argument("--file-name", default=None, help="Virtual file name")
    p_goal.add_argument("--timeout", type=float, default=30.0, help="Timeout in seconds")
    p_goal.add_argument("--json", action="store_true", help="Output raw JSON")
    p_goal.add_argument("position", nargs="+", metavar="FILE LINE[:COL]", help="File path and LINE[:COL]")
    p_goal.set_defaults(func=_cmd_goal)

    p_batch = sub.add_parser("batch-check", help="Check multiple Lean files or JSONL stdin items")
    _add_conn_flags(p_batch, suppress=True)
    p_batch.add_argument("--project", required=True, help="Registered project name")
    p_batch.add_argument("--max-workers", type=int, default=None, help="Server-side batch worker cap")
    p_batch.add_argument("--timeout", type=float, default=120.0, help="Timeout in seconds")
    p_batch.add_argument("--json", action="store_true", help="Output raw JSON")
    p_batch.add_argument("files", nargs="*", help="Lean file paths (omit to read JSONL from stdin)")
    p_batch.set_defaults(func=_cmd_batch_check)

    p_project = sub.add_parser("project", help="Manage local Lean project directories")
    proj_sub = p_project.add_subparsers(dest="project_command", required=True)
    p_init = proj_sub.add_parser("init", help="Bootstrap a Lean project directory")
    p_init.add_argument("dest", help="Destination directory path")
    p_init.add_argument("--repo", default=None, help="Optional git repository URL to clone")
    p_init.add_argument("--toolchain", default=None, help="Optional Lean toolchain tag (e.g. v4.14.0)")
    p_init.add_argument("--no-cache", action="store_true", help="Skip fetching prebuilt Mathlib olean cache")
    p_init.set_defaults(func=_cmd_project_init)

    p_bench = sub.add_parser("bench", help="Run latency and concurrency benchmark against a server")
    _add_conn_flags(p_bench, suppress=True)
    p_bench.add_argument("--project", required=True, help="Registered project name")
    p_bench.add_argument("--import", dest="import_header", default="", help="Optional import header (e.g. Mathlib.Tactic.Ring)")
    p_bench.add_argument("--concurrency", default="1,2,4,8", help="Comma-separated concurrency levels")
    p_bench.add_argument("--checks-per-level", type=int, default=8, help="Checks submitted per concurrency level")
    p_bench.add_argument("--timeout", type=float, default=120.0, help="Per-check timeout in seconds")
    p_bench.add_argument("--json", action="store_true", help="Output raw JSON report")
    p_bench.set_defaults(func=_cmd_bench)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        return int(args.func(args))
    except (ValidationError, ValueError, ClientApiError, OSError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
