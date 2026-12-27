"""Project registry, workspace materialization, and promoted immutable layers."""

from __future__ import annotations

from collections import OrderedDict
import os
from pathlib import Path
import re
import shutil
import subprocess
import threading
from typing import Any, Callable, Iterable, Sequence
import uuid

from .models import (
    ApiError,
    ProjectSpec,
    ValidationError,
    read_toolchain_tag,
    validate_identifier,
    validate_relpath,
)

_LAKE_CONFIG_FILES = (
    "lean-toolchain",
    "lakefile.toml",
    "lakefile.lean",
    "lake-manifest.json",
)
_SEED_SKIP_ROOT = frozenset({".lake", ".git", "Scratch.lean", *_LAKE_CONFIG_FILES})
_DEFAULT_TOOLCHAIN = "leanprover/lean4:v4.16.0"


def copy_tree_skipping_symlinks(src: Path, dst: Path) -> list[str]:
    """Recursively copy regular files/dirs from `src` to `dst`, skipping all symlinks.

    Returns the sorted list of relative POSIX paths of skipped symlinks.
    """
    src = Path(src)
    dst = Path(dst)
    dst.mkdir(parents=True, exist_ok=True)
    skipped: list[str] = []

    def _walk(cur_src: Path, cur_dst: Path, rel_prefix: str) -> None:
        with os.scandir(cur_src) as it:
            entries = sorted(it, key=lambda e: e.name)
        for entry in entries:
            rel = f"{rel_prefix}/{entry.name}" if rel_prefix else entry.name
            if entry.is_symlink():
                skipped.append(rel)
                continue
            target = cur_dst / entry.name
            if entry.is_dir(follow_symlinks=False):
                target.mkdir(parents=True, exist_ok=True)
                _walk(Path(entry.path), target, rel)
            elif entry.is_file(follow_symlinks=False):
                shutil.copy2(entry.path, target, follow_symlinks=False)

    _walk(src, dst, "")
    return skipped


def _copy_dir_cow(src: Path, dst: Path) -> None:
    """Copy a directory using CoW reflinks when supported, falling back to shutil."""
    dst.parent.mkdir(parents=True, exist_ok=True)
    if dst.exists() or dst.is_symlink():
        if dst.is_dir() and not dst.is_symlink():
            shutil.rmtree(dst)
        else:
            dst.unlink()
    cp_bin = shutil.which("cp")
    if cp_bin:
        proc = subprocess.run(
            [cp_bin, "-a", "--reflink=auto", str(src), str(dst)],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )
        if proc.returncode == 0 and dst.is_dir():
            return
        if dst.exists() or dst.is_symlink():
            if dst.is_dir() and not dst.is_symlink():
                shutil.rmtree(dst, ignore_errors=True)
            else:
                dst.unlink(missing_ok=True)
    shutil.copytree(src, dst, symlinks=True)


def _hardlink_or_copy_tree(src: Path, dst: Path, *, skip_root_names: frozenset[str]) -> None:
    """Seed source files into `dst` via fast hardlinks (copy fallback), skipping symlinks."""

    def _walk(cur_src: Path, cur_dst: Path, *, is_root: bool) -> None:
        with os.scandir(cur_src) as it:
            entries = sorted(it, key=lambda e: e.name)
        for entry in entries:
            if is_root and entry.name in skip_root_names:
                continue
            if not is_root and entry.name == ".git":
                continue
            if entry.is_symlink():
                continue
            target = cur_dst / entry.name
            if entry.is_dir(follow_symlinks=False):
                target.mkdir(parents=True, exist_ok=True)
                _walk(Path(entry.path), target, is_root=False)
            elif entry.is_file(follow_symlinks=False):
                if target.exists() or target.is_symlink():
                    target.unlink()
                try:
                    os.link(entry.path, target)
                except OSError:
                    shutil.copy2(entry.path, target, follow_symlinks=False)

    _walk(src, dst, is_root=True)


def materialize_workspace_from_project(
    project: ProjectSpec,
    dst: Path,
    *,
    seed_sources: bool = False,
) -> None:
    """Materialize a workspace directory from an immutable base or promoted project."""
    dst = Path(dst)
    dst.mkdir(parents=True, exist_ok=True)

    for cfg_name in _LAKE_CONFIG_FILES:
        src_cfg = project.path / cfg_name
        if src_cfg.is_file():
            shutil.copy2(src_cfg, dst / cfg_name)

    src_lake = project.path / ".lake"
    if src_lake.exists():
        dst_lake = dst / ".lake"
        dst_lake.mkdir(parents=True, exist_ok=True)

        src_pkgs = src_lake / "packages"
        if src_pkgs.exists():
            pkg_target = src_pkgs.resolve()
            dst_pkgs = dst_lake / "packages"
            if dst_pkgs.is_symlink() or dst_pkgs.exists():
                if dst_pkgs.is_dir() and not dst_pkgs.is_symlink():
                    shutil.rmtree(dst_pkgs)
                else:
                    dst_pkgs.unlink()
            os.symlink(pkg_target, dst_pkgs)

        src_build = src_lake / "build"
        if src_build.is_dir():
            _copy_dir_cow(src_build, dst_lake / "build")

        src_cfg_dir = src_lake / "config"
        if src_cfg_dir.is_dir():
            _copy_dir_cow(src_cfg_dir, dst_lake / "config")

    if seed_sources:
        _hardlink_or_copy_tree(project.path, dst, skip_root_names=_SEED_SKIP_ROOT)


def has_base_module_olean(project: ProjectSpec, rel_path: str) -> bool:
    """Return True if `project` already ships a compiled `.olean` for `rel_path`."""
    norm = validate_relpath(rel_path)
    olean = project.path / ".lake" / "build" / "lib" / "lean" / Path(norm).with_suffix(".olean")
    return olean.is_file()


class ProjectManager:
    """Registry of immutable base projects and promoted workspace snapshot layers."""

    def __init__(
        self,
        base_projects: Sequence[ProjectSpec],
        work_root: Path,
        *,
        max_promoted_layers: int = 8,
    ) -> None:
        self._lock = threading.RLock()
        self._base: dict[str, ProjectSpec] = {p.name: p for p in base_projects}
        self._promoted: OrderedDict[str, ProjectSpec] = OrderedDict()
        self._promoted_root = Path(work_root) / "promoted-layers"
        self._max_promoted_layers = max(0, int(max_promoted_layers))
        self._promoted_root.mkdir(parents=True, exist_ok=True)

    def _available_names_locked(self) -> list[str]:
        return sorted([*self._base.keys(), *self._promoted.keys()])

    def list_projects(self) -> list[dict[str, Any]]:
        with self._lock:
            return [
                *(p.to_dict() for p in self._base.values()),
                *(p.to_dict() for p in self._promoted.values()),
            ]

    def get_project(self, name: str) -> ProjectSpec:
        with self._lock:
            if name in self._base:
                return self._base[name]
            if name in self._promoted:
                self._promoted.move_to_end(name)
                return self._promoted[name]
            raise ApiError(
                404,
                "unknown_project",
                f"unknown project: {name}",
                details={"available_projects": self._available_names_locked()},
            )

    def promote_workspace(
        self,
        ws_rec: Any,
        name: str,
        *,
        active_workspaces_fn: Callable[[], Iterable[Any]] | None = None,
        on_evict_fn: Callable[[str], None] | None = None,
    ) -> ProjectSpec:
        """Promote a workspace into a strictly immutable, reusable project layer."""
        validate_identifier(name, "layer name")
        with self._lock:
            if name in self._base or name in self._promoted:
                raise ApiError(409, "layer_already_exists", f"layer already exists: {name}")

        self._promoted_root.mkdir(parents=True, exist_ok=True)
        staging_dir = self._promoted_root / f".staging-{name}-{uuid.uuid4().hex[:10]}"
        evicted: list[ProjectSpec] = []
        try:
            with ws_rec.fs_lock:
                if getattr(ws_rec, "reclaimed", False):
                    raise ApiError(409, "workspace_reclaimed", f"workspace was reclaimed: {ws_rec.workspace_id}")
                copy_tree_skipping_symlinks(ws_rec.path, staging_dir)
                parent_pkgs = ws_rec.project.path / ".lake" / "packages"
                if parent_pkgs.exists():
                    dst_lake = staging_dir / ".lake"
                    dst_lake.mkdir(parents=True, exist_ok=True)
                    dst_pkgs = dst_lake / "packages"
                    if not dst_pkgs.exists() and not dst_pkgs.is_symlink():
                        os.symlink(parent_pkgs.resolve(), dst_pkgs)

            dst_dir = self._promoted_root / name
            with self._lock:
                if name in self._base or name in self._promoted or dst_dir.exists():
                    raise ApiError(409, "layer_already_exists", f"layer already exists: {name}")
                os.rename(staging_dir, dst_dir)
                spec = ProjectSpec(
                    name=name,
                    path=dst_dir,
                    toolchain=ws_rec.project.toolchain,
                    toolchain_dir=ws_rec.project.toolchain_dir,
                    promoted=True,
                    parent_project=ws_rec.project.name,
                )
                self._promoted[name] = spec

                if self._max_promoted_layers > 0 and len(self._promoted) > self._max_promoted_layers:
                    in_use: set[str] = set()
                    if active_workspaces_fn is not None:
                        for active_ws in active_workspaces_fn():
                            if not getattr(active_ws, "reclaimed", False):
                                in_use.add(active_ws.project.name)
                    for cand_name in list(self._promoted.keys()):
                        if len(self._promoted) <= self._max_promoted_layers:
                            break
                        if cand_name == name or cand_name in in_use:
                            continue
                        evicted.append(self._promoted.pop(cand_name))
        except Exception:
            if staging_dir.exists():
                shutil.rmtree(staging_dir, ignore_errors=True)
            raise

        for old_spec in evicted:
            if on_evict_fn is not None:
                on_evict_fn(old_spec.name)
            shutil.rmtree(old_spec.path, ignore_errors=True)

        return spec

    def delete_layer(
        self,
        name: str,
        *,
        active_workspaces_fn: Callable[[], Iterable[Any]] | None = None,
        reap_ephemeral_fn: Callable[[str], None] | None = None,
    ) -> dict[str, Any]:
        """Delete a promoted layer if no non-ephemeral workspace references it."""
        with self._lock:
            if name in self._base:
                raise ApiError(403, "cannot_delete_base_project", f"cannot delete base project: {name}")
            if name not in self._promoted:
                raise ApiError(
                    404,
                    "unknown_project",
                    f"unknown project: {name}",
                    details={"available_projects": self._available_names_locked()},
                )
            if active_workspaces_fn is not None:
                in_use = sorted(
                    ws.workspace_id
                    for ws in active_workspaces_fn()
                    if not getattr(ws, "reclaimed", False) and ws.project.name == name
                )
                if in_use:
                    raise ApiError(
                        409,
                        "layer_in_use",
                        f"layer {name!r} is referenced by active workspaces",
                        details={"workspaces": in_use},
                    )
            spec = self._promoted.pop(name)

        if reap_ephemeral_fn is not None:
            reap_ephemeral_fn(name)
        shutil.rmtree(spec.path, ignore_errors=True)
        return {"ok": True, "deleted": name}


def _find_tool_env() -> tuple[str, dict[str, str]]:
    env = dict(os.environ)
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        cur_path = env.get("PATH", "")
        parts = cur_path.split(os.pathsep) if cur_path else []
        if str(elan_bin) not in parts:
            env["PATH"] = f"{elan_bin}{os.pathsep}{cur_path}" if cur_path else str(elan_bin)
    lake_bin = shutil.which("lake", path=env.get("PATH"))
    if not lake_bin:
        raise RuntimeError("lake binary not found on PATH or in ~/.elan/bin")
    return lake_bin, env


def _detect_default_toolchain(env: dict[str, str]) -> str:
    elan_bin = shutil.which("elan", path=env.get("PATH"))
    if elan_bin:
        proc = subprocess.run(
            [elan_bin, "show"],
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
            env=env,
            check=False,
        )
        if proc.returncode == 0:
            for line in proc.stdout.splitlines():
                m = re.search(r"([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+:[^\s(]+)", line)
                if m:
                    return m.group(1)
    return _DEFAULT_TOOLCHAIN


def _has_mathlib_manifest(project_dir: Path) -> bool:
    manifest = project_dir / "lake-manifest.json"
    if not manifest.is_file():
        return False
    try:
        return '"mathlib"' in manifest.read_text(encoding="utf-8").lower()
    except OSError:
        return False


def _sanitize_lean_lib_name(raw_name: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", raw_name).strip("_") or "MainLib"
    if cleaned[0].isdigit():
        cleaned = f"Lib_{cleaned}"
    return cleaned[0].upper() + cleaned[1:]


def init_project_dir(
    dest: Path,
    *,
    repo_url: str | None = None,
    toolchain: str | None = None,
    fetch_cache: bool = True,
) -> dict[str, Any]:
    """Initialize a Lake project (cloned from `repo_url` or minimal scaffold) and build it."""
    dest = Path(dest).expanduser().resolve()
    lake_bin, env = _find_tool_env()

    if repo_url:
        git_bin = shutil.which("git", path=env.get("PATH"))
        if not git_bin:
            raise RuntimeError("git binary not found on PATH")
        if dest.exists() and any(dest.iterdir()):
            raise ValidationError(f"destination directory is not empty: {dest}")
        dest.parent.mkdir(parents=True, exist_ok=True)
        clone = subprocess.run(
            [git_bin, "clone", repo_url, str(dest)],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            env=env,
            check=False,
        )
        if clone.returncode != 0:
            raise RuntimeError(f"git clone failed ({clone.returncode}): {clone.stdout.strip()}")
        if toolchain:
            (dest / "lean-toolchain").write_text(toolchain.strip() + "\n", encoding="utf-8")
    else:
        dest.mkdir(parents=True, exist_ok=True)
        tc_file = dest / "lean-toolchain"
        if toolchain or not tc_file.is_file():
            tc_val = (toolchain or _detect_default_toolchain(env)).strip()
            tc_file.write_text(tc_val + "\n", encoding="utf-8")
        if not (dest / "lakefile.toml").is_file() and not (dest / "lakefile.lean").is_file():
            pkg_name = re.sub(r"[^A-Za-z0-9_-]", "-", dest.name).strip("-") or "lean-project"
            lib_name = _sanitize_lean_lib_name(dest.name)
            (dest / "lakefile.toml").write_text(
                f'name = "{pkg_name}"\ndefaultTargets = ["{lib_name}"]\n\n[[lean_lib]]\nname = "{lib_name}"\n',
                encoding="utf-8",
            )
            lib_file = dest / f"{lib_name}.lean"
            if not lib_file.exists():
                lib_file.write_text("theorem init_ok : True := trivial\n", encoding="utf-8")

    cache_fetched = False
    cache_log = ""
    if fetch_cache and _has_mathlib_manifest(dest):
        cache_proc = subprocess.run(
            [lake_bin, "exe", "cache", "get"],
            cwd=str(dest),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            env=env,
            check=False,
        )
        cache_log = cache_proc.stdout
        cache_fetched = cache_proc.returncode == 0

    build_proc = subprocess.run(
        [lake_bin, "build"],
        cwd=str(dest),
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        env=env,
        check=False,
    )
    if build_proc.returncode != 0:
        raise RuntimeError(f"lake build failed ({build_proc.returncode}): {build_proc.stdout.strip()}")

    return {
        "ok": True,
        "path": str(dest),
        "toolchain": read_toolchain_tag(dest),
        "cache_fetched": cache_fetched,
        "cache_log": cache_log,
        "build_log": build_proc.stdout,
    }
