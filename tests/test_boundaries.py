"""Architecture boundary tests: stdlib-only, acyclic imports, <= 550 LoC/module, no sorry regex."""

from __future__ import annotations

import ast
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_PKG = REPO_ROOT / "src" / "lean_server"
MAX_MODULE_LINES = 550


class ArchitectureBoundaryTests(unittest.TestCase):
    def test_all_imports_are_stdlib_or_internal(self) -> None:
        stdlib = set(sys.stdlib_module_names)
        for py_file in sorted(SRC_PKG.rglob("*.py")):
            tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".", 1)[0]
                        self.assertIn(top, stdlib | {"lean_server"}, f"non-stdlib import {top!r} in {py_file}")
                elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
                    top = node.module.split(".", 1)[0]
                    self.assertIn(top, stdlib | {"lean_server"}, f"non-stdlib import {top!r} in {py_file}")

    def test_module_line_count_budget(self) -> None:
        offenders: list[str] = []
        for py_file in sorted(SRC_PKG.rglob("*.py")):
            lines = len(py_file.read_text(encoding="utf-8").splitlines())
            if lines > MAX_MODULE_LINES:
                offenders.append(f"{py_file.name}: {lines} lines (limit {MAX_MODULE_LINES})")
        self.assertEqual(offenders, [], "Modules exceeded line budget:\n" + "\n".join(offenders))

    def test_internal_import_graph_is_acyclic(self) -> None:
        graph: dict[str, set[str]] = {}
        for py_file in sorted(SRC_PKG.glob("*.py")):
            mod = py_file.stem
            deps: set[str] = set()
            tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
            for node in ast.walk(tree):
                if isinstance(node, ast.ImportFrom) and node.level == 1 and node.module:
                    deps.add(node.module.split(".", 1)[0])
            graph[mod] = deps

        visiting: set[str] = set()
        visited: set[str] = set()

        def dfs(m: str, stack: list[str]) -> None:
            if m in visited:
                return
            if m in visiting:
                self.fail(f"Cyclic internal import detected: {' -> '.join(stack + [m])}")
            visiting.add(m)
            for dep in sorted(graph.get(m, ())):
                if dep in graph:
                    dfs(dep, stack + [m])
            visiting.remove(m)
            visited.add(m)

        for mod in sorted(graph):
            dfs(mod, [])

    def test_sorry_diagnostics_are_not_classified_in_python(self) -> None:
        from lean_server.models import LspCheckResult, LspDiagnostic, summarize_check_results

        res = LspCheckResult(
            file="Demo.lean",
            ok=True,
            diagnostics=(
                LspDiagnostic(
                    file="Demo.lean",
                    line=1,
                    col=1,
                    end_line=1,
                    end_col=6,
                    severity="warning",
                    message="declaration uses 'sorry'",
                ),
            ),
            elapsed_s=0.01,
        )
        summary = summarize_check_results([res], elapsed_s=0.01)
        self.assertNotIn("has_sorry", summary)
        self.assertTrue(summary["ok"])
        self.assertEqual(summary["warning_count"], 1)


if __name__ == "__main__":
    unittest.main()
