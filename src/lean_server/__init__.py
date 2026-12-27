"""Public package exports for `lean-server`."""

from __future__ import annotations

from .bench import format_benchmark_markdown, run_benchmark
from .client import ClientApiError, LeanServerClient
from .engine import LeanServerEngine
from .http_api import LeanHttpServer
from .lsp import LspCancelledError
from .models import (
    ApiError,
    LspCheckResult,
    LspDiagnostic,
    ProjectSpec,
    ServerConfig,
    ValidationError,
)
from .projects import init_project_dir

__version__ = "0.1.0"

__all__ = [
    "ApiError",
    "ClientApiError",
    "LeanHttpServer",
    "LeanServerClient",
    "LeanServerEngine",
    "LspCancelledError",
    "LspCheckResult",
    "LspDiagnostic",
    "ProjectSpec",
    "ServerConfig",
    "ValidationError",
    "__version__",
    "format_benchmark_markdown",
    "init_project_dir",
    "run_benchmark",
]
