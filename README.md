# lean-server

A server for running coding and theorem-proving agents (Claude Code, Codex, or custom harnesses) against Lean 4 projects on a Linux machine, whether agents are working on individual proofs, files, modules, or entirely different libraries on the same server.

Running `lake build` from bash on every edit reloads `Mathlib` imports each time, while giving every agent in a multi-agent system its own `lake serve` process quickly runs out of memory. `lean-server` keeps a pool of warm `lake serve` processes and exposes a CLI, Python client, and API for: 

- **Fast incremental checking and goal states:** Reuses warm Lean servers across edits so unchanged imports and earlier proofs in a file aren't re-elaborated, and waits for diagnostics to finish before returning.
- **Multi-file and multi-library workspaces:** Register multiple Lean/Mathlib projects on one server (`--project name=path`). Each agent gets an isolated workspace backed by a shared "layer", allowing efficient sharing of memory and other system resources. 
- **Saving built library snapshots:** Lets you snapshot a built workspace so other agents can immediately check and build new files on top of the newly proved lemmas.

## Requirements

- Linux with Python 3.11+ and `elan`
- Optional: `bubblewrap` (`sudo apt-get install -y bubblewrap`) for process sandboxing
- Optional: Nix (`nix develop` via [`flake.nix`](flake.nix))

## Quickstart

### 1. Install and start the server

```bash
pip install --no-build-isolation -e .

# Create a project (or point --project at an existing built Lake project)
lean-server project init ~/lean-projects/demo --toolchain v4.35.0

openssl rand -hex 32 > ~/.lean-server.token && chmod 600 ~/.lean-server.token
lean-server serve \
  --work-root /tmp/lean-server-work \
  --host 127.0.0.1 --port 8765 \
  --token-file ~/.lean-server.token \
  --project demo=~/lean-projects/demo
```

### 2. CLI usage

```bash
export LEAN_SERVER_URL=http://127.0.0.1:8765
export LEAN_SERVER_TOKEN="$(cat ~/.lean-server.token)"

printf 'theorem add_z (n : Nat) : n + 0 = n := by\n  omega\n' \
  | lean-server check --project demo --stdin --json

printf 'theorem add_z (n : Nat) : n + 0 = n := by\n  omega\n' \
  | lean-server goal --project demo --stdin 2 --json
```

### 3. Python client

```python
from lean_server import LeanServerClient

client = LeanServerClient(url="http://127.0.0.1:8765", token="...")
res = client.check("demo", "theorem t (n : Nat) : n + 0 = n := Nat.add_zero n\n")
assert res["ok"]
```

### 4. Local load check

```bash
lean-server bench --project demo --concurrency 1,2,4,8 --checks-per-level 12
```

## Configuration

| Flag / Env Var | Default | Description |
| :--- | :--- | :--- |
| `--max-lsp-sessions` | auto | Max concurrent `lake serve` processes in the pool |
| `--lsp-threads` | auto | Threads (`-j`) per `lake serve` process |
| `--max-session-mem-mb` | auto | Recycle a Lean server session if its memory (PSS) exceeds this limit |
| `--sandbox` | `auto` | `auto` (use `bwrap` if available), `bwrap`, or `direct` |
| `LEAN_SERVER_URL` | — | HTTP base URL for CLI/client |
| `LEAN_SERVER_SOCKET` | — | Unix domain socket path for CLI/client |
| `LEAN_SERVER_TOKEN` | — | Bearer token matching `--token` or `--token-file` |

## Docs

- [`AGENT.md`](AGENT.md) — CLI and HTTP reference (checking files, inspecting goal states, syncing workspaces, running `lake build`, checking axioms, and saving snapshots)
- [`deploy/lean-server.service`](deploy/lean-server.service) — `systemd` unit template

## Use cases
- Lean backend for developing winning system at [Lean Refactor Competition](https://huggingface.co/spaces/delta-lab-ai/lean-refactor-arena)
- Earlier iterations on UW Hyak Computing Cluster used in TheoremGraph.
