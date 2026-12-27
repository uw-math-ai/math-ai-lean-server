# lean-server

A server for running coding and theorem-proving agents (Claude Code, Codex, or custom harnesses) against Lean 4 projects on a Linux machine, whether agents are working on individual proofs, files, modules, or entirely different libraries on the same server.

Running `lake build` from bash on every edit reloads `Mathlib` imports each time, while giving every agent in a multi-agent system its own `lake serve` process quickly runs out of memory. `lean-server` keeps a pool of warm `lake serve` processes and exposes a CLI, Python client, and API for: 

- **Fast incremental checking and goal states:** Reuses warm Lean servers across edits so unchanged imports and earlier proofs in a file aren't re-elaborated, and waits for diagnostics to finish before returning.
- **Multi-file and multi-library workspaces:** Register multiple Lean/Mathlib projects on one server (`--project name=path`). Each agent gets an isolated workspace backed by a shared "layer", allowing efficient sharing of memory and other system resources. 
- **Saving built library snapshots:** Lets you snapshot a built workspace so other agents can immediately check and build new files on top of the newly proved lemmas.

Note: This server is derived from an HPC-specific version built for our cluster setup, and may be less robust on general single-machine environments as a result.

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

## Benchmarks

We tested `lean-server` on an 8-core, 50 GB RAM machine against two standard setups: giving each agent its own git worktree and `lake serve` process, and running `lake env lean` in a 4-worker pool. All three share the same prebuilt Mathlib (`v4.35.0`) cache.

In each run, agents build two shared modules, write new modules that import them, edit one of the shared modules mid-way through, and update the dependent modules to match:

| Agents | Setup | Completed | Total time | Median check | Peak RAM |
| ---: | :--- | :--- | ---: | ---: | ---: |
| 4 | `lean-server` (4 workers) | yes | 186 s | 0.5 s | 15.5 GB |
| 4 | `lake serve` per agent | yes | 144 s | 0.3 s | 14.9 GB |
| 8 | `lean-server` (4 workers) | yes | 189 s | 0.7 s | 14.7 GB |
| 8 | `lake serve` per agent | yes | 282 s | 0.4 s | 23.0 GB |
| 16 | `lean-server` (4 workers) | yes | 193 s | 1.3 s | 14.6 GB |
| 16 | `lake serve` per agent | timed out | — | — | 25.7 GB |
| 16 | `lake env lean` (4 workers) | yes | 349 s | 35.9 s | 11.5 GB |
| 24 | `lean-server` (4 workers) | yes | 225 s | 2.5 s | 15.3 GB |
| 24 | `lake serve` per agent | timed out | — | — | 34.9 GB |

With 4 agents, giving each agent its own `lake serve` is slightly faster since everything fits in RAM. Above 8 agents, `lean-server` keeps memory around 15 GB and checks in 1–2 seconds, while per-agent `lake serve` times out and `lake env lean` slows down to 36 seconds per check. Full details and scripts are in [`benchmarks/`](benchmarks/README.md).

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
