# lean-server

A server for running coding and theorem-proving agents (Claude Code, Codex, or custom harnesses) against Lean 4 projects on a Linux machine, whether agents are working on individual proofs, files, modules, or entirely different libraries on the same server. This may also be used for data generation. There is no orchestration layer provided in this backend. 

Running `lake build` from bash on every edit reloads `Mathlib` imports each time, while giving every agent in a multi-agent system its own `lake serve` process quickly runs out of memory. `lean-server` keeps a dynamically sized pool of warm `lake serve` processes and exposes a CLI, MCP, Python client, and HTTP API backed by:

- **Shared warm Lean servers:** Agents working on files with the same imports share a bounded pool of warm `lake serve` processes for Salsa-style incremental reuse across edits, while long files stay isolated so edits remain fast and idle workers are closed automatically before memory runs out.
- **Nix-style workspace layers:** Each agent gets an isolated workspace backed by symlinks to a shared immutable base layer, avoiding copies of `.lake/build` and letting workers share compiled `.olean` files in memory.
- **Reusable layer snapshots and queued builds:** Once an agent builds new lemmas, you can promote that workspace into a new immutable layer so other agents rebase onto the compiled `.olean`s immediately without recompiling, while `lake build` jobs are queued so they don't thrash CPU and RAM.

Note 1: This server is derived from an HPC-specific version built for our cluster setup, and may be less robust on general single-machine environments as a result.

Note 2: This server is not intended to optimize single-agent workflows, or small numbers of agents with substantial system resources.

## Benchmarks

On an 8-core, 51 GB Linux machine running 16 agents for 25 minutes on [`anthropics/fermats-last-theorem`](https://github.com/anthropics/fermats-last-theorem) (`543` theorems across 16 coupled modules), `lean-server` merged **354 vs 105** theorems to `main` (**3.37×**), completed **9/16 vs 1/16** modules, and held peak CPU contention to **2.1× vs 14.6×** cores with `0` OOMs. Full breakdown in [`benchmarks/flt-coupled16.md`](benchmarks/flt-coupled16.md).

![16-agent FLT benchmark: CPU contention on 8 cores vs theorems merged over 25 minutes](benchmarks/flt-coupled16-run5.png)

On a Mathlib4 (`v4.35.0`) multi-file concurrency sweep from 4 to 24 agents, `lean-server` stays around `15 GB` RAM with `1.3–2.5s` checks at 16 and 24 agents, where per-agent `lake serve` times out (though at 4 agents, per-agent workflows beat the overhead this setup introduces). Full numbers and reproduction scripts in [`benchmarks/`](benchmarks/README.md).

## Requirements

- Linux (`x86_64` or `aarch64`) with `elan` or a pre-installed Lean 4 toolchain (macOS support is in the works)
- Suitable for machines with 16+ GB RAM and 4+ CPU cores
- Rust (`cargo`, stable / 2024 edition) to build from source, or a prebuilt `lean-server` binary
- Optional: `bubblewrap` (`sudo apt-get install -y bubblewrap`) for single-host sandboxing
- Optional: Python 3.11+ if using the Python client (`python/lean_server_client.py`)

## Quickstart

### 1. Build and start the server

```bash
cargo build --release --locked
export PATH="$PWD/target/release:$PATH"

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

`python/lean_server_client.py` uses the Python standard library only:

```python
from lean_server_client import LeanServerClient

client = LeanServerClient(url="http://127.0.0.1:8765", token="...")
res = client.check("demo", "theorem t (n : Nat) : n + 0 = n := Nat.add_zero n\n")
assert res["ok"]
```

### 4. Local load check

```bash
lean-server bench --project demo --concurrency 1,2,4,8 --checks-per-level 12
```

## Docs

- [`AGENT.md`](AGENT.md) — CLI, MCP, HTTP API, and server flags
- [`benchmarks/flt-coupled16.md`](benchmarks/flt-coupled16.md) & [`benchmarks/README.md`](benchmarks/README.md) — full benchmark tables and scripts
- [`deploy/lean-server.service`](deploy/lean-server.service) — `systemd` unit template
