# Benchmarks

This directory documents two complementary evaluations on an 8-vCPU, `50–51 GiB` RAM Linux machine:

1. **[`flt-coupled16.md`](flt-coupled16.md) — Live $N = 16 \times 25\text{ min}$ multi-agent Anthropic `FLT` evaluation (`v4.33.0`, zero manual knobs):** Paired live LLM swarms formalizing `543` kernel-trackable theorems across 16 heavy coupled modules (`730L–3,361L`). Zero-knob `lean-server` delivered **`3.37×` more theorems integrated on `origin/main` (`354` vs `105`, `9/16` vs `1/16` full modules)**, **`2.87×` worktree verified (`382` vs `133`)**, **`2.15×` best verified (`404` vs `188`)**, **`6.97×` lower peak `load1` (`16.80` vs `117.11`)**, and **`6.0×` fewer timeouts (`4` vs `24`)** with `0` OOMs.
2. **Deterministic multi-file replay (`v4.35.0`, below):** Scripted concurrency sweep (`N = 4..24`) comparing `lean-server`, per-agent `lake serve`, and `lake env lean`.

---

## Deterministic Multi-File Replay (`v4.35.0`)

We tested `lean-server` on a multi-file Mathlib (`v4.35.0`) project against two standard ways to run multiple agents on one Linux machine:

- **`lake serve` per agent:** Each agent gets its own git worktree and `lake serve` process (2 threads each), sharing the same prebuilt Mathlib `.lake/packages` cache. When shared modules are built, the updated files and `.lake/build` artifacts are copied to every worktree and the LSP sessions are notified of the file changes.
- **`lake env lean` (4 workers):** Runs `lake env lean` in a 4-worker pool (2 threads each, matching `lean-server`'s CPU budget) against the shared Mathlib cache. It never runs out of memory, but reloads Mathlib on every edit and cannot answer LSP goal queries.

Single-file REPL servers (such as Kimina / `repl` and Pantograph) are left out because they target single-file proof checking rather than multi-file library builds.

## What the benchmark runs

[`multifile_replay.py`](multifile_replay.py) replays the same sequence of edits, broken proofs, goal checks, fixes, and module builds across all setups:

1. Two agents write and check two shared modules (`CoreAlg` and `CoreOrder`), while the rest work on separate prep files.
2. Both shared modules are built, checked for `sorry`/axioms, and published to the rest of the agents (snapshot on `lean-server`; git commit, `lake build`, and artifact sync on the native setups).
3. All agents write new modules that import `CoreAlg` and `CoreOrder`, going through several edit-error-goal-fix rounds with short pauses between requests.
4. One agent edits `CoreAlg` to add new lemmas, rebuilds it, and publishes the update.
5. Every agent updates its module to use the new lemmas from `CoreAlg`.
6. Outside the benchmarked tool, all final files are copied into a fresh directory and checked with `lake build`.

`lean-server` runs with result caching turned off (`--ephemeral-cache-size 0`) and fresh theorem names on every run so Lean elaborates everything for real.

## Results (8 vCPU, 50 GB RAM, Lean `v4.35.0`, Mathlib4)

Raw output: [`results-colab-multifile-v435.json`](results-colab-multifile-v435.json).  
`lean-server` ran with 4 `lake serve` workers × 2 threads (`--max-lsp-sessions 4 --lsp-threads 2 --ephemeral-cache-size 0 --sandbox direct`).

| Agents | Setup | Completed | Checks passed | Total time | Ops/min | Median check | Peak RAM | Min free RAM | Final `lake build` |
| ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| 4 | `lean-server` (4 workers) | yes | 38 / 38 | 185.5 s | 12.3 | 0.53 s | 15.5 GB | 39.6 GB | pass (7 files) |
| 4 | `lake serve` per agent | yes | 38 / 38 | 144.5 s | 15.8 | 0.33 s | 14.9 GB | 37.0 GB | pass (7 files) |
| 4 | `lake env lean` (4 workers)\* | yes | 32 / 32 | 151.7 s | 12.7 | 8.81 s | 10.4 GB | 46.6 GB | pass (7 files) |
| 8 | `lean-server` (4 workers) | yes | 70 / 70 | 189.0 s | 22.2 | 0.66 s | 14.7 GB | 39.6 GB | pass (11 files) |
| 8 | `lake serve` per agent | yes | 70 / 70 | 281.6 s | 14.9 | 0.38 s | 23.0 GB | 8.3 GB | pass (11 files) |
| 8 | `lake env lean` (4 workers)\* | yes | 60 / 60 | 211.7 s | 17.0 | 17.00 s | 12.0 GB | 46.7 GB | pass (11 files) |
| 16 | `lean-server` (4 workers) | yes | 134 / 134 | 193.4 s | 41.6 | 1.26 s | 14.6 GB | 39.7 GB | pass (19 files) |
| 16 | `lake serve` per agent | timed out | 4 / 36 | 293.4 s | 0.8 | — | 25.7 GB | 8.3 GB | skipped |
| 16 | `lake env lean` (4 workers)\* | yes | 116 / 116 | 348.7 s | 20.0 | 35.94 s | 11.5 GB | 46.7 GB | pass (19 files) |
| 24 | `lean-server` (4 workers) | yes | 198 / 198 | 225.0 s | 52.8 | 2.50 s | 15.3 GB | 18.1 GB | pass (27 files) |
| 24 | `lake serve` per agent | timed out | 2 / 52 | 382.1 s | 0.3 | — | 34.9 GB | 9.8 GB | skipped |

*\*`lake env lean` skips goal-state queries (6, 10, and 18 skipped at 4, 8, and 16 agents) because it has no LSP server.*

With 4 agents on a 50 GB machine, giving each agent its own `lake serve` is slightly faster because everything fits in memory. At 8 agents, `lean-server` finishes about 1.5× faster while using 8 GB less RAM. At 16 and 24 agents, per-agent `lake serve` times out before finishing phase 1, and `lake env lean` slows down to 36 seconds per edit, while `lean-server` stays around 15 GB of RAM and finishes all 24 agents in under 4 minutes.

On smaller machines (16–32 GB RAM), per-agent `lake serve` runs into memory limits earlier—roughly once there are more agents than full-Mathlib `lake serve` processes that fit in RAM (~3.5–4.5 GB each).

## Reproducing

Start from a Lean `v4.35.0` project depending on Mathlib4 with `BenchLib/Base.lean` built (`lake update mathlib && lake exe cache get && lake build BenchLib`), then run:

```bash
python3 benchmarks/multifile_replay.py \
  --project-dir /path/to/benchlib \
  --concurrency 4,8,16,24 \
  --systems lean-server,native-worktrees,native-subprocess \
  --subprocess-max-n 16 \
  --max-sessions 4 \
  --lsp-threads 2 \
  --phase-timeout-s 180 \
  --json-out benchmarks/results.json
```
