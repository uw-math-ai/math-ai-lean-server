# Live Multi-Agent Anthropic `FLT` Evaluation ($N = 16 \times 25\text{ min}$)

We evaluated `lean-server` (zero manual pool-sizing knobs, `pool_sizing_mode: dynamic`, commit `5cd0aee`) against standard CLI Lean tooling (`git` + `lake --old`) on a coupled multi-file formalization sprint derived from [`anthropics/fermats-last-theorem`](https://github.com/anthropics/fermats-last-theorem) (`v4.33.0`, `8,690` Mathlib `.olean`s).

## Setup & Protocol

- **Hardware (unmodified):** 8 vCPU, `50.99 GiB` RAM, `0` swap (Google Colab High-RAM CPU runtime).
- **Workload:** 16 heavy `FLT` modules (`730L–3,361L` carved seed / `1,128L–4,447L` original; `21,831L` total across `P2M/Sol/S_*.lean`) with their bottom halves carved into **`543` exact kernel-trackable `sorry` theorems**, coupled via downstream theorem wrappers (`Theorems/Thm_*.lean`) into a shared fan-in target (`Theorems/FLT_Milestone.lean`).
- **Agents:** 16 concurrent `Gemini Hydrogen (High)` agents running for `25` minutes per arm (counterbalanced: `git` + `lake --old` first, cooled to `load1 < 1.0`, then `lean-server`; identical model, identical `240s` command timeout, identical `3–5` theorem checkpoint cadence, `0/32` runner dropouts, reference solutions purged before setup).
- **Symmetric integration contract:** Before every local commit, agents pull teammates' commits (`git pull --rebase --autostash origin main`) and build **both** their module wrapper (`Theorems.Thm_*`) and the shared milestone (`Theorems.FLT_Milestone`). A host-side 10s batched merge queue checks `.olean`/`.trace` freshness symmetrically for both arms, merges committed blobs onto `origin/main`, and (in Arm 1) promotes immutable shared layers (`lean-server work promote`).
- **Strict Lean 4 kernel grading:** After a hard `25:00` cutoff (zero drain grace), every module's `origin/main`, local committed `HEAD`, and final working tree are re-compiled from scratch against the clean seed and verified with an in-process Lean 4 metaprogram checking `!usesSorry`, `Lean.collectAxioms ⊆ {propext, Classical.choice, Quot.sound}`, and exact `(levelParams, hash ci.type)` equality against seed (`0/543` drift across all states in both arms).

## Headline Results (`Gemini Hydrogen (High)`, `N = 16 × 25 min`)

| Metric | Standard `git` + `lake --old` | Zero-Knob `lean-server` | Advantage |
| :--- | :---: | :---: | :---: |
| **`origin/main` Integrated (at 25:00 cutoff)** | `105 / 543` (`19.3%`, `1/16` full) | **`354 / 543` (`65.2%`, `9/16` full)** | **`3.37×`** (`+249` thms, `9.0×` full) |
| **Committed `HEAD` (`FLT_Milestone` built)** | `121 / 543` (`22.3%`, `1/16` full) | **`363 / 543` (`66.9%`, `11/16` full)** | **`3.00×`** (`+242` thms, `11.0×` full) |
| **Final Worktree Verified** | `133 / 543` (`24.5%`, `5/16` full) | **`382 / 543` (`70.3%`, `12/16` full)** | **`2.87×`** (`+249` thms, `2.40×` full) |
| **Best Verified Across All States** | `188 / 543` (`34.6%`, `5/16` full) | **`404 / 543` (`74.4%`, `12/16` full)** | **`2.15×`** (`+216` thms, `2.40×` full) |
| **Largest 4 Modules (`M01, M03, M04, M05`, `256` thms)** | `0` main / `0` HEAD / `0` wt / `0` best | **`143` main / `143` HEAD / `162` wt / `184` best** | **`M04` `49/49` main, `M03` `86/86` wt** |
| **Head-to-Head Per Module (`origin/main` / `best`)** | `1` win (`M07`) | **`12` wins** (`3` ties) / **`9` wins** (`6` ties) | **`12–1–3`** / **`9–1–6`** |
| **Statement / Type / Axiom Drift** | `0 / 543` | `0 / 543` | Exact kernel match |
| **Promoted Shared Layers Landed** | N/A | **`11` promoted layers** (`19` merged commits, `13/16` modules) | Continuous shared `.olean` reuse |
| **Shared-Header Warm Routing** | N/A | **`134 / 134`** (`0` workspace-dedicated fallback) | `100%` warm shared routing |
| **Host `load1` (start / p50 / p90 / peak)** | `0.99` / `21.28` / `62.35` / **`117.11`** | **`0.98` / `11.78` / `14.21` / `16.80`** | **`6.97×` lower peak / `4.39×` lower p90** |
| **Integration Build Latency (`p50` / `p90` / timeouts)** | `214.8s` / `240.7s` / **`14/34` (`41.2%`)** | **`78.2s` / `144.4s` / `2/38` (`5.3%`)** | **`2.75×` faster p50 / `7.8×` lower timeout rate** |
| **Subsequent Check Latency (`p50` / `p90` / timeouts)** | `91.0s` / `240.1s` / **`10/87` (`11.5%`)** | **`61.7s` / `137.3s` / `2/108` (`1.9%`)** | **`1.48×` faster p50 / `6.2×` lower timeout rate** |
| **Total `240s` Command Timeouts** | `24 / 218` (`11.0%`) | **`4 / 205` (`2.0%`)** | **`6.0×` fewer timeouts** |
| **Min Available Host RAM / OOM Kills** | `20.33 GiB` / `0` | `7.81 GiB` (`18.62 GiB` final, `79.4 MiB` daemon PSS) / `0` | `0` OOMs, `0` daemon warnings/errors |

## Per-Module Kernel Breakdown (`543` Theorems, `0` Drift)

| Module | Seed Lines | Thms | Arm 2 (`main / HEAD / wt / best`) | Arm 1 (`main / HEAD / wt / best`) |
| :--- | :---: | :---: | :---: | :---: |
| `M01` (`S_RingHom_isPushout...`) | `1,831L` | `54` | `0 / 0 / 0 / 0` | **`0 / 0 / 27 / 27`** |
| `M02` (`S_RegularSingular_exists_logDepth...`) | `3,361L` | `31` | `0 / 0 / 0 / 0` | `0 / 0 / 0 / 0` |
| `M03` (`S_QuadraticForm_exists_ternary...`) | `3,134L` | `86` | `0 / 0 / 0 / 0` | **`72 / 72 / 86 / 86`** |
| `M04` (`S_RegularSingular_exists_const...`) | `2,439L` | `49` | `0 / 0 / 0 / 0` | **`49 / 49 / 49 / 49`** |
| `M05` (`S_AutomorphicForm_GL2Twisted_split...`) | `1,287L` | `67` | `0 / 0 / 0 / 0` | **`22 / 22 / 0 / 22`** |
| `M06` (`S_AutomorphicForm_GL2Twisted_elliptic...`) | `733L` | `27` | `19 / 19 / 0 / 19` | **`27 / 27 / 27 / 27`** |
| `M07` (`S_AutomorphicForm_GL2Twisted_chebyshevU...`) | `794L` | `36` | **`25 / 25 / 0 / 25`** | `0 / 0 / 0 / 0` |
| `M08` (`S_rademacher_phi_...eleven`) | `1,066L` | `29` | `13 / 13 / 29 / 29` | **`29 / 29 / 29 / 29`** |
| `M09` (`S_rademacher_phi_...five`) | `1,066L` | `29` | `5 / 10 / 15 / 15` | **`29 / 29 / 29 / 29`** |
| `M10` (`S_rademacher_phi_...thirteen`) | `1,066L` | `29` | `0 / 0 / 29 / 29` | **`29 / 29 / 29 / 29`** |
| `M11` (`S_rademacher_phi_...thirtySeven`) | `1,066L` | `29` | `11 / 11 / 0 / 11` | **`26 / 29 / 29 / 29`** |
| `M12` (`S_rademacher_phi_...seven`) | `1,066L` | `29` | `5 / 16 / 16 / 16` | **`29 / 29 / 29 / 29`** |
| `M13` (`S_dedekindSum_of_mul_modEq_one`) | `731L` | `12` | `12 / 12 / 12 / 12` | `12 / 12 / 12 / 12` |
| `M14` (`S_rademacher_phi_level_congruence`) | `731L` | `12` | `5 / 5 / 12 / 12` | **`12 / 12 / 12 / 12`** |
| `M15` (`S_dedekindSum_add_dedekindSum`) | `730L` | `12` | `6 / 6 / 12 / 12` | **`12 / 12 / 12 / 12`** |
| `M16` (`S_rademacher_phi_step`) | `730L` | `12` | `4 / 4 / 8 / 8` | **`6 / 12 / 12 / 12`** |
| **Total** | **`21,831L`** | **`543`** | **`105 / 121 / 133 / 188`** | **`354 / 363 / 382 / 404`** |

## Additional Runs & Architectural Gates

- **Cross-model replication (`Gemini Hydrogen (Medium)`, `N = 16 × 25 min`):** `195` vs `88` `origin/main` (`2.22×`), `253` vs `105` worktree (`2.41×`), `324` vs `147` best (`2.20×`), active peak `load1` `14.75` vs `119.57` (`8.11×` lower), `0` OOMs.
- **Short-window dual-VM stress replication (`Gemini Hydrogen (High)`, `N = 16 × 22 min` on two concurrent 51 GiB VMs):** `lean-server` maintained `5.99×` lower peak `load1` (`14.00` vs `83.81`), `3.17×` faster build p50 (`74.5s` vs `235.7s`, `48.0%` baseline build timeouts), `1.36×` faster check p50 (`45.5s` vs `61.8s`), and `1.57×` more committed `HEAD` theorems (`116` vs `74`). On `origin/main` (`47` vs `58`) and `worktree` (`168` vs `235`), halving `CheckGate` (`4 → 2`) under active builds queued up to `6` checks and caused `15` check timeouts in the shorter 22-minute window (`M04`, `M11`, `M15` committed right before cutoff); pooled across both `Gemini Hydrogen (High)` runs (`n = 2`, 64 agent-runs), `lean-server` achieved **`2.46×` on `origin/main` (`401` vs `163`, `10/32` vs `2/32` full modules)**, **`2.46×` on `HEAD` (`479` vs `195`)**, and **`1.49×` in worktree (`550` vs `368`)**.
- **0-quota simultaneous 8-build + 8-check storm gate (`50.99 GiB`, `5cd0aee`):** Firing `8` concurrent `work build`s (`Thm_*` + `FLT_Milestone`) alongside `8` warm `work check`s completed **`8/8` builds + `8/8` checks in `97.1s` total wall** (`0` timeouts, `max_active_builds = 2`, `max_load1 = 12.02`, `min_avail_gb = 27.74 GiB`).
- **0-quota live-loop gate (`50.99 GiB`):** Warm 4-in-flight `+40L` checks across all 16 carved `FLT` files ran at **`1.93s` p50 (`17.9 ms` `work goal`)** vs `16.23s` p50 for `lake --old env lean` (`8.41×` faster). Promoting an unrelated teammate layer and rebasing all 16 workspaces took `0.10s` promote + `0.11s` rebase with **`0` warm sessions evicted** and **`1.98s` p50** post-rebase checks.
- **8-teammate fan-in milestone gate (`50.99 GiB`):** After 8 teammates merge, running `lake --old build Theorems.FLT_Milestone` across 16 clones spawned `144` `lean`/`lake` processes (`35.85 GiB` anon, `3.32 GiB` min free) with **`0/16` finishing within `240s`**. Zero-knob `lean-server` completed **`16/16`** in `105.7s` total wall (`41.89 GiB` min available RAM, `0` OOMs).
