# `lean-server` Agent Quick Reference

Use `lean-server` directly from the shell or HTTP. No MCP server needed.

## Connection Env Vars

```bash
export LEAN_SERVER_URL=http://127.0.0.1:8765   # or LEAN_SERVER_SOCKET=/run/lean-server/lean-server.sock
export LEAN_SERVER_TOKEN="<bearer-token>"      # omit if server has no --token / --token-file
```

## CLI Commands (Exit Codes: `0` = ok, `1` = Lean check/goal failed, `2` = CLI/API error)

```bash
# Check server status and registered projects
lean-server health
lean-server projects --json

# Type-check a file or stdin snippet
lean-server check --project mathlib Proof.lean --json
cat Proof.lean | lean-server check --project mathlib --stdin --json

# Inspect tactic goal state at 1-based LINE (returns goals_before & goals_after) or LINE:COL
lean-server goal --project mathlib Proof.lean 14 --json
lean-server goal --project mathlib Proof.lean 14:2 --json

# Parallel batch check (files or JSONL {"file":"A.lean","content":"..."} on stdin)
lean-server batch-check --project mathlib a.lean b.lean --json
```

## Multi-File Workspace Workflow (HTTP / `curl`)

Use workspaces when editing files with multiple lemmas or local imports (preserves warm LSP snapshots across edits via ranged `didChange`).

```bash
AUTH=(-H "Authorization: Bearer $LEAN_SERVER_TOKEN" -H "Content-Type: application/json")

# 1. Sync files (full=true mirrors snapshot; full=false applies incremental patch)
curl -sf "${AUTH[@]}" -X POST "$LEAN_SERVER_URL/v1/workspaces/ws1/sync" \
  -d '{"project":"mathlib","full":false,"files":{"Work.lean":"import Mathlib\n\ntheorem t : True := trivial\n"}}'

# 2. Incremental check & goal inspection
curl -sf "${AUTH[@]}" -X POST "$LEAN_SERVER_URL/v1/workspaces/ws1/check" \
  -d '{"files":["Work.lean"],"timeout_s":120}'
curl -sf "${AUTH[@]}" -X POST "$LEAN_SERVER_URL/v1/workspaces/ws1/goal" \
  -d '{"file":"Work.lean","line":3}'

# 3. Compile .oleans (with reverse-import invalidation) & verify kernel axioms
curl -sf "${AUTH[@]}" -X POST "$LEAN_SERVER_URL/v1/workspaces/ws1/build" \
  -d '{"targets":["Work"],"old":true,"invalidate_dependents_of":["Work.lean"]}'
curl -sf "${AUTH[@]}" -X POST "$LEAN_SERVER_URL/v1/workspaces/ws1/axioms" \
  -d '{"module":"Work","declarations":["t"]}'

# 4. Promote built workspace to a reusable read-only layer, or delete workspace
curl -sf "${AUTH[@]}" -X POST "$LEAN_SERVER_URL/v1/workspaces/ws1/promote" -d '{"name":"layer1"}'
curl -sf "${AUTH[@]}" -X DELETE "$LEAN_SERVER_URL/v1/workspaces/ws1"
```

## Key JSON Response Fields

- **`check`**: `ok` (bool), `error_count`, `warning_count`, `elapsed_ms`, `lsp_elapsed_ms`, `cached`, `diagnostics[]` (`file`, `line`, `col`, `severity`, `message`).
- **`goal`**: `ok`, `goals_before[]` & `goals_after[]` (when `col` omitted) or `goals[]` (when `col` given).
- **`axioms`**: `ok`, `declarations.<name>` (`clean`, `uses_sorry`, `axioms[]`, `nonstandard_axioms[]`).
- **Errors**: `{"ok": false, "error": {"code": "...", "message": "...", "retryable": true|false}}` — retry only when `retryable` is `true` (e.g. HTTP `503`/`504`).
