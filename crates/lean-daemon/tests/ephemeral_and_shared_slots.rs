//! Integration tests for ephemeral slot LRU eviction, warm slots, file progress diagnostics, and shared-header slot multiplexing.

mod common;
use axum::body::Body;
use axum::http::Request;
use axum::http::StatusCode;
use common::{send_req, setup_test_project, write_fake_lake_bin, write_mock_lsp_script};
use lean_daemon::config::SandboxMode;
use lean_daemon::config::ServerConfig;
use lean_daemon::engine::EngineHooks;
use lean_daemon::engine::LeanEngine;
use lean_daemon::http_api::AppState;
use lean_daemon::http_api::build_router;
use serde_json::Value;
use serde_json::json;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::sync::Arc;
use tokio::sync::watch;

#[tokio::test]
async fn ephemeral_custom_file_lru_eviction_unlinks_and_restores_base_file() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.max_lsp_sessions = Some(1);
    cfg.ephemeral_slots_per_layer = Some(1);
    cfg.max_open_files = 1; // Force LRU eviction on second file!
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);

    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    // 1. Check a custom nested scratch file -> retained while open in LSP.
    let r1 = engine
        .check_ephemeral(
            "demo",
            "theorem c1 : True := trivial\n",
            "nested/CustomA.lean",
            30.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(r1["ok"], true);
    let slot_dir = engine.config.work_root.join("ephemeral/demo/slot-0");
    assert!(slot_dir.join("nested/CustomA.lean").is_file());

    // 2. Check a second file -> LRU evicts nested/CustomA.lean, triggering SessionGen-fenced on_close
    //    which unlinks nested/CustomA.lean AND prunes empty parent directory `nested/`!
    let r2 = engine
        .check_ephemeral(
            "demo",
            "theorem c2 : True := trivial\n",
            "Scratch.lean",
            30.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(r2["ok"], true);
    assert!(!slot_dir.join("nested/CustomA.lean").exists());
    assert!(!slot_dir.join("nested").exists());

    // 3. Check modifying BaseMod.lean (seeded from base layer without .olean) then evicting it ->
    //    RestoreFromBase atomically restores original base content instead of deleting!
    let r3 = engine
        .check_ephemeral(
            "demo",
            "theorem modified : True := trivial\n",
            "BaseMod.lean",
            30.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(r3["ok"], true);
    let r4 = engine
        .check_ephemeral(
            "demo",
            "theorem c4 : True := trivial\n",
            "Scratch.lean",
            30.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(r4["ok"], true);
    let restored_text = fs::read_to_string(slot_dir.join("BaseMod.lean")).unwrap();
    assert!(
        restored_text.contains("base_ok"),
        "BaseMod.lean must be restored from base layer"
    );

    engine.shutdown().await;
}

#[tokio::test]
async fn p1_and_p2_warm_distinct_slots_restore_olean_shed_aliases_and_strict_bools() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);
    fs::write(
        proj.path.join(".lake/build/lib/lean/BaseMod.olean"),
        b"base-clean-olean",
    )
    .unwrap();

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.max_lsp_sessions = Some(4);
    cfg.max_concurrent_checks = Some(4);
    cfg.ephemeral_slots_per_layer = Some(2);
    cfg.build_memory_headroom_mb = Some(1024);
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);

    let engine = LeanEngine::new(
        cfg,
        EngineHooks {
            // Report low available memory (256 MiB < 1024 MiB headroom) so pre_build_shed fires!
            memory_reader: Some(Arc::new(|| (4u64 << 30, 256u64 << 20))),
            pss_reader: Some(Arc::new(|_| 100u64 << 20)),
            axioms_runner: None,
        },
    )
    .unwrap();
    let (shutdown_tx, _rx) = watch::channel(false);
    let app = build_router(AppState {
        engine: Arc::clone(&engine),
        bearer_token: None,
        shutdown_tx,
    });

    let post_json = |uri: &str, body: Value| {
        Request::post(uri)
            .header("Content-Type", "application/json")
            .body(Body::from(serde_json::to_vec(&body).unwrap()))
            .unwrap()
    };

    // 1. P1-5: `/warm` rejects both `imports` and `content` with 400.
    let (st, err) = send_req(
        &app,
        post_json(
            "/v1/layers/demo/warm",
            json!({ "imports": ["Init"], "content": "#check True\n", "wait": true }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::BAD_REQUEST);
    assert_eq!(err["error"]["code"], "invalid_request");

    // 2. P1-5: `/warm` with `count: 2` acquires 2 DISTINCT slots (so both slot-0 & slot-1 spin up!).
    let (st, warm_res) = send_req(
        &app,
        post_json(
            "/v1/layers/demo/warm",
            json!({ "imports": ["Init"], "count": 2, "wait": true }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(warm_res["warmed"], 2);
    assert_eq!(warm_res["failed"], 0);
    assert_eq!(
        engine.lsp_pool.stats().await.0,
        2,
        "count=2 must warm 2 distinct slots rather than collapsing onto slot-0"
    );

    // 3. P1-5: `restore_to_base` purges overlaid `.olean` AND restores base `.lake/build` `.olean`!
    let (st, _) = send_req(
        &app,
        post_json(
            "/v1/workspaces/ws_r/sync",
            json!({ "project": "demo", "files": { "BaseMod.lean": "theorem mod : True := trivial\n" } }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    let ws_path = engine.workspace_manager.get("ws_r").unwrap().path.clone();
    // Simulate a workspace-local rebuilt `.olean` (fresh inode, never writing through base symlink!).
    lean_daemon::sandbox::write_file_atomic(
        &ws_path.join(".lake/build/lib/lean/BaseMod.olean"),
        b"dirty-overlay-olean",
    )
    .unwrap();
    let (st, restored) = send_req(
        &app,
        post_json(
            "/v1/workspaces/ws_r/sync",
            json!({ "project": "demo", "restore_to_base": ["BaseMod.lean"] }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(restored["restored"], json!(["BaseMod.lean"]));
    assert_eq!(
        fs::read(ws_path.join(".lake/build/lib/lean/BaseMod.olean")).unwrap(),
        b"base-clean-olean"
    );

    // 4. P1-3: `pre_build_shed` field emitted on build response & `offset`/`max_bytes` aliases work!
    let (st, b_res) = send_req(
        &app,
        post_json(
            "/v1/workspaces/ws_r/build",
            json!({ "targets": ["BaseMod"] }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert!(b_res["pre_build_shed"]["closed_files"].as_u64().is_some());
    assert!(
        b_res["pre_build_shed"]["evicted_sessions"]
            .as_u64()
            .unwrap()
            >= 1
    );
    let bid = b_res["build_id"].as_str().unwrap();
    let (st, log_slice) = send_req(
        &app,
        Request::get(format!("/v1/builds/{bid}?offset=0&max_bytes=10"))
            .body(Body::empty())
            .unwrap(),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert!(log_slice["log"].as_str().unwrap().len() <= 10);

    // 5. P2-2: Non-boolean `"wait"`, `"full"`, `"old"`, `"include_error_goals"` return 400!
    for (uri, body) in [
        (
            "/v1/check",
            json!({ "project": "demo", "content": "#check True\n", "include_error_goals": "yes" }),
        ),
        ("/v1/layers/demo/warm", json!({ "wait": "true" })),
        (
            "/v1/workspaces/ws_r/sync",
            json!({ "project": "demo", "files": {}, "full": "false" }),
        ),
        ("/v1/workspaces/ws_r/build", json!({ "old": 1 })),
        ("/v1/workspaces/ws_r/builds", json!({ "wait": 0 })),
    ] {
        let (st, err) = send_req(&app, post_json(uri, body)).await;
        assert_eq!(st, StatusCode::BAD_REQUEST, "expected 400 for {uri}");
        assert_eq!(err["error"]["code"], "invalid_request");
    }

    // 6. P2-2: Refuses to unlink a non-socket regular file at socket_path on startup!
    let regular_file = tmp.path().join("not_a_socket.txt");
    fs::write(&regular_file, "important data").unwrap();
    let bind_err = lean_daemon::http_api::serve_http(
        Arc::clone(&engine),
        None,
        None,
        Some(regular_file.clone()),
        None,
    )
    .await
    .unwrap_err();
    assert_eq!(bind_err.code, "socket_path_exists");
    assert_eq!(fs::read_to_string(&regular_file).unwrap(), "important data");

    engine.shutdown().await;
}

#[tokio::test]
async fn ephemeral_dirty_restart_preserves_active_custom_file() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.max_lsp_sessions = Some(2);
    cfg.max_concurrent_checks = Some(2);
    cfg.ephemeral_slots_per_layer = Some(1);
    cfg.ephemeral_cache_size = 0;
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);

    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    // 1. Open two custom ephemeral files in slot-0: `StaleOther.lean` and `Leaf_1_0.lean`.
    let r0 = engine
        .check_ephemeral(
            "demo",
            "theorem stale_ok : True := trivial\n",
            "StaleOther.lean",
            15.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(r0["ok"], true);
    let r1 = engine
        .check_ephemeral(
            "demo",
            "theorem leaf_v1 : True := trivial\n",
            "Leaf_1_0.lean",
            15.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(r1["ok"], true);

    // 2. Simulate an unexpected LSP crash / disconnect leaving `open_files` populated on slot-0.
    let lease = engine
        .lsp_pool
        .acquire("__ephemeral__:demo:0", std::time::Duration::from_secs(5))
        .await
        .unwrap();
    let pid = lease.session().pid().expect("running mock LSP pid");
    lean_daemon::sandbox::kill_process_group(pid, std::time::Duration::ZERO);
    // Give the kernel a moment to reap/mark child dead, while keeping session in pool (non-recycled).
    tokio::time::sleep(std::time::Duration::from_millis(80)).await;
    lease.release().await;

    // 3. Re-checking `Leaf_1_0.lean` triggers `start_locked` -> `cleanup_locked` inside `ensure_open_locked`.
    //    `Leaf_1_0.lean` MUST NOT be unlinked out from under the active check (previously caused 404 file_not_found!),
    //    while `StaleOther.lean` IS still cleaned up by `on_close`.
    let r2 = engine
        .check_ephemeral(
            "demo",
            "theorem leaf_v2 : True := trivial\n",
            "Leaf_1_0.lean",
            15.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(
        r2["ok"], true,
        "recheck after dirty restart must succeed: {r2}"
    );

    let slot_dir = tmp.path().join("work/ephemeral/demo/slot-0");
    assert!(slot_dir.join("Leaf_1_0.lean").is_file());
    assert!(
        !slot_dir.join("StaleOther.lean").exists(),
        "non-active stale ephemeral file should still be unlinked during session restart"
    );

    engine.shutdown().await;
}

#[tokio::test]
async fn ephemeral_setup_failed_reopen_preserves_active_file() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.max_lsp_sessions = Some(2);
    cfg.max_concurrent_checks = Some(2);
    cfg.ephemeral_slots_per_layer = Some(1);
    cfg.ephemeral_cache_size = 0;
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);

    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    // 1. Trigger a Lake setup failure on custom ephemeral file `LeafSetup.lean`, marking URI in `setup_failed_uris`.
    let r1 = engine
        .check_ephemeral("demo", "SETUP_FAIL\n", "LeafSetup.lean", 15.0, false, 3)
        .await
        .unwrap();
    assert_eq!(r1["ok"], false);

    // 2. Next check on `LeafSetup.lean` forces LSP-only close + reopen (`close_uri_lsp_only_locked`).
    //    The file on disk MUST remain intact for both `check` and a subsequent `goal` call.
    let r2 = engine
        .check_ephemeral(
            "demo",
            "theorem setup_recovered : True := trivial\n",
            "LeafSetup.lean",
            15.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(
        r2["ok"], true,
        "reopen after setup failure must succeed: {r2}"
    );

    let slot_dir = tmp.path().join("work/ephemeral/demo/slot-0");
    assert!(
        slot_dir.join("LeafSetup.lean").is_file(),
        "LSP-only close before reopen must not unlink active ephemeral file on disk"
    );

    engine.shutdown().await;
}

#[tokio::test]
async fn lsp_file_progress_kind2_distinguishes_import_errors_from_worker_crashes_and_sends_dep_mode()
 {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    fs::create_dir_all(tc_dir.join("bin")).unwrap();
    let fake_lsp = tmp.path().join("fake_lsp_fp2.py");
    let log_file = tmp.path().join("did_open_log.jsonl");
    fs::write(
        &fake_lsp,
        format!(
            r#"import json, sys

LOG = {log_path:?}

def read_msg():
    cl = None
    while True:
        line = sys.stdin.buffer.readline()
        if not line:
            return None
        if line in (b"\r\n", b"\n"):
            break
        if line.lower().startswith(b"content-length:"):
            cl = int(line.split(b":", 1)[1].strip())
    if cl is None:
        return None
    return json.loads(sys.stdin.buffer.read(cl).decode("utf-8"))

def send(obj):
    raw = json.dumps(obj).encode("utf-8")
    sys.stdout.buffer.write(f"Content-Length: {{len(raw)}}\r\n\r\n".encode("ascii") + raw)
    sys.stdout.buffer.flush()

docs = {{}}
while True:
    msg = read_msg()
    if msg is None:
        break
    m = msg.get("method")
    if m == "initialize":
        send({{"jsonrpc": "2.0", "id": msg["id"], "result": {{"capabilities": {{}}}}}})
    elif m == "shutdown":
        send({{"jsonrpc": "2.0", "id": msg["id"], "result": None}})
    elif m == "exit":
        break
    elif m == "textDocument/didOpen":
        p = msg["params"]
        td = p["textDocument"]
        docs[td["uri"]] = (td["version"], td["text"])
        with open(LOG, "a", encoding="utf-8") as f:
            f.write(json.dumps({{"method": "didOpen", "uri": td["uri"], "dependencyBuildMode": p.get("dependencyBuildMode")}}) + "\n")
    elif m == "textDocument/didChange":
        td = msg["params"]["textDocument"]
        uri = td["uri"]
        cur_ver, cur_text = docs.get(uri, (0, ""))
        for ch in msg["params"].get("contentChanges", []):
            if "range" not in ch or ch["range"] is None:
                cur_text = ch["text"]
            else:
                lines = cur_text.splitlines(keepends=True)
                sl = ch["range"]["start"]["line"]
                cur_text = "".join(lines[:sl]) + ch["text"]
        docs[uri] = (td["version"], cur_text)
    elif m == "textDocument/didClose":
        uri = msg["params"]["textDocument"]["uri"]
        docs.pop(uri, None)
        with open(LOG, "a", encoding="utf-8") as f:
            f.write(json.dumps({{"method": "didClose", "uri": uri}}) + "\n")
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver, text = docs.get(uri, (1, ""))
        if "BAD_IMPORT" in text:
            # Emulate Lean 4 Watchdog: emits fileProgress(kind=2) + publishDiagnostics + waitForDiagnostics OK.
            send({{"jsonrpc": "2.0", "method": "$/lean/fileProgress", "params": {{"textDocument": {{"uri": uri, "version": ver}}, "processing": [{{"range": {{"start": {{"line": 0, "character": 0}}, "end": {{"line": 1, "character": 0}}}}, "kind": 2}}]}}}})
            send({{"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {{"uri": uri, "version": ver, "diagnostics": [{{"range": {{"start": {{"line": 0, "character": 0}}, "end": {{"line": 0, "character": 10}}}}, "severity": 1, "message": "unknown module prefix 'MissingMod'"}}]}}}})
            send({{"jsonrpc": "2.0", "id": msg["id"], "result": {{}}}})
        elif "CRASH_WORKER" in text:
            sys.stderr.write("fatal: FileWorker killed by OOM\n")
            sys.stderr.flush()
            import time
            time.sleep(0.05)
            send({{"jsonrpc": "2.0", "method": "$/lean/fileProgress", "params": {{"textDocument": {{"uri": uri, "version": ver}}, "processing": [{{"range": {{"start": {{"line": 0, "character": 0}}, "end": {{"line": 1, "character": 0}}}}, "kind": 2}}]}}}})
            send({{"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {{"uri": uri, "version": ver, "diagnostics": [{{"range": {{"start": {{"line": 0, "character": 0}}, "end": {{"line": 0, "character": 1}}}}, "severity": 1, "message": "Server process for Crash.lean crashed, likely due to a stack overflow or a bug."}}]}}}})
            send({{"jsonrpc": "2.0", "id": msg["id"], "result": {{}}}})
        else:
            send({{"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {{"uri": uri, "version": ver, "diagnostics": []}}}})
            send({{"jsonrpc": "2.0", "id": msg["id"], "result": {{}}}})
"#,
            log_path = log_file.to_string_lossy(),
        ),
    )
    .unwrap();

    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);
    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.lsp_dependency_build_mode = Some("never".to_owned());
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        fake_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(
        cfg,
        EngineHooks {
            memory_reader: Some(Arc::new(|| {
                (20 * 1024 * 1024 * 1024, 16 * 1024 * 1024 * 1024)
            })),
            pss_reader: None,
            axioms_runner: None,
        },
    )
    .unwrap();

    let ws_id = lean_kernel::types::WorkspaceId::parse("ws_fp2").unwrap();
    let mut files = std::collections::BTreeMap::new();
    files.insert(
        "BadImport.lean".to_owned(),
        "import BAD_IMPORT\n".to_owned(),
    );
    files.insert("Crash.lean".to_owned(), "CRASH_WORKER\n".to_owned());
    engine
        .sync_workspace_inline(&ws_id, Some("demo"), &files, &[], &[], false)
        .await
        .unwrap();

    // 1. Deterministic import/setup error with fileProgress(kind=2) MUST return ok=false with exact diagnostic (NOT 503!).
    let res = engine
        .check_workspace("ws_fp2", &["BadImport.lean".to_owned()], 20.0, false, 3)
        .await
        .expect("import error must return Ok(ok=false), not 503");
    assert_eq!(res["ok"], false);
    let diags = res["diagnostics"].as_array().unwrap();
    assert_eq!(diags.len(), 1);
    assert!(
        diags[0]["message"]
            .as_str()
            .unwrap()
            .contains("unknown module prefix 'MissingMod'")
    );

    // 2. Subsequent check after fixing BadImport.lean MUST send didClose + fresh didOpen (with dependencyBuildMode="never").
    let mut fixed = std::collections::BTreeMap::new();
    fixed.insert(
        "BadImport.lean".to_owned(),
        "theorem ok_now : True := trivial\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws_id, Some("demo"), &fixed, &[], &[], false)
        .await
        .unwrap();
    let res2 = engine
        .check_workspace("ws_fp2", &["BadImport.lean".to_owned()], 20.0, false, 3)
        .await
        .unwrap();
    assert_eq!(res2["ok"], true);

    let events: Vec<serde_json::Value> = fs::read_to_string(&log_file)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert!(
        events
            .iter()
            .all(|e| e["method"] != "didOpen" || e["dependencyBuildMode"] == "never"),
        "every didOpen must carry dependencyBuildMode=never: {events:?}"
    );
    assert!(
        events.iter().any(|e| e["method"] == "didClose"),
        "setup_failed_uris must trigger didClose before reopening: {events:?}"
    );

    // 3. Genuine worker crash with fileProgress(kind=2) MUST retry once and surface diagnostics + stderr in 503.
    let err = engine
        .check_workspace("ws_fp2", &["Crash.lean".to_owned()], 20.0, false, 3)
        .await
        .unwrap_err();
    assert_eq!(err.status, 503);
    assert_eq!(err.code, "lsp_fatal_file_progress");
    assert!(
        err.message.contains("crashed"),
        "503 error must include crash diagnostic: {}",
        err.message
    );
    assert!(
        err.message.contains("FileWorker killed by OOM"),
        "503 error must include stderr snippet: {}",
        err.message
    );

    // 4. Ghost-.olean soundness: deleting Helper.lean via sync MUST close open GhostUser.lean
    // so the next check reopens GhostUser.lean cleanly instead of reusing a stale FileWorker.
    let mut ghost_files = std::collections::BTreeMap::new();
    ghost_files.insert(
        "GhostHelper.lean".to_owned(),
        "def g : Nat := 1\n".to_owned(),
    );
    ghost_files.insert(
        "GhostUser.lean".to_owned(),
        "import GhostHelper\ntheorem u : g = 1 := rfl\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws_id, Some("demo"), &ghost_files, &[], &[], false)
        .await
        .unwrap();
    let ck_before = engine
        .check_workspace("ws_fp2", &["GhostUser.lean".to_owned()], 20.0, false, 3)
        .await
        .unwrap();
    assert_eq!(ck_before["ok"], true);
    let closes_before = fs::read_to_string(&log_file)
        .unwrap()
        .lines()
        .filter(|l| l.contains("didClose") && l.contains("GhostUser.lean"))
        .count();
    let opens_before = fs::read_to_string(&log_file)
        .unwrap()
        .lines()
        .filter(|l| l.contains("didOpen") && l.contains("GhostUser.lean"))
        .count();
    engine
        .sync_workspace_inline(
            &ws_id,
            Some("demo"),
            &std::collections::BTreeMap::new(),
            &["GhostHelper.lean".to_owned()],
            &[],
            false,
        )
        .await
        .unwrap();
    // Re-checking unchanged GhostUser.lean MUST synchronously observe didClose + a fresh didOpen!
    let _ = engine
        .check_workspace("ws_fp2", &["GhostUser.lean".to_owned()], 20.0, false, 3)
        .await
        .unwrap();
    let log_after = fs::read_to_string(&log_file).unwrap();
    let closes_after = log_after
        .lines()
        .filter(|l| l.contains("didClose") && l.contains("GhostUser.lean"))
        .count();
    let opens_after = log_after
        .lines()
        .filter(|l| l.contains("didOpen") && l.contains("GhostUser.lean"))
        .count();
    assert!(
        closes_after > closes_before && opens_after > opens_before,
        "deleting GhostHelper.lean must close and reopen GhostUser.lean (closes {closes_before}->{closes_after}, opens {opens_before}->{opens_after})"
    );

    engine.shutdown().await;
}

#[tokio::test]
async fn phase2b_shared_header_slot_multiplexes_two_workspaces_on_one_warm_worker() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);

    let lsp_log = tmp.path().join("shared_slot_lsp.jsonl");
    let fake_lsp = tmp.path().join("shared_slot_mock_lsp.py");
    fs::write(
        &fake_lsp,
        format!(
            r#"#!/usr/bin/env python3
import json, os, sys

LOG = {log_path:?}
docs = {{}}

def log(obj):
    with open(LOG, "a", encoding="utf-8") as f:
        f.write(json.dumps(obj) + "\n")

def send(obj):
    raw = json.dumps(obj).encode("utf-8")
    sys.stdout.buffer.write(f"Content-Length: {{len(raw)}}\r\n\r\n".encode("ascii") + raw)
    sys.stdout.buffer.flush()

def read_msg():
    hdr = b""
    while b"\r\n\r\n" not in hdr:
        ch = sys.stdin.buffer.read(1)
        if not ch:
            return None
        hdr += ch
    length = 0
    for line in hdr.split(b"\r\n"):
        if line.lower().startswith(b"content-length:"):
            length = int(line.split(b":", 1)[1].strip())
    body = b""
    while len(body) < length:
        chunk = sys.stdin.buffer.read(length - len(body))
        if not chunk:
            return None
        body += chunk
    return json.loads(body.decode("utf-8"))

while True:
    msg = read_msg()
    if msg is None:
        break
    method = msg.get("method")
    req_id = msg.get("id")
    params = msg.get("params") or {{}}
    if method == "initialize":
        log({{"event": "initialize", "pid": os.getpid()}})
        send({{"jsonrpc": "2.0", "id": req_id, "result": {{"capabilities": {{"textDocumentSync": 2}}}}}})
    elif method == "shutdown":
        send({{"jsonrpc": "2.0", "id": req_id, "result": None}})
    elif method == "exit":
        break
    elif method == "textDocument/didOpen":
        td = params["textDocument"]
        docs[td["uri"]] = {{"version": td["version"], "text": td["text"]}}
        log({{"event": "didOpen", "uri": td["uri"]}})
    elif method == "textDocument/didChange":
        td = params["textDocument"]
        uri = td["uri"]
        cur = docs.get(uri, {{"version": 0, "text": ""}})
        cur["version"] = td["version"]
        for ch in params.get("contentChanges", []):
            if "range" not in ch or ch["range"] is None:
                cur["text"] = ch["text"]
                log({{"event": "didChange", "uri": uri, "ranged": False}})
            else:
                lines = cur["text"].splitlines(keepends=True)
                sl = ch["range"]["start"]["line"]
                cur["text"] = "".join(lines[:sl]) + ch["text"]
                log({{"event": "didChange", "uri": uri, "ranged": True, "start_line": sl}})
        docs[uri] = cur
    elif method == "textDocument/didClose":
        docs.pop(params["textDocument"]["uri"], None)
    elif method == "textDocument/waitForDiagnostics":
        uri = params["uri"]
        doc = docs.get(uri, {{"version": 1, "text": ""}})
        diags = []
        for idx, ln in enumerate(doc["text"].splitlines()):
            if "ERROR_LINE" in ln:
                diags.append({{
                    "range": {{"start": {{"line": idx, "character": 0}}, "end": {{"line": idx, "character": 5}}}},
                    "severity": 1,
                    "message": f"mock error on line {{idx + 1}}",
                }})
        send({{
            "jsonrpc": "2.0",
            "method": "textDocument/publishDiagnostics",
            "params": {{"uri": uri, "version": doc["version"], "diagnostics": diags}},
        }})
        send({{"jsonrpc": "2.0", "id": req_id, "result": None}})
    elif method == "$/lean/plainGoal":
        pos = params["position"]
        send({{"jsonrpc": "2.0", "id": req_id, "result": {{"goals": [f"⊢ shared_goal@{{pos['line']+1}}:{{pos['character']+1}}"]}}}})
    elif req_id is not None:
        send({{"jsonrpc": "2.0", "id": req_id, "result": None}})
"#,
            log_path = lsp_log.to_string_lossy(),
        ),
    )
    .unwrap();
    fs::set_permissions(&fake_lsp, fs::Permissions::from_mode(0o755)).unwrap();

    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);
    fs::write(
        proj.path.join("lakefile.toml"),
        "name = \"demo\"\n\n[[lean_lib]]\nname = \"P2M\"\n",
    )
    .unwrap();
    fs::create_dir_all(proj.path.join("P2M/Sol")).unwrap();
    fs::write(
        proj.path.join("P2M/Base.lean"),
        "theorem p2m_base : True := trivial\n",
    )
    .unwrap();
    fs::create_dir_all(proj.path.join(".lake/build/lib/lean/P2M")).unwrap();
    fs::write(
        proj.path.join(".lake/build/lib/lean/P2M/Base.olean"),
        b"base-p2m-olean",
    )
    .unwrap();

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.lsp_dependency_build_mode = Some("never".to_owned());
    cfg.max_lsp_sessions = Some(4);
    cfg.ephemeral_slots_per_layer = Some(2);
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        fake_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    // Create TWO distinct workspaces ws-a and ws-b editing different leaf files with the
    // EXACT same import header (`import P2M.Base`).
    let ws_a = lean_kernel::types::WorkspaceId::parse("ws-a").unwrap();
    let ws_b = lean_kernel::types::WorkspaceId::parse("ws-b").unwrap();

    let mut files_a = std::collections::BTreeMap::new();
    files_a.insert(
        "P2M/Sol/LeafA.lean".to_owned(),
        "import P2M.Base\n\ntheorem leaf_a : True := by\n  ERROR_LINE\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws_a, Some("demo"), &files_a, &[], &[], false)
        .await
        .unwrap();

    let mut files_b = std::collections::BTreeMap::new();
    files_b.insert(
        "P2M/Sol/LeafB.lean".to_owned(),
        "import P2M.Base\n\ntheorem leaf_b : True := by\n  ERROR_LINE\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws_b, Some("demo"), &files_b, &[], &[], false)
        .await
        .unwrap();

    // 1. Check LeafA in ws-a -> routes to SharedHeaderSlot & rewrites diagnostic file path!
    let res_a = engine
        .check_workspace("ws-a", &["P2M/Sol/LeafA.lean".to_owned()], 20.0, true, 3)
        .await
        .unwrap();
    assert_eq!(res_a["route"], "shared_header_slot");
    assert_eq!(res_a["ok"], false);
    assert_eq!(res_a["diagnostics"][0]["file"], "P2M/Sol/LeafA.lean");
    assert_eq!(res_a["results"][0]["file"], "P2M/Sol/LeafA.lean");
    assert_eq!(res_a["error_goals"][0]["file"], "P2M/Sol/LeafA.lean");

    // 2. Check LeafB in ws-b (different workspace, different leaf file, SAME import header!) ->
    //    MUST route to SharedHeaderSlot, reuse the EXACT SAME warm LSP session (spawn count == 1!),
    //    send a ranged didChange preserving line 0 (`import P2M.Base`), and rewrite diagnostic `file`!
    let res_b = engine
        .check_workspace("ws-b", &["P2M/Sol/LeafB.lean".to_owned()], 20.0, true, 3)
        .await
        .unwrap();
    assert_eq!(res_b["route"], "shared_header_slot");
    assert_eq!(res_b["ok"], false);
    assert_eq!(res_b["diagnostics"][0]["file"], "P2M/Sol/LeafB.lean");
    assert_eq!(res_b["results"][0]["file"], "P2M/Sol/LeafB.lean");
    assert_eq!(res_b["error_goals"][0]["file"], "P2M/Sol/LeafB.lean");

    // Also verify `goal` in ws-b routes through the same warm SharedHeaderSlot!
    let goal_b = engine
        .goal_workspace(
            "ws-b",
            "P2M/Sol/LeafB.lean",
            lean_kernel::types::OneBasedLine::new(4).unwrap(),
            None,
            20.0,
        )
        .await
        .unwrap();
    assert_eq!(goal_b["route"], "shared_header_slot");
    assert_eq!(goal_b["file"], "P2M/Sol/LeafB.lean");

    let events: Vec<Value> = fs::read_to_string(&lsp_log)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    let init_count = events.iter().filter(|e| e["event"] == "initialize").count();
    assert_eq!(
        init_count, 1,
        "ws-a and ws-b sharing import header MUST multiplex on 1 warm LSP worker, got {init_count}: {events:?}"
    );
    assert_eq!(engine.lsp_pool.stats().await.0, 1);
    assert!(
        events.iter().any(|e| e["event"] == "didOpen"
            && e["uri"]
                .as_str()
                .unwrap_or("")
                .ends_with("P2M/__ls_slot_0.lean")),
        "SharedHeaderSlot must open virtual slot under lib_root P2M/__ls_slot_0.lean: {events:?}"
    );
    assert!(
        events.iter().any(|e| e["event"] == "didChange"
            && e["ranged"] == true
            && e["start_line"].as_u64().unwrap_or(0) >= 1),
        "ws-b check must send a ranged didChange starting AFTER the preserved import header: {events:?}"
    );

    let health_mid = engine.health().await;
    assert_eq!(health_mid["shared_header_slot_checks"], 3);
    assert_eq!(health_mid["workspace_dedicated_checks"], 0);

    // 3. As soon as ws-b imports a locally modified module in ws-b, ws-b MUST automatically
    //    route to `workspace_dedicated`!
    let mut local_b = std::collections::BTreeMap::new();
    local_b.insert(
        "P2M/LocalHelper.lean".to_owned(),
        "theorem local_helper : True := trivial\n".to_owned(),
    );
    local_b.insert(
        "P2M/Sol/LeafB.lean".to_owned(),
        "import P2M.Base\nimport P2M.LocalHelper\n\ntheorem leaf_b_ok : True := local_helper\n"
            .to_owned(),
    );
    engine
        .sync_workspace_inline(&ws_b, None, &local_b, &[], &[], false)
        .await
        .unwrap();

    let res_b_ded = engine
        .check_workspace("ws-b", &["P2M/Sol/LeafB.lean".to_owned()], 20.0, false, 3)
        .await
        .unwrap();
    assert_eq!(res_b_ded["route"], "workspace_dedicated");
    assert_eq!(res_b_ded["ok"], true);
    assert!(
        engine.lsp_pool.has_session("ws-b").await,
        "ws-b importing a workspace-local module must run on its dedicated LSP session"
    );

    // 4. Verify `work build` locally built module also triggers `workspace_dedicated` when imported!
    let b_ok = engine
        .build_workspace_blocking("ws-a", vec!["P2M.Base".to_owned()], true, Some(20.0), None)
        .await
        .unwrap();
    assert_eq!(b_ok["ok"], true);
    let res_a_after_build = engine
        .check_workspace("ws-a", &["P2M/Sol/LeafA.lean".to_owned()], 20.0, false, 3)
        .await
        .unwrap();
    assert_eq!(
        res_a_after_build["route"], "workspace_dedicated",
        "importing a module locally built via work build must route to workspace_dedicated"
    );

    let health_end = engine.health().await;
    assert_eq!(health_end["shared_header_slot_checks"], 3);
    assert_eq!(health_end["workspace_dedicated_checks"], 2);

    engine.shutdown().await;
}

#[tokio::test]
async fn redteam_p0_1_shared_slot_guards_glob_one_malformed_header_and_missing_base_olean() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());

    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);
    fs::write(
        proj.path.join("lakefile.toml"),
        r#"
name = "demo"

[[lean_lib]]
name = "SubLib"
globs = ["SubLib.+"]

[[lean_lib]]
name = "OneLib"
globs = ["OneLib"]
"#,
    )
    .unwrap();
    fs::create_dir_all(proj.path.join("SubLib")).unwrap();
    fs::create_dir_all(proj.path.join(".lake/build/lib/lean/SubLib")).unwrap();
    fs::write(
        proj.path.join("SubLib/Built.lean"),
        "def built : Nat := 1\n",
    )
    .unwrap();
    fs::write(
        proj.path.join(".lake/build/lib/lean/SubLib/Built.olean"),
        b"built-olean",
    )
    .unwrap();
    // Unbuilt local module: NO `.olean` in base layer!
    fs::write(
        proj.path.join("SubLib/Unbuilt.lean"),
        "def unbuilt : Nat := 2\n",
    )
    .unwrap();
    fs::write(proj.path.join("OneLib.lean"), "def one : Nat := 3\n").unwrap();

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.lsp_dependency_build_mode = Some("never".to_owned());
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(
        cfg,
        EngineHooks {
            memory_reader: Some(Arc::new(|| {
                (20 * 1024 * 1024 * 1024, 16 * 1024 * 1024 * 1024)
            })),
            pss_reader: None,
            axioms_runner: None,
        },
    )
    .unwrap();

    let ws = lean_kernel::types::WorkspaceId::parse("ws_p01").unwrap();
    let mut files = std::collections::BTreeMap::new();
    files.insert(
        "SubLib/OkLeaf.lean".to_owned(),
        "import SubLib.Built\ntheorem ok1 : True := trivial\n".to_owned(),
    );
    files.insert(
        "SubLib/NeedsUnbuilt.lean".to_owned(),
        "import SubLib.Unbuilt\ntheorem ok2 : True := trivial\n".to_owned(),
    );
    files.insert(
        "SubLib/MalformedHdr.lean".to_owned(),
        "import Bad..Mod\nimport SubLib.Built\ntheorem ok3 : True := trivial\n".to_owned(),
    );
    files.insert("OneLib.lean".to_owned(), "def one : Nat := 4\n".to_owned());
    engine
        .sync_workspace_inline(&ws, Some("demo"), &files, &[], &[], false)
        .await
        .unwrap();

    // 1. Submodule under `Glob.submodules` importing compiled base dep -> SharedHeaderSlot.
    let r_ok = engine
        .check_workspace("ws_p01", &["SubLib/OkLeaf.lean".to_owned()], 20.0, false, 3)
        .await
        .unwrap();
    assert_eq!(r_ok["route"], "shared_header_slot");

    // 2. Single-module `Glob.one` library -> MUST route to WorkspaceDedicated!
    let r_one = engine
        .check_workspace("ws_p01", &["OneLib.lean".to_owned()], 20.0, false, 3)
        .await
        .unwrap();
    assert_eq!(r_one["route"], "workspace_dedicated");

    // 3. Malformed import header -> MUST route to WorkspaceDedicated!
    let r_mal = engine
        .check_workspace(
            "ws_p01",
            &["SubLib/MalformedHdr.lean".to_owned()],
            20.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(r_mal["route"], "workspace_dedicated");

    // 4. Local transitive dep missing base `.olean` -> MUST route to WorkspaceDedicated!
    let r_unbuilt = engine
        .check_workspace(
            "ws_p01",
            &["SubLib/NeedsUnbuilt.lean".to_owned()],
            20.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(r_unbuilt["route"], "workspace_dedicated");

    engine.shutdown().await;
}
