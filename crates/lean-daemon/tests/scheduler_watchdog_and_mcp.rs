//! Integration tests for dynamic memory scheduler, watchdog eviction, MCP stdio JSON-RPC, and deferred busy-stale eviction.

mod common;
use common::{setup_test_project, write_fake_lake_bin, write_mock_lsp_script};
use lean_daemon::cli_client::LeanClient;
use lean_daemon::config::SandboxMode;
use lean_daemon::config::ServerConfig;
use lean_daemon::engine::EngineHooks;
use lean_daemon::engine::LeanEngine;
use serde_json::Value;
use serde_json::json;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::sync::Arc;

#[tokio::test]
async fn watchdog_sheds_memory_and_recycles_oversized_session() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.max_lsp_sessions = Some(2);
    cfg.max_session_mem_mb = Some(100); // 100 MiB cap
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);

    let fake_pss = Arc::new(std::sync::atomic::AtomicU64::new(10 * 1024 * 1024));
    let pss_clone = Arc::clone(&fake_pss);
    let engine = LeanEngine::new(
        cfg,
        EngineHooks {
            memory_reader: Some(Arc::new(|| (16u64 << 30, 8u64 << 30))),
            pss_reader: Some(Arc::new(move |_| {
                pss_clone.load(std::sync::atomic::Ordering::Acquire)
            })),
            axioms_runner: None,
        },
    )
    .unwrap();

    let res = engine
        .check_ephemeral(
            "demo",
            "theorem t : True := trivial\n",
            "Scratch.lean",
            30.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(res["ok"], true);
    assert_eq!(engine.lsp_pool.stats().await.0, 1);

    // Push reported session PSS over 100 MiB cap -> watchdog MUST evict it!
    fake_pss.store(200 * 1024 * 1024, std::sync::atomic::Ordering::Release);
    engine.run_watchdog_tick().await;
    assert_eq!(engine.lsp_pool.stats().await.0, 0);

    engine.shutdown().await;
}

#[tokio::test]
async fn phase1b_dynamic_resource_scheduler_pool_secondary_didclose_and_full_cpu_builds() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    fs::create_dir_all(tc_dir.join("bin")).unwrap();
    let lake_bin = tc_dir.join("bin/lake");
    fs::write(
        &lake_bin,
        "#!/bin/sh\nif [ \"$1\" = \"--old\" ]; then shift; fi\nif [ \"$1\" = \"build\" ]; then\n  echo \"BUILD_OK LEAN_NUM_THREADS=$LEAN_NUM_THREADS $*\"\n  exit 0\nfi\nexit 0\n",
    )
    .unwrap();
    fs::set_permissions(&lake_bin, fs::Permissions::from_mode(0o755)).unwrap();

    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);

    let gib: u64 = 1024 * 1024 * 1024;
    let mock_avail = Arc::new(std::sync::atomic::AtomicU64::new(16 * gib));
    let avail_reader = Arc::clone(&mock_avail);

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.max_lsp_sessions = None; // Zero-knob dynamic ResourceScheduler mode!
    cfg.build_slots = None; // Zero-knob dynamic RAM-gated build mode!
    cfg.effective_cpus_override = Some(8);
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);

    let engine = LeanEngine::new(
        cfg,
        EngineHooks {
            memory_reader: Some(Arc::new(move || {
                (
                    20 * gib,
                    avail_reader.load(std::sync::atomic::Ordering::Acquire),
                )
            })),
            // Report 0 so ResourceScheduler uses its 2 GiB FileWorker prior cleanly.
            pss_reader: Some(Arc::new(|_| 0)),
            axioms_runner: None,
        },
    )
    .unwrap();

    // 1. /v1/health exposes dynamic sizing telemetry and full-CPU solo build threads (>= 6 on 8 CPUs).
    let h = engine.health().await;
    assert_eq!(h["pool_sizing_mode"], "dynamic");
    assert!(
        h["max_lsp_sessions"].is_null(),
        "dynamic mode must not report unused static max_lsp_sessions as an active cap: {h}"
    );
    assert!(h["lsp_max_sessions"].is_null());
    assert_eq!(h["loaded_file_workers"], 0);
    assert_eq!(h["idle_watchdogs"], 0);
    assert!(
        h["build_lean_threads"].as_u64().unwrap_or(0) >= 6,
        "solo build on 8 CPUs must get >= 6 threads, got: {h}"
    );
    assert!(h["safety_floor_gb"].as_f64().unwrap_or(0.0) >= 1.25);
    assert!(h["warnings"].is_array());

    // 2. While mock avail is ample (16 GiB), opening 4 workspaces with workspace-local
    //    dependencies (so each requires a WorkspaceDedicated session) MUST NEVER evict warm sessions!
    for idx in 1..=4usize {
        let ws = lean_kernel::types::WorkspaceId::parse(&format!("ws_dyn_{idx}")).unwrap();
        let mut files = std::collections::BTreeMap::new();
        files.insert(
            "LocalDep.lean".to_owned(),
            format!("def localDep_{idx} : Nat := {idx}\n"),
        );
        files.insert(
            "File1.lean".to_owned(),
            format!("import LocalDep\ntheorem f1_{idx} : True := trivial\n"),
        );
        files.insert(
            "File2.lean".to_owned(),
            format!("import LocalDep\ntheorem f2_{idx} : True := trivial\n"),
        );
        engine
            .sync_workspace_inline(&ws, Some("demo"), &files, &[], &[], false)
            .await
            .unwrap();
    }

    // In ws_dyn_1: open File1.lean (primary) then File2.lean (File2 becomes primary, File1 becomes secondary!).
    engine
        .check_workspace("ws_dyn_1", &["File1.lean".to_owned()], 20.0, false, 3)
        .await
        .unwrap();
    engine
        .check_workspace("ws_dyn_1", &["File2.lean".to_owned()], 20.0, false, 3)
        .await
        .unwrap();
    for idx in 2..=4usize {
        engine
            .check_workspace(
                &format!("ws_dyn_{idx}"),
                &["File1.lean".to_owned()],
                20.0,
                false,
                3,
            )
            .await
            .unwrap();
    }
    assert_eq!(
        engine.lsp_pool.stats().await.0,
        4,
        "dynamic pool must NOT evict warm sessions while avail RAM (16 GiB) is ample"
    );

    // 3. Drop mock avail to 2.0 GiB (< required 2.0 GiB + floor ~1.28 GiB = 3.28 GiB).
    //    Spawning ws_dyn_5 MUST close ws_dyn_1's secondary doc (File1.lean) first while keeping
    //    ws_dyn_1's Watchdog alive AND ws_dyn_1's primary doc (File2.lean) open!
    mock_avail.store(2 * gib, std::sync::atomic::Ordering::Release);
    let ws5 = lean_kernel::types::WorkspaceId::parse("ws_dyn_5").unwrap();
    let mut f5 = std::collections::BTreeMap::new();
    f5.insert(
        "LocalDep.lean".to_owned(),
        "def localDep_5 : Nat := 5\n".to_owned(),
    );
    f5.insert(
        "File5.lean".to_owned(),
        "import LocalDep\ntheorem f5 : True := trivial\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws5, Some("demo"), &f5, &[], &[], false)
        .await
        .unwrap();
    let ck5 = engine
        .check_workspace("ws_dyn_5", &["File5.lean".to_owned()], 20.0, false, 3)
        .await
        .unwrap();
    assert_eq!(ck5["ok"], true);

    assert!(
        engine.lsp_pool.has_session("ws_dyn_1").await,
        "ws_dyn_1 Watchdog must remain warm when secondary doc didClose satisfies memory deficit"
    );
    let ws1_open = engine.lsp_pool.open_doc_relpaths("ws_dyn_1").await;
    assert!(
        !ws1_open.contains(&"File1.lean".to_owned()),
        "secondary doc File1.lean in ws_dyn_1 must be closed first under memory pressure: {ws1_open:?}"
    );
    assert!(
        ws1_open.contains(&"File2.lean".to_owned()),
        "primary doc File2.lean in ws_dyn_1 must stay open when closing secondary doc suffices: {ws1_open:?}"
    );

    // 4. Solo build on 8-CPU host gets >= 6 threads (8 when 0 LSP workers are busy) via LEAN_NUM_THREADS!
    mock_avail.store(16 * gib, std::sync::atomic::Ordering::Release);
    let build_res = engine
        .build_workspace_blocking(
            "ws_dyn_1",
            vec!["BaseMod".to_owned()],
            true,
            Some(20.0),
            None,
        )
        .await
        .unwrap();
    assert_eq!(build_res["ok"], true);
    let threads = build_res["lean_threads"].as_u64().unwrap_or(0);
    assert!(
        threads >= 6,
        "solo build on 8-CPU host must receive >= 6 LEAN_NUM_THREADS, got {threads}: {build_res}"
    );
    assert!(
        build_res["log"]
            .as_str()
            .unwrap_or("")
            .contains(&format!("LEAN_NUM_THREADS={threads}")),
        "lake build subprocess must receive dynamic LEAN_NUM_THREADS={threads}: {}",
        build_res["log"]
    );

    engine.shutdown().await;
}

#[tokio::test]
async fn phase1b_mcp_stdio_jsonrpc_and_auto_sync_against_live_daemon() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    // Launch a real Unix-socket daemon.
    let sock_path = tmp.path().join("mcp_daemon.sock");
    let eng_srv = Arc::clone(&engine);
    let sock_srv = sock_path.clone();
    let srv_task = tokio::spawn(async move {
        lean_daemon::http_api::serve_http(eng_srv, None, None, Some(sock_srv), None).await
    });
    for _ in 0..40 {
        if sock_path.exists() {
            break;
        }
        tokio::time::sleep(std::time::Duration::from_millis(25)).await;
    }
    assert!(sock_path.exists(), "daemon Unix socket must bind");

    // Prepare local working dir with a Lean file.
    let local_dir = tmp.path().join("agent_repo");
    fs::create_dir_all(&local_dir).unwrap();
    fs::write(
        local_dir.join("LocalDemo.lean"),
        "theorem local_ok : True := trivial\n",
    )
    .unwrap();

    let client = LeanClient::new("http://127.0.0.1:0", Some(sock_path.clone()), None).unwrap();
    let mcp = lean_daemon::mcp_stdio::McpServer::new(
        client.clone(),
        "demo".to_owned(),
        "ws_mcp".to_owned(),
        local_dir.clone(),
    );

    let (mut client_write, server_read) = tokio::io::duplex(64 * 1024);
    let (server_write, client_read) = tokio::io::duplex(64 * 1024);
    let mcp_task = tokio::spawn(async move {
        mcp.serve_io(tokio::io::BufReader::new(server_read), server_write)
            .await
    });

    let mut reader = tokio::io::BufReader::new(client_read);
    use tokio::io::{AsyncBufReadExt, AsyncWriteExt};

    async fn rpc(
        w: &mut tokio::io::DuplexStream,
        r: &mut tokio::io::BufReader<tokio::io::DuplexStream>,
        req: Value,
    ) -> Value {
        let mut line = serde_json::to_string(&req).unwrap();
        line.push('\n');
        w.write_all(line.as_bytes()).await.unwrap();
        w.flush().await.unwrap();
        let mut resp_line = String::new();
        r.read_line(&mut resp_line).await.unwrap();
        serde_json::from_str(&resp_line).unwrap()
    }

    // 1. initialize + notifications/initialized + ping
    let init_resp = rpc(
        &mut client_write,
        &mut reader,
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "protocolVersion": "2024-11-05", "clientInfo": { "name": "test" } }
        }),
    )
    .await;
    assert_eq!(init_resp["id"], 1);
    assert_eq!(init_resp["result"]["protocolVersion"], "2024-11-05");
    assert_eq!(init_resp["result"]["serverInfo"]["name"], "lean-server");

    // Notification (no `id`) must produce no reply.
    client_write
        .write_all(
            b"{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\",\"params\":{}}\n",
        )
        .await
        .unwrap();
    client_write.flush().await.unwrap();

    let ping_resp = rpc(
        &mut client_write,
        &mut reader,
        json!({ "jsonrpc": "2.0", "id": 2, "method": "ping" }),
    )
    .await;
    assert_eq!(ping_resp["id"], 2);
    assert_eq!(ping_resp["result"], json!({}));

    // 2. tools/list must expose all 8 native tools.
    let list_resp = rpc(
        &mut client_write,
        &mut reader,
        json!({ "jsonrpc": "2.0", "id": 3, "method": "tools/list" }),
    )
    .await;
    let tool_names: Vec<&str> = list_resp["result"]["tools"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|t| t["name"].as_str())
        .collect();
    for expected in [
        "lean_diagnostic_messages",
        "lean_goal",
        "lean_hover_info",
        "lean_definition",
        "lean_build",
        "lean_promote",
        "lean_rebase",
        "lean_axioms",
    ] {
        assert!(
            tool_names.contains(&expected),
            "tools/list missing {expected}: {tool_names:?}"
        );
    }

    // 3. tools/call lean_diagnostic_messages auto-syncs LocalDemo.lean and succeeds!
    let diag_ok = rpc(
        &mut client_write,
        &mut reader,
        json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "lean_diagnostic_messages",
                "arguments": { "file_path": "LocalDemo.lean" }
            }
        }),
    )
    .await;
    assert_eq!(diag_ok["result"]["isError"], false);
    let diag_ok_payload: Value =
        serde_json::from_str(diag_ok["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
    assert_eq!(diag_ok_payload["ok"], true);

    // 4. Local edit on disk is picked up automatically by lean_diagnostic_messages (with error_goals!).
    fs::write(local_dir.join("LocalDemo.lean"), "ERROR_LINE\n").unwrap();
    let diag_err = rpc(
        &mut client_write,
        &mut reader,
        json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {
                "name": "lean_diagnostic_messages",
                "arguments": { "file_path": "LocalDemo.lean" }
            }
        }),
    )
    .await;
    assert_eq!(diag_err["result"]["isError"], false);
    let diag_err_payload: Value =
        serde_json::from_str(diag_err["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
    assert_eq!(diag_err_payload["ok"], false);
    assert!(diag_err_payload["error_count"].as_u64().unwrap() >= 1);
    assert!(diag_err_payload["error_goals"].is_array());

    // 5. lean_goal, lean_build, lean_promote, lean_axioms round-trip cleanly.
    let goal_resp = rpc(
        &mut client_write,
        &mut reader,
        json!({
            "jsonrpc": "2.0",
            "id": 6,
            "method": "tools/call",
            "params": {
                "name": "lean_goal",
                "arguments": { "file_path": "LocalDemo.lean", "line": 1, "column": 1 }
            }
        }),
    )
    .await;
    assert_eq!(goal_resp["result"]["isError"], false);

    let build_resp = rpc(
        &mut client_write,
        &mut reader,
        json!({
            "jsonrpc": "2.0",
            "id": 7,
            "method": "tools/call",
            "params": {
                "name": "lean_build",
                "arguments": { "targets": ["BaseMod"] }
            }
        }),
    )
    .await;
    assert_eq!(build_resp["result"]["isError"], false);
    let build_payload: Value =
        serde_json::from_str(build_resp["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
    assert_eq!(build_payload["ok"], true);

    let promote_resp = rpc(
        &mut client_write,
        &mut reader,
        json!({
            "jsonrpc": "2.0",
            "id": 8,
            "method": "tools/call",
            "params": {
                "name": "lean_promote",
                "arguments": { "name": "mcp_snap_1" }
            }
        }),
    )
    .await;
    assert_eq!(promote_resp["result"]["isError"], false);
    let promote_payload: Value = serde_json::from_str(
        promote_resp["result"]["content"][0]["text"]
            .as_str()
            .unwrap(),
    )
    .unwrap();
    assert_eq!(promote_payload["layer"]["name"], "mcp_snap_1");

    let axioms_resp = rpc(
        &mut client_write,
        &mut reader,
        json!({
            "jsonrpc": "2.0",
            "id": 9,
            "method": "tools/call",
            "params": {
                "name": "lean_axioms",
                "arguments": { "module": "Demo", "declarations": ["Demo.thm"] }
            }
        }),
    )
    .await;
    assert_eq!(axioms_resp["result"]["isError"], false);
    let axioms_payload: Value = serde_json::from_str(
        axioms_resp["result"]["content"][0]["text"]
            .as_str()
            .unwrap(),
    )
    .unwrap();
    assert_eq!(axioms_payload["ok"], true);

    // Close MCP stdin -> serve_io exits cleanly.
    drop(client_write);
    mcp_task.await.unwrap().unwrap();

    // Verify CLI `--sync-local` helper (`LeanClient::sync_local_files_in_dir`) works end-to-end.
    let local_sync_file = tmp.path().join("SyncLocalTest.lean");
    fs::write(
        &local_sync_file,
        "theorem sync_local_ok : True := trivial\n",
    )
    .unwrap();
    let synced_n = client
        .sync_local_files_in_dir(
            "ws_mcp",
            None,
            Some(tmp.path()),
            &["SyncLocalTest.lean".to_owned()],
        )
        .await
        .unwrap();
    assert_eq!(synced_n, 1);
    let ck_synced = client
        .post(
            "/v1/workspaces/ws_mcp/check",
            &json!({ "files": ["SyncLocalTest.lean"], "timeout_s": 20.0 }),
        )
        .await
        .unwrap();
    assert_eq!(ck_synced["ok"], true);

    let _ = client.post("/v1/admin/shutdown", &json!({})).await;
    srv_task.await.unwrap().unwrap();
}

#[tokio::test]
async fn redteam_p0_4_concurrent_t0_acquire_serialized_and_fallback_pss_updates_ewma() {
    use lean_daemon::lsp_proc::{LeanLspSession, LspSessionConfig};
    use lean_daemon::pool::{LspPool, SessionSpawner};
    use lean_daemon::projects::build_mount_plan;
    use lean_daemon::sandbox::Sandbox;
    use lean_kernel::mount::DirRole;
    use lean_kernel::scheduler::{GIB, MIB, ResourceScheduler};
    use lean_kernel::types::{RelPath, SessionGen};
    use std::sync::atomic::{AtomicUsize, Ordering};

    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);
    let ws_dir = tmp.path().join("ws_p04");
    fs::create_dir_all(&ws_dir).unwrap();
    fs::write(
        ws_dir.join("BaseMod.lean"),
        "theorem base_ok : True := trivial\n",
    )
    .unwrap();

    // 4 GiB available on 16 GiB host: safety floor = 1.28 GiB, prior = 2.0 GiB.
    // Only 1 cold worker fits simultaneously (2nd requires 2 + 2 + 1.28 = 5.28 GiB > 4 GiB)!
    let scheduler = Arc::new(std::sync::Mutex::new(ResourceScheduler::new(16 * GIB)));
    let sb = Sandbox::detect(SandboxMode::Direct, None, vec![]).unwrap();
    let argv = vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ];

    let spawn_calls = Arc::new(AtomicUsize::new(0));
    let spawn_calls_c = Arc::clone(&spawn_calls);
    let proj_c = proj.clone();
    let ws_dir_c = ws_dir.clone();
    let spawner: SessionSpawner = Arc::new(move |_key: &str, session_gen: SessionGen| {
        spawn_calls_c.fetch_add(1, Ordering::AcqRel);
        let plan = build_mount_plan(&proj_c, &ws_dir_c, DirRole::WritableWorkspace, None, &[])?;
        Ok(Arc::new(LeanLspSession::new(LspSessionConfig {
            session_gen,
            project_name: "demo".to_owned(),
            workspace_dir: ws_dir_c.clone(),
            toolchain_dir: proj_c.toolchain_dir.clone(),
            mount_plan: plan,
            sandbox: sb.clone(),
            lean_threads: 1,
            max_open_files: 4,
            init_timeout: std::time::Duration::from_secs(10),
            max_memory_mb: None,
            max_heartbeats: None,
            dependency_build_mode: "never".to_owned(),
            shims_dir: None,
            server_argv: Some(argv.clone()),
            on_close: None,
        })))
    });

    // Report 1.0 GiB PSS from fallback pss_reader so EWMA learns downward from 2.0 GiB prior!
    let pool = Arc::new(LspPool::new_with_scheduler(
        8,
        spawner,
        Some(Arc::new(|_| 1024 * MIB)),
        Arc::new(|| (16 * GIB, 4 * GIB)),
        Arc::clone(&scheduler),
        true,
    ));

    // Fire 4 concurrent `T = 0` cold `acquire_for_target` calls with short timeout (350ms).
    // Admission lock MUST serialize them so ONLY 1 spawns while the other 3 wait and time out
    // (zero thundering-herd OOM!).
    let mut handles = Vec::new();
    for i in 0..4usize {
        let p = Arc::clone(&pool);
        handles.push(tokio::spawn(async move {
            let lease = p
                .acquire_for_target(
                    &format!("ws_herd_{i}"),
                    Some("demo"),
                    Some("BaseMod.lean"),
                    std::time::Duration::from_millis(350),
                )
                .await?;
            // Hold the lease long enough that concurrent waiters observe `spawning_count == 1`.
            tokio::time::sleep(std::time::Duration::from_millis(450)).await;
            let rel = RelPath::parse("BaseMod.lean").unwrap();
            let _ = lease
                .session()
                .check(&rel, std::time::Duration::from_secs(5), false, 0)
                .await;
            lease.release().await;
            Ok::<(), lean_kernel::types::ApiError>(())
        }));
    }
    let mut ok_n = 0usize;
    let mut busy_n = 0usize;
    for h in handles {
        match h.await.unwrap() {
            Ok(()) => ok_n += 1,
            Err(e) if e.code == "lsp_pool_busy" => busy_n += 1,
            Err(e) => panic!("unexpected error: {e}"),
        }
    }
    assert_eq!(
        ok_n, 1,
        "only 1 of 4 T=0 concurrent cold spawns should admit"
    );
    assert_eq!(busy_n, 3, "remaining 3 should be serialized and wait");
    assert_eq!(spawn_calls.load(Ordering::Acquire), 1);

    // Collect scheduler metrics -> fallback_doc_pss (1024 MiB >= 64 MiB) MUST update EWMA!
    let prior = scheduler.lock().unwrap().est_worker_pss("demo", ".");
    assert_eq!(prior, 2 * GIB);
    let _ = pool.collect_scheduler_metrics().await;
    let updated = scheduler.lock().unwrap().est_worker_pss("demo", ".");
    assert!(
        updated < prior,
        "fallback_doc_pss (1 GiB) must update EWMA below 2 GiB prior, got {updated}"
    );

    pool.evict_all().await;
}

#[tokio::test]
async fn redteam_p1_3_watchdog_sweep_preserves_last_used_and_lru_order() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.max_lsp_sessions = Some(4);
    cfg.file_idle_ttl_s = 60.0;
    cfg.lsp_idle_ttl_s = 120.0;
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    for name in ["ws_lru_a", "ws_lru_b"] {
        let ws = lean_kernel::types::WorkspaceId::parse(name).unwrap();
        let mut f = std::collections::BTreeMap::new();
        f.insert(
            "Local.lean".to_owned(),
            "theorem t : True := trivial\n".to_owned(),
        );
        engine
            .sync_workspace_inline(&ws, Some("demo"), &f, &[], &[], false)
            .await
            .unwrap();
        engine
            .check_workspace(name, &["Local.lean".to_owned()], 20.0, false, 3)
            .await
            .unwrap();
        tokio::time::sleep(std::time::Duration::from_millis(20)).await;
    }

    let before_a = engine
        .lsp_pool
        .entry_lru_snapshot("ws_lru_a")
        .await
        .unwrap();
    let before_b = engine
        .lsp_pool
        .entry_lru_snapshot("ws_lru_b")
        .await
        .unwrap();
    assert!(before_a.1 < before_b.1);

    // Wait briefly and run watchdog ticks (both non-expiring and expiring file sweeps):
    tokio::time::sleep(std::time::Duration::from_millis(30)).await;
    engine.run_watchdog_tick().await;
    let after_tick_a = engine
        .lsp_pool
        .entry_lru_snapshot("ws_lru_a")
        .await
        .unwrap();
    let after_tick_b = engine
        .lsp_pool
        .entry_lru_snapshot("ws_lru_b")
        .await
        .unwrap();
    assert_eq!(
        after_tick_a, before_a,
        "watchdog tick must NOT reset ws_lru_a last_used_ms/lru_seq"
    );
    assert_eq!(
        after_tick_b, before_b,
        "watchdog tick must NOT reset ws_lru_b last_used_ms/lru_seq"
    );

    // Even when `close_idle_files_older_than(0)` actually closes open files on idle sessions,
    // `last_used_ms` and `lru_seq` MUST remain intact!
    let closed = engine.lsp_pool.close_idle_files_older_than(0).await;
    assert_eq!(closed, 2);
    let after_close_a = engine
        .lsp_pool
        .entry_lru_snapshot("ws_lru_a")
        .await
        .unwrap();
    let after_close_b = engine
        .lsp_pool
        .entry_lru_snapshot("ws_lru_b")
        .await
        .unwrap();
    assert_eq!(after_close_a, before_a);
    assert_eq!(after_close_b, before_b);

    engine.shutdown().await;
}

#[tokio::test]
async fn redteam_p1_5_and_p2_3_mcp_symlink_reject_deleted_files_and_strict_jsonrpc() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    let sock_path = tmp.path().join("mcp_hardened.sock");
    let eng_srv = Arc::clone(&engine);
    let sock_srv = sock_path.clone();
    let srv_task = tokio::spawn(async move {
        lean_daemon::http_api::serve_http(eng_srv, None, None, Some(sock_srv), None).await
    });
    for _ in 0..40 {
        if sock_path.exists() {
            break;
        }
        tokio::time::sleep(std::time::Duration::from_millis(25)).await;
    }

    let local_dir = tmp.path().join("mcp_local");
    fs::create_dir_all(&local_dir).unwrap();
    let outside_secret = tmp.path().join("secret_outside.lean");
    fs::write(&outside_secret, "theorem secret : True := trivial\n").unwrap();
    std::os::unix::fs::symlink(&outside_secret, local_dir.join("Escape.lean")).unwrap();
    fs::write(
        local_dir.join("EphemeralMod.lean"),
        "def ephemeral_val : Nat := 1\n",
    )
    .unwrap();
    fs::write(local_dir.join("KeepMod.lean"), "def keep_val : Nat := 2\n").unwrap();

    let client = LeanClient::new("http://127.0.0.1:0", Some(sock_path.clone()), None).unwrap();

    // 1. `--sync-local` MUST reject symlink escape!
    let cli_err = client
        .sync_local_files_in_dir(
            "ws_mcp_h",
            Some("demo"),
            Some(&local_dir),
            &["Escape.lean".to_owned()],
        )
        .await
        .unwrap_err();
    assert_eq!(cli_err.code, "symlink_escape");

    let mut mcp = lean_daemon::mcp_stdio::McpServer::new(
        client.clone(),
        "demo".to_owned(),
        "ws_mcp_h".to_owned(),
        local_dir.clone(),
    );

    // 2. Strict JSON-RPC 2.0 validation:
    // Non-object -> -32600
    let r_arr = mcp.handle_message(&json!([1, 2])).await.unwrap();
    assert_eq!(r_arr["error"]["code"], -32600);
    // Incoming response object (result/error without method) -> ignored (None)!
    assert!(
        mcp.handle_message(&json!({"jsonrpc": "2.0", "id": 1, "result": {}}))
            .await
            .is_none()
    );
    // Wrong jsonrpc version -> -32600
    let r_ver = mcp
        .handle_message(&json!({"jsonrpc": "1.0", "id": 1, "method": "ping"}))
        .await
        .unwrap();
    assert_eq!(r_ver["error"]["code"], -32600);
    // Invalid id type (bool / object) -> -32600
    let r_id = mcp
        .handle_message(&json!({"jsonrpc": "2.0", "id": true, "method": "ping"}))
        .await
        .unwrap();
    assert_eq!(r_id["error"]["code"], -32600);
    // Missing/non-string method -> -32600
    let r_meth = mcp
        .handle_message(&json!({"jsonrpc": "2.0", "id": 1, "method": 42}))
        .await
        .unwrap();
    assert_eq!(r_meth["error"]["code"], -32600);
    // Non-object params -> -32602
    let r_params = mcp
        .handle_message(&json!({"jsonrpc": "2.0", "id": 1, "method": "ping", "params": [1, 2]}))
        .await
        .unwrap();
    assert_eq!(r_params["error"]["code"], -32602);
    // Protocol version negotiation: supports 2025-06-18 and falls back to 2025-06-18 for unknown!
    let r_init_new = mcp
        .handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "protocolVersion": "2025-06-18" }
        }))
        .await
        .unwrap();
    assert_eq!(r_init_new["result"]["protocolVersion"], "2025-06-18");
    let r_init_fb = mcp
        .handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "initialize",
            "params": { "protocolVersion": "1999-01-01" }
        }))
        .await
        .unwrap();
    assert_eq!(r_init_fb["result"]["protocolVersion"], "2025-06-18");

    // 3. MCP tool call on symlink escaping `--dir` MUST fail with `symlink_escape`!
    let r_esc = mcp
        .handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "lean_diagnostic_messages",
                "arguments": { "file_path": "Escape.lean" }
            }
        }))
        .await
        .unwrap();
    assert_eq!(r_esc["result"]["isError"], true);
    assert!(
        r_esc["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("symlink_escape")
    );

    // 4. Sync EphemeralMod.lean + KeepMod.lean, then delete EphemeralMod.lean locally and invoke
    //    `lean_build` -> deletion MUST propagate via `deleted_files` to workspace on daemon!
    let r_sync1 = mcp
        .handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "lean_diagnostic_messages",
                "arguments": { "file_path": "EphemeralMod.lean" }
            }
        }))
        .await
        .unwrap();
    assert_eq!(r_sync1["result"]["isError"], false);
    let ws_path = engine
        .workspace_manager
        .get("ws_mcp_h")
        .unwrap()
        .path
        .clone();
    assert!(ws_path.join("EphemeralMod.lean").is_file());

    fs::remove_file(local_dir.join("EphemeralMod.lean")).unwrap();
    let r_build = mcp
        .handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {
                "name": "lean_build",
                "arguments": { "targets": ["KeepMod"] }
            }
        }))
        .await
        .unwrap();
    assert_eq!(r_build["result"]["isError"], false);
    assert!(
        !ws_path.join("EphemeralMod.lean").exists(),
        "deleting previously synced local file must propagate via deleted_files to workspace"
    );

    let _ = client.post("/v1/admin/shutdown", &json!({})).await;
    srv_task.await.unwrap().unwrap();
}

#[tokio::test]
async fn redteam_p1_6_cold_lsp_startup_window_captures_pending_watched_invalidations() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);

    // Slow-initializing mock LSP that sleeps 300ms during `initialize` and logs every method.
    let log_file = tmp.path().join("slow_init_lsp.jsonl");
    let slow_lsp = tmp.path().join("slow_init_lsp.py");
    fs::write(
        &slow_lsp,
        format!(
            r#"#!/usr/bin/env python3
import json, sys, time
LOG = {log_path:?}
def log(m):
    with open(LOG, "a", encoding="utf-8") as f:
        f.write(json.dumps(m) + "\n")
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
    m = msg.get("method")
    log({{"method": m}})
    if m == "initialize":
        time.sleep(0.3)
        send({{"jsonrpc": "2.0", "id": msg["id"], "result": {{"capabilities": {{}}}}}})
    elif m == "shutdown":
        send({{"jsonrpc": "2.0", "id": msg["id"], "result": None}})
    elif m == "exit":
        break
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        send({{"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {{"uri": uri, "version": 1, "diagnostics": []}}}})
        send({{"jsonrpc": "2.0", "id": msg["id"], "result": {{}}}})
    elif msg.get("id") is not None:
        send({{"jsonrpc": "2.0", "id": msg["id"], "result": None}})
"#,
            log_path = log_file.to_string_lossy(),
        ),
    )
    .unwrap();
    fs::set_permissions(&slow_lsp, fs::Permissions::from_mode(0o755)).unwrap();

    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);
    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        slow_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    let ws = lean_kernel::types::WorkspaceId::parse("ws_p16").unwrap();
    let mut f = std::collections::BTreeMap::new();
    f.insert(
        "A.lean".to_owned(),
        "theorem a : True := trivial\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws, Some("demo"), &f, &[], &[], false)
        .await
        .unwrap();

    // Start cold workspace check (which blocks inside `spawned.start()` for ~300ms).
    let eng_c = Arc::clone(&engine);
    let chk_task = tokio::spawn(async move {
        eng_c
            .check_workspace("ws_p16", &["A.lean".to_owned()], 20.0, false, 3)
            .await
    });

    // Wait 60ms so `finish_acquire` has inserted `spawned` into `guard.sessions` and is awaiting `start()`.
    tokio::time::sleep(std::time::Duration::from_millis(60)).await;
    let notified = engine
        .lsp_pool
        .notify_if_warm_timeout(
            "ws_p16",
            &[(
                lean_kernel::types::RelPath::parse("A.lean").unwrap(),
                lean_daemon::lsp_proc::WATCHED_FILE_CHANGED,
            )],
            false,
            std::time::Duration::from_millis(30),
        )
        .await;
    assert!(
        notified,
        "P1-6: notify_if_warm during cold startup window must capture event in pending_watched (not return false)"
    );

    let res = chk_task.await.unwrap().unwrap();
    assert_eq!(res["ok"], true);

    let log_str = fs::read_to_string(&log_file).unwrap();
    assert!(
        log_str.contains("workspace/didChangeWatchedFiles"),
        "queued pending_watched event from cold startup window must be drained before open:\n{log_str}"
    );

    engine.shutdown().await;
}

#[tokio::test]
async fn dynamic_health_breakdown_deferred_busy_stale_eviction_and_check_gate_timeout_isolation() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.max_lsp_sessions = None; // dynamic mode
    cfg.max_concurrent_checks = Some(1); // force CheckGate queuing across 2 concurrent checks!
    cfg.ephemeral_slots_per_layer = Some(4);
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);
    let gib: u64 = 1024 * 1024 * 1024;
    let engine = LeanEngine::new(
        cfg,
        EngineHooks {
            memory_reader: Some(Arc::new(move || (20 * gib, 16 * gib))),
            pss_reader: Some(Arc::new(|_| 0)),
            axioms_runner: None,
        },
    )
    .unwrap();

    // 1. Dynamic /v1/health distinguishes loaded_file_workers vs 0-doc idle_watchdogs.
    let h0 = engine.health().await;
    assert_eq!(h0["pool_sizing_mode"], "dynamic");
    assert!(h0["max_lsp_sessions"].is_null());
    assert_eq!(h0["loaded_file_workers"], 0);
    assert_eq!(h0["idle_watchdogs"], 0);

    let r1 = engine
        .check_ephemeral(
            "demo",
            "theorem t1 : True := trivial\n",
            "T1.lean",
            10.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(r1["ok"], true);
    let h1 = engine.health().await;
    assert_eq!(h1["warm_lsp_sessions"], 1);
    assert_eq!(h1["loaded_file_workers"], 1);
    assert_eq!(h1["idle_watchdogs"], 0);

    // Closing all idle docs leaves 1 live 0-doc watchdog (`loaded_file_workers=0, idle_watchdogs=1`).
    assert_eq!(engine.lsp_pool.close_all_idle_files().await, 1);
    let h2 = engine.health().await;
    assert_eq!(h2["warm_lsp_sessions"], 1);
    assert_eq!(h2["loaded_file_workers"], 0);
    assert_eq!(h2["idle_watchdogs"], 1);

    // 2. CheckGate queue wait isolation: with CheckGate(1), two concurrent checks each taking
    //    ~450ms with per-check timeout=0.75s MUST BOTH SUCCEED (wave 2 gets its full 0.75s
    //    execution budget after CheckGate admission instead of timing out at ~0.75s total!).
    let eng_a = Arc::clone(&engine);
    let eng_b = Arc::clone(&engine);
    let (res_a, res_b) = tokio::join!(
        eng_a.check_ephemeral(
            "demo",
            "-- SLEEP_MS=450\ntheorem slow_a : True := trivial\n",
            "SlowA.lean",
            0.75,
            false,
            3,
        ),
        eng_b.check_ephemeral(
            "demo",
            "-- SLEEP_MS=450\ntheorem slow_b : True := trivial\n",
            "SlowB.lean",
            0.75,
            false,
            3,
        ),
    );
    assert_eq!(res_a.unwrap()["ok"], true);
    assert_eq!(res_b.unwrap()["ok"], true);

    // 3. Deferred eviction of a busy stale-layer slot: calling `evict_stale_layer_slots`
    //    while a slot is actively executing marks `needs_recycle` without aborting the check,
    //    and releasing the lease immediately closes & removes the stale session!
    let eng_c = Arc::clone(&engine);
    let slow_task = tokio::spawn(async move {
        eng_c
            .check_ephemeral(
                "demo",
                "-- SLEEP_MS=600\ntheorem slow_c : True := trivial\n",
                "SlowC.lean",
                10.0,
                false,
                3,
            )
            .await
    });
    for _ in 0..40 {
        if engine.lsp_pool.stats().await.1 >= 1 {
            break;
        }
        tokio::time::sleep(std::time::Duration::from_millis(20)).await;
    }
    assert!(
        engine.lsp_pool.stats().await.1 >= 1,
        "expected an active busy session during slow_c"
    );
    let ev_cnt = engine
        .ephemeral_manager
        .evict_stale_layer_slots("demo", &[], true, &engine.lsp_pool)
        .await;
    let res_c = slow_task.await.unwrap().unwrap();
    assert_eq!(res_c["ok"], true);
    let h_after = engine.health().await;
    assert_eq!(
        engine.lsp_pool.stats().await.0,
        0,
        "busy stale-layer slot marked needs_recycle must be evicted immediately on lease release (ev_cnt={ev_cnt}, health={h_after})"
    );

    engine.shutdown().await;
}
