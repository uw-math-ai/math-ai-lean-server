//! Integration tests for workspace builds, cancellation, selective rebase invalidation, and forward-dep artifact preservation.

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
use serde_json::json;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::sync::Arc;
use tokio::sync::watch;

#[tokio::test]
async fn p1_5_blocking_build_timeout_covers_queue_and_preserves_warm_lsp_pid() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    fs::create_dir_all(tc_dir.join("bin")).unwrap();
    let slow_lake = tc_dir.join("bin/lake");
    fs::write(
        &slow_lake,
        "#!/bin/sh\nif [ \"$1\" = \"--old\" ]; then shift; fi\nif [ \"$1\" = \"build\" ]; then\n  if [ \"$3\" = \"SlowTarget\" ]; then\n    sleep 5\n  fi\n  echo \"built $*\"\n  exit 0\nfi\nexit 0\n",
    )
    .unwrap();
    fs::set_permissions(&slow_lake, fs::Permissions::from_mode(0o755)).unwrap();

    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);
    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.max_lsp_sessions = Some(2);
    cfg.build_slots = Some(1);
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
    let ws_id = lean_kernel::types::WorkspaceId::parse("ws_build").unwrap();
    let mut files = std::collections::BTreeMap::new();
    files.insert(
        "A.lean".to_owned(),
        "theorem a : True := trivial\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws_id, Some("demo"), &files, &[], &[], false)
        .await
        .unwrap();

    // Warm up LSP session and capture its PID.
    let chk1 = engine
        .check_workspace("ws_build", &["A.lean".to_owned()], 30.0, false, 3)
        .await
        .unwrap();
    assert_eq!(chk1["ok"], true);
    let lease_before = engine
        .lsp_pool
        .acquire("ws_build", std::time::Duration::from_secs(5))
        .await
        .unwrap();
    let pid_before = lease_before.session().pid().expect("live LSP PID");
    lease_before.release().await;

    // Fast build MUST preserve the warm LSP PID (notify_if_warm instead of evicting!).
    let fast_b = engine
        .build_workspace_blocking(
            "ws_build",
            vec!["FastTarget".to_owned()],
            true,
            Some(10.0),
            None,
        )
        .await
        .unwrap();
    assert_eq!(fast_b["ok"], true);
    let lease_after = engine
        .lsp_pool
        .acquire("ws_build", std::time::Duration::from_secs(5))
        .await
        .unwrap();
    let pid_after = lease_after.session().pid().expect("live LSP PID");
    lease_after.release().await;
    assert_eq!(pid_before, pid_after, "build must preserve warm LSP PID");

    // Saturate build_slots=1 with a 5s async build, then submit blocking build with 0.25s timeout.
    let (code, slow_resp) = engine
        .submit_workspace_build(
            "ws_build",
            vec!["SlowTarget".to_owned()],
            true,
            Some(10.0),
            None,
            false,
        )
        .await
        .unwrap();
    assert_eq!(code, 202);
    let slow_bid = slow_resp["build_id"].as_str().unwrap().to_owned();
    tokio::time::sleep(std::time::Duration::from_millis(50)).await;

    let t0 = std::time::Instant::now();
    let err = engine
        .build_workspace_blocking(
            "ws_build",
            vec!["FastTarget".to_owned()],
            true,
            Some(0.25),
            None,
        )
        .await
        .unwrap_err();
    assert_eq!(err.status, 504);
    assert_eq!(err.code, "build_timeout");
    assert!(t0.elapsed() < std::time::Duration::from_secs(2));

    let _ = engine.cancel_build(&slow_bid);
    engine.shutdown().await;
}

#[tokio::test]
async fn p0_5_busy_notify_if_warm_and_nondestructive_rebase() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());

    let proj_v1 = setup_test_project(tmp.path(), "demo", &tc_dir);
    fs::write(
        proj_v1.path.join(".lake/build/lib/lean/BaseMod.olean"),
        b"v1-base-olean",
    )
    .unwrap();

    let proj_v2 = setup_test_project(tmp.path(), "demo_v2", &tc_dir);
    fs::write(
        proj_v2.path.join("BaseMod.lean"),
        "theorem base_ok : True := trivial\ntheorem base_v2 : True := trivial\n",
    )
    .unwrap();
    fs::write(
        proj_v2.path.join("OtherBase.lean"),
        "theorem other_base : True := trivial\n",
    )
    .unwrap();
    fs::write(
        proj_v2.path.join(".lake/build/lib/lean/BaseMod.olean"),
        b"v2-base-olean",
    )
    .unwrap();
    fs::write(
        proj_v2.path.join(".lake/build/lib/lean/OtherBase.olean"),
        b"v2-other-olean",
    )
    .unwrap();

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj_v1, proj_v2]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    let ws_id = lean_kernel::types::WorkspaceId::parse("ws_p05").unwrap();
    let mut files = std::collections::BTreeMap::new();
    files.insert(
        "BaseMod.lean".to_owned(),
        "theorem base_override : True := trivial\n".to_owned(),
    );
    files.insert(
        "OverlayDep.lean".to_owned(),
        "import BaseMod\ntheorem dep : True := trivial\n".to_owned(),
    );
    files.insert(
        "OverlayUnrelated.lean".to_owned(),
        "theorem unrelated : True := trivial\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws_id, Some("demo"), &files, &[], &[], false)
        .await
        .unwrap();

    // Part A: Busy notify_if_warm queues invalidation into pending_watched (never silently dropped!).
    let ok_chk = engine
        .check_workspace(
            "ws_p05",
            &["OverlayUnrelated.lean".to_owned()],
            30.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(ok_chk["ok"], true);

    let busy_lease = engine
        .lsp_pool
        .acquire("ws_p05", std::time::Duration::from_secs(5))
        .await
        .unwrap();
    let ws_path = engine.workspace_manager.get("ws_p05").unwrap().path.clone();
    fs::write(ws_path.join("OverlayUnrelated.lean"), "ERROR_LINE\n").unwrap();

    let notified = engine
        .lsp_pool
        .notify_if_warm_timeout(
            "ws_p05",
            &[(
                lean_kernel::types::RelPath::parse("OverlayUnrelated.lean").unwrap(),
                lean_daemon::lsp_proc::WATCHED_FILE_CHANGED,
            )],
            false,
            std::time::Duration::from_millis(50),
        )
        .await;
    assert!(
        notified,
        "busy notify_if_warm must enqueue pending watched event"
    );
    busy_lease.release().await;

    let err_chk = engine
        .check_workspace(
            "ws_p05",
            &["OverlayUnrelated.lean".to_owned()],
            30.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(
        err_chk["ok"], false,
        "queued pending_watched must force re-elaboration on next check"
    );

    // Part B: Non-destructive rebase preserves unaffected overlay `.olean`s and purges invalidated overlays
    // (including an overlay overriding a changed base module!).
    fs::write(
        ws_path.join(".lake/build/lib/lean/OverlayUnrelated.olean"),
        b"local-unrelated-olean",
    )
    .unwrap();
    fs::write(
        ws_path.join(".lake/build/lib/lean/OverlayDep.olean"),
        b"local-dep-olean",
    )
    .unwrap();
    fs::write(
        ws_path.join(".lake/build/lib/lean/BaseMod.olean"),
        b"local-override-olean",
    )
    .unwrap();

    let rebased = engine.rebase_workspace("ws_p05", "demo_v2").await.unwrap();
    assert_eq!(rebased["ok"], true);
    // Unaffected overlay .olean MUST survive!
    assert_eq!(
        fs::read(ws_path.join(".lake/build/lib/lean/OverlayUnrelated.olean")).unwrap(),
        b"local-unrelated-olean"
    );
    // Dependent overlay .olean MUST be purged!
    assert!(
        !ws_path
            .join(".lake/build/lib/lean/OverlayDep.olean")
            .exists()
    );
    // Overlay overriding changed base module MUST be purged!
    assert!(!ws_path.join(".lake/build/lib/lean/BaseMod.olean").exists());
    // New base module .olean from demo_v2 MUST be synced!
    assert_eq!(
        fs::read(ws_path.join(".lake/build/lib/lean/OtherBase.olean")).unwrap(),
        b"v2-other-olean"
    );

    engine.shutdown().await;
}

#[tokio::test]
async fn p1_1_and_p1_2_cancel_build_on_drop_and_delete_workspace_with_active_build() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    fs::create_dir_all(tc_dir.join("bin")).unwrap();
    let slow_lake = tc_dir.join("bin/lake");
    fs::write(
        &slow_lake,
        "#!/bin/sh\nif [ \"$1\" = \"--old\" ]; then shift; fi\nif [ \"$1\" = \"build\" ]; then\n  sleep 10\n  exit 0\nfi\nexit 0\n",
    )
    .unwrap();
    fs::set_permissions(&slow_lake, fs::Permissions::from_mode(0o755)).unwrap();

    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);
    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.build_slots = Some(2);
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    let ws_id = lean_kernel::types::WorkspaceId::parse("ws_cancel").unwrap();
    let mut files = std::collections::BTreeMap::new();
    files.insert(
        "A.lean".to_owned(),
        "theorem a : True := trivial\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws_id, Some("demo"), &files, &[], &[], false)
        .await
        .unwrap();

    // 1. P1-2: Dropping/aborting a blocking build future MUST cancel the build via CancelBuildOnDrop!
    let eng_c = Arc::clone(&engine);
    let handle = tokio::spawn(async move {
        let _ = eng_c
            .build_workspace_blocking("ws_cancel", vec!["A".to_owned()], true, Some(30.0), None)
            .await;
    });
    tokio::time::sleep(std::time::Duration::from_millis(120)).await;
    assert!(engine.build_manager.has_active_for_workspace("ws_cancel"));
    handle.abort();
    let _ = handle.await;

    // Wait briefly for the cancelled job to reach terminal state.
    for _ in 0..30 {
        if !engine.build_manager.has_active_for_workspace("ws_cancel") {
            break;
        }
        tokio::time::sleep(std::time::Duration::from_millis(50)).await;
    }
    assert!(
        !engine.build_manager.has_active_for_workspace("ws_cancel"),
        "dropping blocking build future must cancel the spawned build"
    );

    // 2. P1-1: Deleting a workspace with an active async build cancels the build before awaiting fs_lock!
    let (code, async_b) = engine
        .submit_workspace_build(
            "ws_cancel",
            vec!["A".to_owned()],
            true,
            Some(30.0),
            None,
            false,
        )
        .await
        .unwrap();
    assert_eq!(code, 202);
    let bid = async_b["build_id"].as_str().unwrap().to_owned();
    tokio::time::sleep(std::time::Duration::from_millis(120)).await;

    let t0 = std::time::Instant::now();
    let del = engine.delete_workspace("ws_cancel").await.unwrap();
    assert_eq!(del["deleted"], "ws_cancel");
    assert!(
        t0.elapsed() < std::time::Duration::from_secs(3),
        "delete_workspace must cancel active builds promptly instead of waiting 10s"
    );
    let b_info = engine.get_build(&bid, 0, 1024).unwrap();
    assert_eq!(b_info["state"], "cancelled");

    engine.shutdown().await;
}

#[tokio::test]
async fn issue2_rebase_caches_layer_manifests_and_short_circuits_import_graph_scan() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());

    let proj_v1 = setup_test_project(tmp.path(), "demo", &tc_dir);
    let proj_v1_same = setup_test_project(tmp.path(), "demo_same", &tc_dir);
    let proj_v2 = setup_test_project(tmp.path(), "demo_v2", &tc_dir);
    fs::write(
        proj_v2.path.join("BaseMod.lean"),
        "theorem base_ok : True := trivial\ntheorem base_v2 : True := trivial\n",
    )
    .unwrap();
    fs::write(
        proj_v2.path.join(".lake/build/lib/lean/BaseMod.olean"),
        b"v2-base-olean",
    )
    .unwrap();

    let mut cfg = ServerConfig::new(
        tmp.path().join("work"),
        vec![proj_v1, proj_v1_same, proj_v2],
    );
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    // 1. Workspace with NO overlays: rebasing onto demo_v2 (where BaseMod.lean changed)
    //    MUST skip scan_workspace_import_graph completely!
    let ws_empty = lean_kernel::types::WorkspaceId::parse("ws_empty_ov").unwrap();
    engine
        .sync_workspace_inline(
            &ws_empty,
            Some("demo"),
            &std::collections::BTreeMap::new(),
            &[],
            &[],
            false,
        )
        .await
        .unwrap();
    assert_eq!(engine.project_manager.manifest_scan_count(), 1);

    let r_empty = engine
        .rebase_workspace("ws_empty_ov", "demo_v2")
        .await
        .unwrap();
    assert_eq!(r_empty["ok"], true);
    assert_eq!(r_empty["changed_base_modules"], json!(["BaseMod"]));
    assert_eq!(r_empty["invalidated_modules"], json!([]));
    assert_eq!(
        engine.workspace_manager.rebase_import_graph_scan_count(),
        0,
        "rebase with empty overlay_modules must short-circuit scan_workspace_import_graph"
    );
    // demo was already cached during workspace creation; demo_v2 was scanned once -> total 2.
    assert_eq!(engine.project_manager.manifest_scan_count(), 2);

    // Promote ws_empty_ov -> snap1 (manifest populated during promote copy, 0 extra scans!).
    let prom = engine
        .promote_workspace("ws_empty_ov", Some("snap1"))
        .await
        .unwrap();
    assert_eq!(prom["layer"]["name"], "snap1");
    assert_eq!(engine.project_manager.manifest_scan_count(), 2);

    // 2. Second workspace with overlays:
    //    (a) Rebasing from demo onto demo_same (identical base sources, changed_base_modules empty)
    //        MUST also skip scan_workspace_import_graph!
    let ws_ov = lean_kernel::types::WorkspaceId::parse("ws_with_ov").unwrap();
    let mut ov_files = std::collections::BTreeMap::new();
    ov_files.insert(
        "OverlayDep.lean".to_owned(),
        "import BaseMod\ntheorem dep : True := base_ok\n".to_owned(),
    );
    ov_files.insert(
        "OverlayUnrelated.lean".to_owned(),
        "theorem unrelated : True := trivial\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws_ov, Some("demo"), &ov_files, &[], &[], false)
        .await
        .unwrap();
    // Creating ws_ov on already-cached `demo` performs ZERO additional base manifest scans!
    assert_eq!(engine.project_manager.manifest_scan_count(), 2);

    let ws_ov_path = engine
        .workspace_manager
        .get("ws_with_ov")
        .unwrap()
        .path
        .clone();
    fs::write(
        ws_ov_path.join(".lake/build/lib/lean/OverlayDep.olean"),
        b"ov-dep-olean",
    )
    .unwrap();
    fs::write(
        ws_ov_path.join(".lake/build/lib/lean/OverlayUnrelated.olean"),
        b"ov-unrelated-olean",
    )
    .unwrap();

    // Rebase onto demo_same: no changed base modules -> 0 import graph scans, overlays untouched!
    let r_same = engine
        .rebase_workspace("ws_with_ov", "demo_same")
        .await
        .unwrap();
    assert_eq!(r_same["changed_base_modules"], json!([]));
    assert_eq!(r_same["invalidated_modules"], json!([]));
    assert_eq!(
        engine.workspace_manager.rebase_import_graph_scan_count(),
        0,
        "rebase with empty changed_base_modules must short-circuit scan_workspace_import_graph"
    );
    assert!(
        ws_ov_path
            .join(".lake/build/lib/lean/OverlayDep.olean")
            .is_file()
    );
    assert!(
        ws_ov_path
            .join(".lake/build/lib/lean/OverlayUnrelated.olean")
            .is_file()
    );
    // demo_same scanned once -> total 3.
    assert_eq!(engine.project_manager.manifest_scan_count(), 3);

    //    (b) Rebasing ws_with_ov onto promoted `snap1` (which has demo_v2's BaseMod.lean!):
    //        - `snap1` manifest is already cached (0 extra manifest scans!)
    //        - Both overlay_modules and changed_base_modules are non-empty -> runs 1 import graph scan
    //        - Invalidates OverlayDep (purging OverlayDep.olean) while preserving OverlayUnrelated.olean!
    let r_dep = engine
        .rebase_workspace("ws_with_ov", "snap1")
        .await
        .unwrap();
    assert_eq!(r_dep["changed_base_modules"], json!(["BaseMod"]));
    assert_eq!(r_dep["invalidated_modules"], json!(["OverlayDep"]));
    assert_eq!(
        engine.workspace_manager.rebase_import_graph_scan_count(),
        1,
        "rebase with non-empty overlay_modules and changed_base_modules must run import graph scan"
    );
    assert_eq!(
        engine.project_manager.manifest_scan_count(),
        3,
        "promoted layer snap1 must hit its cached manifest without rescanning"
    );
    assert!(
        !ws_ov_path
            .join(".lake/build/lib/lean/OverlayDep.olean")
            .exists(),
        "affected overlay .olean must be purged"
    );
    assert_eq!(
        fs::read(ws_ov_path.join(".lake/build/lib/lean/OverlayUnrelated.olean")).unwrap(),
        b"ov-unrelated-olean",
        "unaffected overlay .olean must be preserved"
    );

    // 3. Reusing a deleted promoted layer name must invalidate the old cache entry!
    engine.rebase_workspace("ws_with_ov", "demo").await.unwrap();
    engine.delete_workspace("ws_empty_ov").await.unwrap();
    engine.delete_layer("snap1").await.unwrap();

    let ws_new_snap = lean_kernel::types::WorkspaceId::parse("ws_new_snap").unwrap();
    let mut snap_files = std::collections::BTreeMap::new();
    snap_files.insert(
        "FreshSnapMod.lean".to_owned(),
        "theorem fresh : True := trivial\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws_new_snap, Some("demo"), &snap_files, &[], &[], false)
        .await
        .unwrap();
    engine
        .promote_workspace("ws_new_snap", Some("snap1"))
        .await
        .unwrap();

    let r_reused = engine
        .rebase_workspace("ws_with_ov", "snap1")
        .await
        .unwrap();
    assert_eq!(r_reused["changed_base_modules"], json!(["FreshSnapMod"]));
    assert!(ws_ov_path.join("FreshSnapMod.lean").is_file());

    engine.shutdown().await;
}

#[tokio::test]
async fn issue2_health_responds_promptly_while_large_rebase_runs_in_spawn_blocking() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());

    let proj_v1 = setup_test_project(tmp.path(), "big_v1", &tc_dir);
    let proj_v2 = setup_test_project(tmp.path(), "big_v2", &tc_dir);

    // Populate a large tree (2,000 .lean files + 600 .olean files) so cold scan + rebase
    // does substantial disk & SHA-256 work (well over 200ms on a single thread).
    fs::create_dir_all(proj_v1.path.join("Big")).unwrap();
    fs::create_dir_all(proj_v2.path.join("Big")).unwrap();
    fs::create_dir_all(proj_v1.path.join(".lake/build/lib/lean/Big")).unwrap();
    fs::create_dir_all(proj_v2.path.join(".lake/build/lib/lean/Big")).unwrap();
    let lean_padding = "-- ".to_owned() + &"x".repeat(4096) + "\n";
    let olean_blob = vec![0xABu8; 64 * 1024];
    for i in 0..2000usize {
        let name = format!("Big/M{i:04}.lean");
        let body_v1 = format!("theorem m{i} : True := trivial\n{lean_padding}");
        fs::write(proj_v1.path.join(&name), &body_v1).unwrap();
        if i < 600 {
            let body_v2 = format!("theorem m{i}_v2 : True := trivial\n{lean_padding}");
            fs::write(proj_v2.path.join(&name), &body_v2).unwrap();
            let olean_rel = format!(".lake/build/lib/lean/Big/M{i:04}.olean");
            fs::write(proj_v1.path.join(&olean_rel), &olean_blob).unwrap();
            fs::write(proj_v2.path.join(&olean_rel), &olean_blob).unwrap();
        } else {
            fs::write(proj_v2.path.join(&name), &body_v1).unwrap();
        }
    }

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj_v1, proj_v2]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();
    let (shutdown_tx, _rx) = watch::channel(false);
    let app = build_router(AppState {
        engine: Arc::clone(&engine),
        bearer_token: None,
        shutdown_tx,
    });

    // Materialize ws_big onto big_v1 first.
    let (st, _) = send_req(
        &app,
        Request::post("/v1/workspaces/ws_big/sync")
            .header("Content-Type", "application/json")
            .body(Body::from(
                serde_json::to_vec(&json!({ "project": "big_v1", "files": {} })).unwrap(),
            ))
            .unwrap(),
    )
    .await;
    assert_eq!(st, StatusCode::OK);

    // Launch a large rebase on the same single-threaded Tokio runtime (`current_thread` flavor)
    // and concurrently hammer GET /v1/health while the rebase is running.
    let app_rebase = app.clone();
    let rebase_handle = tokio::spawn(async move {
        let t0 = std::time::Instant::now();
        let res = send_req(
            &app_rebase,
            Request::post("/v1/workspaces/ws_big/rebase")
                .header("Content-Type", "application/json")
                .body(Body::from(
                    serde_json::to_vec(&json!({ "layer": "big_v2" })).unwrap(),
                ))
                .unwrap(),
        )
        .await;
        (res, t0.elapsed())
    });

    // Yield once so the rebase task starts and enters spawn_blocking.
    tokio::task::yield_now().await;

    let mut health_checks = 0usize;
    let mut max_health_latency = std::time::Duration::ZERO;
    while !rebase_handle.is_finished() {
        let t0 = std::time::Instant::now();
        let (hst, hbody) = send_req(
            &app,
            Request::get("/v1/health").body(Body::empty()).unwrap(),
        )
        .await;
        let lat = t0.elapsed();
        assert_eq!(hst, StatusCode::OK);
        assert_eq!(hbody["ok"], true);
        if lat > max_health_latency {
            max_health_latency = lat;
        }
        health_checks += 1;
        tokio::time::sleep(std::time::Duration::from_millis(5)).await;
    }

    let ((rst, rbody), rebase_elapsed) = rebase_handle.await.unwrap();
    assert_eq!(rst, StatusCode::OK);
    assert_eq!(rbody["ok"], true);
    assert_eq!(rbody["layer"], "big_v2");
    assert_eq!(rbody["changed_base_modules"].as_array().unwrap().len(), 600);
    assert!(
        health_checks >= 2,
        "expected multiple /v1/health checks to complete while large rebase ({rebase_elapsed:?}) was in flight; got {health_checks}"
    );
    assert!(
        max_health_latency < std::time::Duration::from_millis(200),
        "/v1/health stalled during rebase: max_latency={max_health_latency:?} (rebase took {rebase_elapsed:?}, {health_checks} health checks)"
    );

    engine.shutdown().await;
}

#[tokio::test]
async fn phase1b_selective_rebase_invalidation_and_lake_build_delta_sync() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);

    let log_file = tmp.path().join("selective_rebase_lsp.jsonl");
    let fake_lsp = tmp.path().join("logging_lsp.py");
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
        td = msg["params"]["textDocument"]
        docs[td["uri"]] = (td["version"], td["text"])
        with open(LOG, "a", encoding="utf-8") as f:
            f.write(json.dumps({{"method": "didOpen", "uri": td["uri"]}}) + "\n")
    elif m == "textDocument/didClose":
        uri = msg["params"]["textDocument"]["uri"]
        docs.pop(uri, None)
        with open(LOG, "a", encoding="utf-8") as f:
            f.write(json.dumps({{"method": "didClose", "uri": uri}}) + "\n")
    elif m == "textDocument/waitForDiagnostics":
        uri = msg["params"]["uri"]
        ver, _ = docs.get(uri, (1, ""))
        send({{"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {{"uri": uri, "version": ver, "diagnostics": []}}}})
        send({{"jsonrpc": "2.0", "id": msg["id"], "result": {{}}}})
    elif msg.get("id") is not None:
        send({{"jsonrpc": "2.0", "id": msg["id"], "result": None}})
"#,
            log_path = log_file.to_string_lossy(),
        ),
    )
    .unwrap();

    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);
    fs::write(proj.path.join("ModA.lean"), "def a : Nat := 1\n").unwrap();
    fs::write(proj.path.join("ModB.lean"), "def b : Nat := 2\n").unwrap();
    fs::write(
        proj.path.join("ModC.lean"),
        "import ModA\ndef c : Nat := a + 1\n",
    )
    .unwrap();
    fs::write(
        proj.path.join(".lake/build/lib/lean/ModA.olean"),
        b"v1-moda-olean",
    )
    .unwrap();
    fs::write(
        proj.path.join(".lake/build/lib/lean/ModB.olean"),
        b"v1-modb-olean",
    )
    .unwrap();
    fs::write(
        proj.path.join(".lake/build/lib/lean/ModC.olean"),
        b"v1-modc-olean",
    )
    .unwrap();

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        fake_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    let ws_agent = lean_kernel::types::WorkspaceId::parse("ws_agent").unwrap();
    let ws_promo = lean_kernel::types::WorkspaceId::parse("ws_promo").unwrap();
    engine
        .sync_workspace_inline(
            &ws_agent,
            Some("demo"),
            &std::collections::BTreeMap::new(),
            &[],
            &[],
            false,
        )
        .await
        .unwrap();

    // Open BOTH unrelated ModB.lean and dependent ModC.lean in ws_agent.
    let ck = engine
        .check_workspace(
            "ws_agent",
            &["ModB.lean".to_owned(), "ModC.lean".to_owned()],
            20.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(ck["ok"], true);
    let open_before = engine.lsp_pool.open_doc_relpaths("ws_agent").await;
    assert!(open_before.contains(&"ModB.lean".to_owned()));
    assert!(open_before.contains(&"ModC.lean".to_owned()));

    // Write a sentinel into ws_agent's ModB.olean to prove `.lake/build` delta sync NEVER touches
    // unrelated module artifacts!
    let ws_agent_path = engine
        .workspace_manager
        .get("ws_agent")
        .unwrap()
        .path
        .clone();
    fs::write(
        ws_agent_path.join(".lake/build/lib/lean/ModB.olean"),
        b"sentinel-untouched-modb",
    )
    .unwrap();

    // Promote a change to ModA (with updated ModA.olean) from ws_promo -> layer_a_v2.
    let mut promo_files = std::collections::BTreeMap::new();
    promo_files.insert("ModA.lean".to_owned(), "def a : Nat := 42\n".to_owned());
    engine
        .sync_workspace_inline(&ws_promo, Some("demo"), &promo_files, &[], &[], false)
        .await
        .unwrap();
    let ws_promo_path = engine
        .workspace_manager
        .get("ws_promo")
        .unwrap()
        .path
        .clone();
    fs::write(
        ws_promo_path.join(".lake/build/lib/lean/ModA.olean"),
        b"v2-moda-olean",
    )
    .unwrap();
    engine
        .promote_workspace("ws_promo", Some("layer_a_v2"))
        .await
        .unwrap();

    // Rebase ws_agent onto layer_a_v2:
    // - ModC.lean (imports ModA) MUST receive didClose!
    // - ModB.lean (unrelated) MUST NOT receive didClose and MUST stay open!
    // - ModA.olean MUST be updated, while ModB.olean MUST remain untouched!
    let rebased = engine
        .rebase_workspace("ws_agent", "layer_a_v2")
        .await
        .unwrap();
    assert_eq!(rebased["ok"], true);
    assert_eq!(rebased["changed_base_modules"], json!(["ModA"]));
    assert_eq!(rebased["closed_open_docs"], json!(["ModC.lean"]));

    let open_after = engine.lsp_pool.open_doc_relpaths("ws_agent").await;
    assert!(
        open_after.contains(&"ModB.lean".to_owned()),
        "unrelated open doc ModB.lean must remain warm after rebase: {open_after:?}"
    );
    assert!(
        !open_after.contains(&"ModC.lean".to_owned()),
        "dependent open doc ModC.lean must be closed after rebase: {open_after:?}"
    );

    let mut lsp_log = String::new();
    for _ in 0..30 {
        lsp_log = fs::read_to_string(&log_file).unwrap_or_default();
        if lsp_log
            .lines()
            .any(|l| l.contains("didClose") && l.contains("ModC.lean"))
        {
            break;
        }
        tokio::time::sleep(std::time::Duration::from_millis(10)).await;
    }
    assert!(
        lsp_log
            .lines()
            .any(|l| l.contains("didClose") && l.contains("ModC.lean")),
        "expected didClose for ModC.lean in LSP log:\n{lsp_log}"
    );
    assert!(
        !lsp_log
            .lines()
            .any(|l| l.contains("didClose") && l.contains("ModB.lean")),
        "unrelated ModB.lean must NEVER receive didClose:\n{lsp_log}"
    );

    assert_eq!(
        fs::read(ws_agent_path.join(".lake/build/lib/lean/ModA.olean")).unwrap(),
        b"v2-moda-olean",
        "changed base module ModA.olean must be synced"
    );
    assert_eq!(
        fs::read(ws_agent_path.join(".lake/build/lib/lean/ModB.olean")).unwrap(),
        b"sentinel-untouched-modb",
        "unrelated module ModB.olean must NOT be rewritten by delta sync"
    );

    // Promoting a second layer under promoted_layers_root and rebasing between promoted layers
    // MUST preserve an identical mount_fingerprint!
    let mut promo_v3 = std::collections::BTreeMap::new();
    promo_v3.insert("ModA.lean".to_owned(), "def a : Nat := 99\n".to_owned());
    engine
        .sync_workspace_inline(&ws_promo, None, &promo_v3, &[], &[], false)
        .await
        .unwrap();
    engine
        .promote_workspace("ws_promo", Some("layer_a_v3"))
        .await
        .unwrap();
    let rebased_v3 = engine
        .rebase_workspace("ws_agent", "layer_a_v3")
        .await
        .unwrap();
    assert_eq!(
        rebased_v3["before_mount_fingerprint"], rebased_v3["after_mount_fingerprint"],
        "rebasing between promoted layers under promoted_layers_root must keep mount_fingerprint invariant"
    );

    engine.shutdown().await;
}

#[tokio::test]
async fn redteam_p0_2_lake_build_splits_forward_deps_stem_siblings_and_bin_without_mutating_base() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    fs::create_dir_all(tc_dir.join("bin")).unwrap();

    // Adversarial fake `lake build` that writes in-place (O_WRONLY|O_TRUNC) to:
    // - forward dep `.olean` and `.c.o.export.trace` (stem-prefix sibling)
    // - `.lake/build/lib/libDemo.a`
    // - `.lake/build/bin/demo_exe`
    // If ANY of those remained a symlink to the base layer, the base layer would be mutated!
    let lake_bin = tc_dir.join("bin/lake");
    fs::write(
        &lake_bin,
        r#"#!/bin/sh
if [ "$1" = "--old" ]; then shift; fi
if [ "$1" = "build" ]; then
  printf 'ws-rebuilt-dep-olean' > .lake/build/lib/lean/Pkg/Dep.olean
  printf 'ws-rebuilt-dep-trace' > .lake/build/ir/Pkg/Dep.c.o.export.trace
  printf 'ws-rebuilt-app-olean' > .lake/build/lib/lean/Pkg/App.olean
  printf 'ws-rebuilt-lib-archive' > .lake/build/lib/libDemo.a
  printf 'ws-rebuilt-exe-bin' > .lake/build/bin/demo_exe
  exit 0
fi
exit 0
"#,
    )
    .unwrap();
    fs::set_permissions(&lake_bin, fs::Permissions::from_mode(0o755)).unwrap();

    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);
    // Simulate Lake 5 project with NO `.lake/config`!
    fs::remove_dir_all(proj.path.join(".lake/config")).unwrap();
    fs::create_dir_all(proj.path.join("Pkg")).unwrap();
    fs::create_dir_all(proj.path.join(".lake/build/lib/lean/Pkg")).unwrap();
    fs::create_dir_all(proj.path.join(".lake/build/ir/Pkg")).unwrap();
    fs::create_dir_all(proj.path.join(".lake/build/bin")).unwrap();
    fs::write(proj.path.join("Pkg/Dep.lean"), "def dep : Nat := 1\n").unwrap();
    fs::write(
        proj.path.join("Pkg/App.lean"),
        "import Pkg.Dep\ndef app : Nat := dep\n",
    )
    .unwrap();
    fs::write(
        proj.path.join(".lake/build/lib/lean/Pkg/Dep.olean"),
        b"base-dep-olean",
    )
    .unwrap();
    fs::write(
        proj.path.join(".lake/build/ir/Pkg/Dep.c.o.export.trace"),
        b"base-dep-trace",
    )
    .unwrap();
    fs::write(
        proj.path.join(".lake/build/lib/libDemo.a"),
        b"base-lib-archive",
    )
    .unwrap();
    fs::write(proj.path.join(".lake/build/bin/demo_exe"), b"base-exe-bin").unwrap();

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj.clone()]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    let ws = lean_kernel::types::WorkspaceId::parse("ws_p02").unwrap();
    engine
        .sync_workspace_inline(
            &ws,
            Some("demo"),
            &std::collections::BTreeMap::new(),
            &[],
            &[],
            false,
        )
        .await
        .unwrap();

    let ws_path = engine.workspace_manager.get("ws_p02").unwrap().path.clone();
    // Even without `.lake/config`, `.lake/build/{lib,lib/lean,ir,bin}` MUST be real dirs!
    for d in [
        ".lake",
        ".lake/build",
        ".lake/build/lib",
        ".lake/build/lib/lean",
        ".lake/build/ir",
        ".lake/build/bin",
    ] {
        assert!(
            ws_path
                .join(d)
                .symlink_metadata()
                .unwrap()
                .file_type()
                .is_dir(),
            "{d} must be a real SplitDir even when .lake/config is absent"
        );
    }

    // 1. Build `Pkg.App` (forward dep `Pkg.Dep` must be split including `.c.o.export.trace`!).
    // 2. Also build with empty targets `[]` (must split `.lake/build/lib/libDemo.a` & `bin/demo_exe`!).
    let b1 = engine
        .build_workspace_blocking("ws_p02", vec![], true, Some(20.0), None)
        .await
        .unwrap();
    assert_eq!(b1["ok"], true);

    // Workspace sees freshly built files...
    assert_eq!(
        fs::read(ws_path.join(".lake/build/lib/lean/Pkg/Dep.olean")).unwrap(),
        b"ws-rebuilt-dep-olean"
    );
    assert_eq!(
        fs::read(ws_path.join(".lake/build/ir/Pkg/Dep.c.o.export.trace")).unwrap(),
        b"ws-rebuilt-dep-trace"
    );
    assert_eq!(
        fs::read(ws_path.join(".lake/build/lib/libDemo.a")).unwrap(),
        b"ws-rebuilt-lib-archive"
    );
    assert_eq!(
        fs::read(ws_path.join(".lake/build/bin/demo_exe")).unwrap(),
        b"ws-rebuilt-exe-bin"
    );

    // ...and immutable base layer is 100% UNMUTATED!
    assert_eq!(
        fs::read(proj.path.join(".lake/build/lib/lean/Pkg/Dep.olean")).unwrap(),
        b"base-dep-olean",
        "forward dep .olean in base layer MUST NOT be mutated"
    );
    assert_eq!(
        fs::read(proj.path.join(".lake/build/ir/Pkg/Dep.c.o.export.trace")).unwrap(),
        b"base-dep-trace",
        "stem-prefix sibling .c.o.export.trace in base layer MUST NOT be mutated"
    );
    assert_eq!(
        fs::read(proj.path.join(".lake/build/lib/libDemo.a")).unwrap(),
        b"base-lib-archive",
        ".lake/build/lib/libDemo.a in base layer MUST NOT be mutated"
    );
    assert_eq!(
        fs::read(proj.path.join(".lake/build/bin/demo_exe")).unwrap(),
        b"base-exe-bin",
        ".lake/build/bin/demo_exe in base layer MUST NOT be mutated"
    );

    engine.shutdown().await;
}

#[tokio::test]
async fn redteam_p0_3_sync_edit_then_revert_and_self_promoted_rebase_preserve_oleans() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    fs::create_dir_all(tc_dir.join("bin")).unwrap();
    let lake_bin = tc_dir.join("bin/lake");
    fs::write(
        &lake_bin,
        r#"#!/bin/sh
if [ "$1" = "--old" ]; then shift; fi
if [ "$1" = "build" ]; then
  printf 'self-built-olean' > .lake/build/lib/lean/BaseMod.olean
  exit 0
fi
exit 0
"#,
    )
    .unwrap();
    fs::set_permissions(&lake_bin, fs::Permissions::from_mode(0o755)).unwrap();

    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);
    let orig_src = "theorem base_ok : True := trivial\n";
    fs::write(proj.path.join("BaseMod.lean"), orig_src).unwrap();
    fs::write(
        proj.path.join(".lake/build/lib/lean/BaseMod.olean"),
        b"base-original-olean",
    )
    .unwrap();

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    // Part A: Edit-then-revert via `sync` MUST preserve base `.olean` (no `.olean` hole!).
    let ws1 = lean_kernel::types::WorkspaceId::parse("ws_p03_rev").unwrap();
    let mut edit = std::collections::BTreeMap::new();
    edit.insert(
        "BaseMod.lean".to_owned(),
        "theorem base_edited : True := trivial\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws1, Some("demo"), &edit, &[], &[], false)
        .await
        .unwrap();
    let ws1_path = engine
        .workspace_manager
        .get("ws_p03_rev")
        .unwrap()
        .path
        .clone();
    // Base `.olean` is untouched on ordinary source edit!
    assert_eq!(
        fs::read(ws1_path.join(".lake/build/lib/lean/BaseMod.olean")).unwrap(),
        b"base-original-olean"
    );

    // Even after building locally and then reverting via `sync`, base `.olean` is restored!
    engine
        .build_workspace_blocking(
            "ws_p03_rev",
            vec!["BaseMod".to_owned()],
            true,
            Some(20.0),
            None,
        )
        .await
        .unwrap();
    assert_eq!(
        fs::read(ws1_path.join(".lake/build/lib/lean/BaseMod.olean")).unwrap(),
        b"self-built-olean"
    );
    let mut revert = std::collections::BTreeMap::new();
    revert.insert("BaseMod.lean".to_owned(), orig_src.to_owned());
    engine
        .sync_workspace_inline(&ws1, None, &revert, &[], &[], false)
        .await
        .unwrap();
    assert_eq!(
        fs::read(ws1_path.join(".lake/build/lib/lean/BaseMod.olean")).unwrap(),
        b"base-original-olean",
        "edit-build-revert via sync must restore base .olean without leaving a hole"
    );

    // Part B: Edit -> build -> promote -> rebase onto self-promoted layer MUST preserve its `.olean`!
    let ws2 = lean_kernel::types::WorkspaceId::parse("ws_p03_self").unwrap();
    engine
        .sync_workspace_inline(&ws2, Some("demo"), &edit, &[], &[], false)
        .await
        .unwrap();
    engine
        .build_workspace_blocking(
            "ws_p03_self",
            vec!["BaseMod".to_owned()],
            true,
            Some(20.0),
            None,
        )
        .await
        .unwrap();
    engine
        .promote_workspace("ws_p03_self", Some("self_snap"))
        .await
        .unwrap();
    let rebased = engine
        .rebase_workspace("ws_p03_self", "self_snap")
        .await
        .unwrap();
    assert_eq!(rebased["ok"], true);
    let ws2_path = engine
        .workspace_manager
        .get("ws_p03_self")
        .unwrap()
        .path
        .clone();
    assert_eq!(
        fs::read(ws2_path.join(".lake/build/lib/lean/BaseMod.olean")).unwrap(),
        b"self-built-olean",
        "rebasing onto self-promoted layer must preserve converged module's .olean"
    );

    engine.shutdown().await;
}

#[tokio::test]
async fn build_preserves_forward_dep_oleans_beneath_symlinked_dir_and_sibling_modules() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());

    // Build a nested CFSG-like base project where `.lake/build/lib/lean/Pkg` starts as a single
    // directory symlink in the workspace's OverlayTrie:
    //   Pkg/Core/Base.lean       (unmodified base forward dep)
    //   Pkg/Group/Sibling.lean   (unrelated base module ALSO importing Pkg.Core.Base!)
    //   Pkg/Spine.lean           (modified in workspace, imports Pkg.Core.Base)
    let proj_dir = tmp.path().join("pkgproj");
    fs::create_dir_all(proj_dir.join("Pkg/Core")).unwrap();
    fs::create_dir_all(proj_dir.join("Pkg/Group")).unwrap();
    fs::create_dir_all(proj_dir.join(".lake/build/lib/lean/Pkg/Core")).unwrap();
    fs::create_dir_all(proj_dir.join(".lake/build/lib/lean/Pkg/Group")).unwrap();
    fs::create_dir_all(proj_dir.join(".lake/packages")).unwrap();
    fs::write(
        proj_dir.join("lean-toolchain"),
        "leanprover/lean4:v4.36.0\n",
    )
    .unwrap();
    fs::write(
        proj_dir.join("lakefile.toml"),
        "name = \"pkgproj\"\nlean_lib = [\n  { name = \"Pkg\", globs = [\"Pkg\", \"Pkg.+\"] },\n]\n",
    )
    .unwrap();
    fs::write(proj_dir.join("Pkg/Core/Base.lean"), "def baseVal := 1\n").unwrap();
    fs::write(
        proj_dir.join("Pkg/Group/Sibling.lean"),
        "import Pkg.Core.Base\ndef sibVal := baseVal + 1\n",
    )
    .unwrap();
    fs::write(
        proj_dir.join("Pkg/Spine.lean"),
        "import Pkg.Core.Base\ndef spineVal := baseVal\n",
    )
    .unwrap();
    fs::write(
        proj_dir.join(".lake/build/lib/lean/Pkg/Core/Base.olean"),
        b"base-core-olean",
    )
    .unwrap();
    fs::write(
        proj_dir.join(".lake/build/lib/lean/Pkg/Group/Sibling.olean"),
        b"sibling-olean",
    )
    .unwrap();
    fs::write(
        proj_dir.join(".lake/build/lib/lean/Pkg/Spine.olean"),
        b"old-spine-olean",
    )
    .unwrap();

    let proj = lean_daemon::config::ProjectSpec {
        name: lean_kernel::types::LayerName::parse("pkgproj").unwrap(),
        path: fs::canonicalize(&proj_dir).unwrap(),
        toolchain: "v4.36.0".to_owned(),
        toolchain_dir: fs::canonicalize(&tc_dir).unwrap(),
        promoted: false,
        parent_project: None,
    };

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj.clone()]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_dependency_build_mode = Some("never".to_owned());
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    let ws = lean_kernel::types::WorkspaceId::parse("ws_bld").unwrap();
    let mut f = std::collections::BTreeMap::new();
    f.insert(
        "Pkg/Spine.lean".to_owned(),
        "import Pkg.Core.Base\ndef spineVal := baseVal + 42\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws, Some("pkgproj"), &f, &[], &[], false)
        .await
        .unwrap();

    // Build ONLY Pkg.Spine!
    let b = engine
        .build_workspace_blocking(
            "ws_bld",
            vec!["Pkg.Spine".to_owned()],
            true,
            Some(30.0),
            None,
        )
        .await
        .unwrap();
    assert_eq!(b["ok"], true);

    let ws_path = engine.workspace_manager.get("ws_bld").unwrap().path.clone();
    // 1. Unmodified forward dep `Pkg/Core/Base.olean` MUST be preserved as a real copied file (NO `.olean` hole!)
    let base_olean = ws_path.join(".lake/build/lib/lean/Pkg/Core/Base.olean");
    assert!(
        base_olean.is_file()
            && !base_olean
                .symlink_metadata()
                .unwrap()
                .file_type()
                .is_symlink(),
        "unmodified forward dep Base.olean must be copied into workspace, never deleted"
    );
    assert_eq!(fs::read(&base_olean).unwrap(), b"base-core-olean");

    // 2. Unrelated sibling `Pkg/Group/Sibling.olean` MUST remain intact (NOT deleted by over-splitting!)
    let sib_olean = ws_path.join(".lake/build/lib/lean/Pkg/Group/Sibling.olean");
    assert!(
        sib_olean.is_file(),
        "unrelated Sibling.olean must remain intact"
    );
    assert_eq!(fs::read(&sib_olean).unwrap(), b"sibling-olean");

    // 3. Inline array-of-tables `lean_lib = [...]` routes an unmodified-dep check to SharedHeaderSlot!
    let ws2 = lean_kernel::types::WorkspaceId::parse("ws_slot").unwrap();
    let mut f2 = std::collections::BTreeMap::new();
    f2.insert(
        "Pkg/Group/Wave2.lean".to_owned(),
        "import Pkg.Core.Base\ndef w2 := baseVal\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws2, Some("pkgproj"), &f2, &[], &[], false)
        .await
        .unwrap();
    let chk = engine
        .check_workspace(
            "ws_slot",
            &["Pkg/Group/Wave2.lean".to_owned()],
            20.0,
            false,
            3,
        )
        .await
        .unwrap();
    assert_eq!(chk["ok"], true);
    assert_eq!(chk["route"], "shared_header_slot");

    engine.shutdown().await;
}
