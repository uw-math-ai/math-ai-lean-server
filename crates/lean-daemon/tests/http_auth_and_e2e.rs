//! End-to-end HTTP, auth/401/413, security path containment, lake config protection, and CLI flag tests.

mod common;
use axum::body::Body;
use axum::http::Request;
use axum::http::StatusCode;
use base64::Engine as _;
use clap::CommandFactory;
use clap::Parser;
use common::{send_req, setup_test_project, write_fake_lake_bin, write_mock_lsp_script};
use lean_daemon::cli_client::LeanClient;
use lean_daemon::config::Cli;
use lean_daemon::config::Command;
use lean_daemon::config::SandboxMode;
use lean_daemon::config::ServerConfig;
use lean_daemon::engine::EngineHooks;
use lean_daemon::engine::LeanEngine;
use lean_daemon::http_api::AppState;
use lean_daemon::http_api::build_router;
use lean_kernel::types::sha256_hex;
use serde_json::Value;
use serde_json::json;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::sync::Arc;
use tokio::net::UnixListener;
use tokio::sync::watch;
use tower::ServiceExt;

#[tokio::test]
async fn end_to_end_http_ephemeral_workspaces_builds_rebase_and_security() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());

    let proj_v1 = setup_test_project(tmp.path(), "demo", &tc_dir);
    let proj_v2 = setup_test_project(tmp.path(), "demo_v2", &tc_dir);
    fs::write(
        proj_v2.path.join("BaseMod.lean"),
        "theorem base_ok : True := trivial\ntheorem base_v2 : True := trivial\n",
    )
    .unwrap();

    let work_root = tmp.path().join("work");
    let mut cfg = ServerConfig::new(work_root, vec![proj_v1.clone(), proj_v2.clone()]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.max_lsp_sessions = Some(2);
    cfg.max_concurrent_checks = Some(2);
    cfg.ephemeral_slots_per_layer = Some(2);
    cfg.build_slots = Some(1);
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);

    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();
    let (shutdown_tx, _rx) = watch::channel(false);
    let app = build_router(AppState {
        engine: Arc::clone(&engine),
        bearer_token: Some(Arc::new(b"secret-tok".to_vec())),
        shutdown_tx,
    });

    // 1. Auth enforcement: missing token -> 401 + WWW-Authenticate: Bearer.
    let (st, _) = send_req(
        &app,
        Request::get("/v1/health").body(Body::empty()).unwrap(),
    )
    .await;
    assert_eq!(st, StatusCode::UNAUTHORIZED);

    let auth_get = |uri: &str| {
        Request::get(uri)
            .header("Authorization", "Bearer secret-tok")
            .body(Body::empty())
            .unwrap()
    };
    let auth_post = |uri: &str, body: Value| {
        Request::post(uri)
            .header("Authorization", "Bearer secret-tok")
            .header("Content-Type", "application/json")
            .body(Body::from(serde_json::to_vec(&body).unwrap()))
            .unwrap()
    };
    let auth_delete = |uri: &str| {
        Request::delete(uri)
            .header("Authorization", "Bearer secret-tok")
            .body(Body::empty())
            .unwrap()
    };

    // 2. GET /v1/health & /v1/status emit BOTH lean-klone canonical keys AND lean-server aliases.
    let (st, health) = send_req(&app, auth_get("/v1/health")).await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(health["ok"], true);
    for key in [
        "cpus",
        "cpu_count",
        "workspaces",
        "workspaces_count",
        "warm_lsp_sessions",
        "lsp_warm",
        "busy_lsp_sessions",
        "lsp_busy",
        "max_lsp_sessions",
        "lsp_max_sessions",
        "in_flight_checks",
        "checks_in_flight",
        "active_builds",
        "queued_builds",
        "pss_gb",
        "process_pss_gb",
    ] {
        assert!(health.get(key).is_some(), "missing health key {key}");
    }
    assert_eq!(health["cpus"], health["cpu_count"]);
    assert_eq!(health["max_lsp_sessions"], 2);
    assert_eq!(health["active_builds"], 0);
    assert_eq!(health["queued_builds"], 0);
    let (st2, _) = send_req(&app, auth_get("/v1/status")).await;
    assert_eq!(st2, StatusCode::OK);

    // 3. GET /v1/layers & /v1/projects return both `layers` and `projects`.
    let (st, layers) = send_req(&app, auth_get("/v1/layers")).await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(layers["layers"].as_array().unwrap().len(), 2);
    assert_eq!(layers["projects"].as_array().unwrap().len(), 2);

    // 4. Ephemeral check + error_goals line deduplication + cache isolation by (include_error_goals, max_error_goals)!
    let err_src = "theorem a : True := by\n  ERROR_LINE\n  ERROR_LINE\n";
    let (st, r_no_eg) = send_req(
        &app,
        auth_post(
            "/v1/check",
            json!({ "project": "demo", "content": err_src, "include_error_goals": false }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(r_no_eg["ok"], false);
    assert_eq!(r_no_eg["cache_hit"], false);
    assert_eq!(r_no_eg["cached"], false);
    assert_eq!(r_no_eg["project"], "demo");
    assert_eq!(r_no_eg["base_layer"], "demo");
    assert!(r_no_eg.get("error_goals").is_none());

    // Same content WITH include_error_goals=true MUST NOT hit the false cache entry!
    let (st, r_eg) = send_req(
        &app,
        auth_post(
            "/v1/ephemeral/check",
            json!({ "base_layer": "demo", "content": err_src, "include_error_goals": true, "max_error_goals": 3 }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(r_eg["cache_hit"], false);
    // Mock LSP emitted 2 diagnostics on line 2 + 2 on line 3; deduplication yields 2 entries!
    let egs = r_eg["error_goals"].as_array().unwrap();
    assert_eq!(egs.len(), 2);
    assert_eq!(egs[0]["line"], 2);
    assert_eq!(egs[1]["line"], 3);

    // Repeat with same (include_error_goals=true, max_error_goals=3) -> cache hit!
    let (st, r_eg_hit) = send_req(
        &app,
        auth_post(
            "/v1/check",
            json!({ "project": "demo", "content": err_src, "include_error_goals": true, "max_error_goals": 3 }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(r_eg_hit["cache_hit"], true);
    assert_eq!(r_eg_hit["cached"], true);

    // 5. Ephemeral goal, hover, definition (normal + allowed_roots escape rejection!).
    let good_src = "theorem ok_thm : True := by\n  trivial\n";
    let (st, g_resp) = send_req(
        &app,
        auth_post(
            "/v1/goal",
            json!({ "project": "demo", "content": good_src, "line": 2 }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert!(
        g_resp["goals_before"].as_array().unwrap()[0]
            .as_str()
            .unwrap()
            .contains("goal@2:")
    );

    let (st, h_resp) = send_req(
        &app,
        auth_post(
            "/v1/hover",
            json!({ "project": "demo", "content": good_src, "line": 1, "col": 1 }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(h_resp["found"], true);
    assert!(h_resp["contents"].as_str().unwrap().contains("Nat : Type"));

    let (st, d_ok) = send_req(
        &app,
        auth_post(
            "/v1/definition",
            json!({ "project": "demo", "content": good_src, "line": 1, "col": 1 }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(d_ok["found"], true);
    assert_eq!(d_ok["locations"][0]["preview_start_line"], 1);
    assert!(
        d_ok["locations"][0]["preview"]
            .as_str()
            .unwrap()
            .contains("ok_thm")
    );

    // Escape attempt pointing to /etc/passwd MUST be filtered out by canonical allowed_roots!
    let (st, d_esc) = send_req(
        &app,
        auth_post(
            "/v1/definition",
            json!({ "project": "demo", "content": "-- ESCAPE_DEF\n", "line": 1, "col": 1 }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(d_esc["found"], false);
    assert!(d_esc["locations"].as_array().unwrap().is_empty());

    // 6. /warm validates imports (`P0-5`) and emits both count & target_slots.
    let (st, bad_warm) = send_req(
        &app,
        auth_post(
            "/v1/layers/demo/warm",
            json!({ "imports": ["Mathlib\n#eval evil"], "wait": true }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::BAD_REQUEST);
    assert_eq!(bad_warm["error"]["code"], "invalid_lean_name");

    let (st, ok_warm) = send_req(
        &app,
        auth_post(
            "/v1/projects/demo/warm",
            json!({ "imports": ["BaseMod"], "count": 1, "wait": true }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(ok_warm["count"], 1);
    assert_eq!(ok_warm["target_slots"], 1);

    // 7. Batch check.
    let (st, batch) = send_req(
        &app,
        auth_post(
            "/v1/batch/check",
            json!({
                "project": "demo",
                "items": [
                    { "id": "a", "content": good_src },
                    { "id": "b", "content": err_src }
                ]
            }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(batch["count"], 2);
    assert_eq!(batch["passed"], 1);
    assert_eq!(batch["failed"], 1);

    // 8. Blobs + content-addressed workspace sync (`409 missing_blobs` -> upload -> sync succeeds).
    let file_b = b"import BaseMod\ntheorem dep_thm : True := base_ok\n";
    let sha_b = sha256_hex(file_b);
    let (st, miss) = send_req(
        &app,
        auth_post(
            "/v1/workspaces/ws1/sync",
            json!({
                "project": "demo",
                "manifest": { "Dep.lean": sha_b.as_str() }
            }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::CONFLICT);
    assert_eq!(miss["error"]["code"], "missing_blobs");
    assert_eq!(miss["error"]["details"]["need_blobs"][0], sha_b.as_str());

    let b64_b = base64::engine::general_purpose::STANDARD.encode(file_b);
    let (st, up) = send_req(
        &app,
        auth_post("/v1/blobs", json!({ "blobs": { sha_b.as_str(): b64_b } })),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(up["stored"], 1);

    let (st, synced) = send_req(
        &app,
        auth_post(
            "/v1/workspaces/ws1/sync",
            json!({
                "project": "demo",
                "manifest": { "Dep.lean": sha_b.as_str() }
            }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(synced["applied"], true);

    // 9. Workspace inline sync (unchanged BaseMod.lean is NOT kept in overlay_files), check, analyze, rebase!
    let (st, _) = send_req(
        &app,
        auth_post(
            "/v1/workspaces/ws1/sync",
            json!({
                "project": "demo",
                "full": false,
                "files": {
                    "BaseMod.lean": "theorem base_ok : True := trivial\n",
                    "Dep.lean": "import BaseMod\ntheorem dep_thm : True := base_ok\n"
                }
            }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);

    let (st, ws_chk) = send_req(
        &app,
        auth_post("/v1/workspaces/ws1/check", json!({ "files": ["Dep.lean"] })),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(ws_chk["ok"], true);

    let (st, analyze) = send_req(
        &app,
        auth_post(
            "/v1/workspaces/ws1/analyze",
            json!({ "files": ["BaseMod.lean"] }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    let affected = analyze["affected_modules"].as_array().unwrap();
    // Kahn topological order: BaseMod before Dep!
    assert_eq!(affected, &[json!("BaseMod"), json!("Dep")]);

    // Rebase ws1 onto demo_v2: BaseMod.lean was unchanged so it gets updated to v2, Dep.lean overlay stays!
    let (st, rebased) = send_req(
        &app,
        auth_post("/v1/workspaces/ws1/rebase", json!({ "layer": "demo_v2" })),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(rebased["layer"], "demo_v2");
    assert_eq!(rebased["previous_layer"], "demo");
    assert!(rebased["manifest_sha256"].as_str().is_some());

    // 10. Builds: blocking /build, async /builds (202 -> GET /v1/builds/{id} -> DELETE cancel idempotent), axioms, promote, delete!
    let (st, build_blk) = send_req(
        &app,
        auth_post("/v1/workspaces/ws1/build", json!({ "targets": ["Dep"] })),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(build_blk["ok"], true);
    assert_eq!(build_blk["state"], "succeeded");
    assert_eq!(build_blk["status"], "succeeded");

    let (st, build_async) = send_req(
        &app,
        auth_post(
            "/v1/workspaces/ws1/builds",
            json!({ "targets": ["Dep"], "wait": false }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::ACCEPTED);
    let bid = build_async["build_id"].as_str().unwrap().to_owned();
    let (st, got_b) = send_req(&app, auth_get(&format!("/v1/builds/{bid}"))).await;
    assert_eq!(st, StatusCode::OK);
    assert!(got_b.get("status").is_some() && got_b.get("state").is_some());
    let (st, _) = send_req(&app, auth_delete(&format!("/v1/builds/{bid}"))).await;
    assert_eq!(st, StatusCode::OK);

    // Axioms (runs fake `lake env lean <driver>` with ReadOnlyAxiomsProbe mount plan!).
    let (st, ax) = send_req(
        &app,
        auth_post(
            "/v1/workspaces/ws1/axioms",
            json!({ "module": "Demo", "declarations": ["Demo.thm"] }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(ax["ok"], true);
    assert_eq!(ax["declarations"]["Demo.thm"]["found"], true);
    assert_eq!(ax["declarations"]["Demo.thm"]["axioms"], json!(["propext"]));

    // Promote workspace -> delete workspace -> delete promoted layer.
    let (st, prom) = send_req(
        &app,
        auth_post("/v1/workspaces/ws1/promote", json!({ "name": "snap1" })),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(prom["layer"]["name"], "snap1");

    let (st, del_ws) = send_req(&app, auth_delete("/v1/workspaces/ws1")).await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(del_ws["deleted"], "ws1");

    let (st, del_ly) = send_req(&app, auth_delete("/v1/layers/snap1")).await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(del_ly["deleted"], "snap1");

    // 11. Unix domain socket + LeanClient roundtrip!
    let sock_path = tmp.path().join("daemon.sock");
    let unix_listener = UnixListener::bind(&sock_path).unwrap();
    let srv_app = app.clone();
    let srv_handle = tokio::spawn(async move {
        let _ = axum::serve(unix_listener, srv_app).await;
    });
    let client = LeanClient::new(
        "http://127.0.0.1:0",
        Some(sock_path.clone()),
        Some("secret-tok".to_owned()),
    )
    .unwrap();
    let cli_health = client.get("/v1/health").await.unwrap();
    assert_eq!(cli_health["ok"], true);
    srv_handle.abort();

    engine.shutdown().await;
}

#[tokio::test]
async fn http_auth_401_and_payload_too_large_413() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.watchdog_interval_s = 0.0;

    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();
    let (shutdown_tx, _rx) = watch::channel(false);
    let token = "secret-bearer-token-0123456789";
    let app = build_router(AppState {
        engine: Arc::clone(&engine),
        bearer_token: Some(Arc::new(token.as_bytes().to_vec())),
        shutdown_tx,
    });

    // Missing / wrong / truncated Bearer tokens -> 401 with WWW-Authenticate: Bearer.
    for hdr in [
        None,
        Some(""),
        Some("Bearer wrong"),
        Some("Bearer secret-bearer-token-012345678"),
        Some("Basic dXNlcjpwYXNz"),
    ] {
        let mut req_b = Request::get("/v1/projects");
        if let Some(h) = hdr {
            req_b = req_b.header("Authorization", h);
        }
        let resp = app
            .clone()
            .oneshot(req_b.body(Body::empty()).unwrap())
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::UNAUTHORIZED);
        assert_eq!(
            resp.headers()
                .get("www-authenticate")
                .and_then(|v| v.to_str().ok()),
            Some("Bearer")
        );
    }

    // Valid token -> 200 OK.
    let (st_ok, _) = send_req(
        &app,
        Request::get("/v1/projects")
            .header("Authorization", format!("Bearer {token}"))
            .body(Body::empty())
            .unwrap(),
    )
    .await;
    assert_eq!(st_ok, StatusCode::OK);

    // Oversized body (> MAX_HTTP_BODY_BYTES = 64 MiB) -> 413 payload_too_large.
    let mut big = Vec::with_capacity(lean_daemon::http_api::MAX_HTTP_BODY_BYTES + 128);
    big.extend_from_slice(br#"{"project":"demo","content":""#);
    big.resize(lean_daemon::http_api::MAX_HTTP_BODY_BYTES + 64, b'a');
    big.extend_from_slice(br#""}"#);
    let (st_big, body_big) = send_req(
        &app,
        Request::post("/v1/check")
            .header("Authorization", format!("Bearer {token}"))
            .header("Content-Type", "application/json")
            .body(Body::from(big))
            .unwrap(),
    )
    .await;
    assert_eq!(st_big, StatusCode::PAYLOAD_TOO_LARGE);
    assert_eq!(body_big["error"]["code"], "payload_too_large");

    engine.shutdown().await;
}

#[tokio::test]
async fn p2_3_health_active_and_queued_builds_and_p1_3_serve_http_shutdown() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    fs::create_dir_all(tc_dir.join("bin")).unwrap();
    let slow_lake = tc_dir.join("bin/lake");
    fs::write(
        &slow_lake,
        "#!/bin/sh\nif [ \"$1\" = \"--old\" ]; then shift; fi\nif [ \"$1\" = \"build\" ]; then\n  sleep 5\n  exit 0\nfi\nexit 0\n",
    )
    .unwrap();
    fs::set_permissions(&slow_lake, fs::Permissions::from_mode(0o755)).unwrap();

    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);
    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.max_lsp_sessions = Some(3);
    cfg.build_slots = Some(1);
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);

    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();
    let ws_id = lean_kernel::types::WorkspaceId::parse("ws_q").unwrap();
    let mut files = std::collections::BTreeMap::new();
    files.insert(
        "A.lean".to_owned(),
        "theorem a : True := trivial\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws_id, Some("demo"), &files, &[], &[], false)
        .await
        .unwrap();

    // Submit 2 async builds with build_slots=1 -> 1 active + 1 queued.
    let (_, b1) = engine
        .submit_workspace_build("ws_q", vec!["A".to_owned()], true, Some(20.0), None, false)
        .await
        .unwrap();
    let (_, b2) = engine
        .submit_workspace_build("ws_q", vec!["A".to_owned()], true, Some(20.0), None, false)
        .await
        .unwrap();
    let bid1 = b1["build_id"].as_str().unwrap().to_owned();
    let bid2 = b2["build_id"].as_str().unwrap().to_owned();

    // Wait briefly for b1 to enter Running while b2 stays Queued.
    let mut observed = (0u64, 0u64);
    for _ in 0..30 {
        let h = engine.health().await;
        observed = (
            h["active_builds"].as_u64().unwrap_or(0),
            h["queued_builds"].as_u64().unwrap_or(0),
        );
        if observed == (1, 1) {
            break;
        }
        tokio::time::sleep(std::time::Duration::from_millis(30)).await;
    }
    assert_eq!(
        observed,
        (1, 1),
        "expected active_builds=1 and queued_builds=1"
    );
    let h = engine.health().await;
    assert!(h["cpus"].as_u64().unwrap_or(0) >= 1);
    assert_eq!(h["max_lsp_sessions"], 3);

    let _ = engine.cancel_build(&bid1);
    let _ = engine.cancel_build(&bid2);

    // P1-3: serve_http over Unix socket shuts down cleanly via /v1/admin/shutdown, draining and removing socket.
    let sock_path = tmp.path().join("shutdown_test.sock");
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
    let client = LeanClient::new("http://127.0.0.1:0", Some(sock_path.clone()), None).unwrap();
    let sd_resp = client.post("/v1/admin/shutdown", &json!({})).await.unwrap();
    assert_eq!(sd_resp["shutting_down"], true);

    let srv_res = tokio::time::timeout(std::time::Duration::from_secs(5), srv_task)
        .await
        .expect("serve_http must finish well inside timeout")
        .unwrap();
    assert!(srv_res.is_ok());
    assert!(
        !sock_path.exists(),
        "Unix socket must be removed on shutdown"
    );
    assert_eq!(engine.state_str(), "stopped");
}

#[tokio::test]
async fn p0_1_no_symlink_host_path_containment() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);

    let outside_dir = tmp.path().join("outside_dir");
    fs::create_dir_all(&outside_dir).unwrap();
    let outside_target = outside_dir.join("Target.lean");
    fs::write(&outside_target, "theorem secret_dir : True := trivial\n").unwrap();
    let outside_file = tmp.path().join("outside_secret.lean");
    fs::write(&outside_file, "theorem secret_file : True := trivial\n").unwrap();

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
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

    // Materialize workspace ws1.
    let (st, _) = send_req(
        &app,
        Request::post("/v1/workspaces/ws1/sync")
            .header("Content-Type", "application/json")
            .body(Body::from(
                serde_json::to_vec(&json!({
                    "project": "demo",
                    "files": { "Good.lean": "theorem g : True := trivial\n" }
                }))
                .unwrap(),
            ))
            .unwrap(),
    )
    .await;
    assert_eq!(st, StatusCode::OK);

    // Plant symlinks inside ws1: ws1/Sub -> outside_dir, ws1/Leak.lean -> outside_file.
    let ws_path = engine.workspace_manager.get("ws1").unwrap().path.clone();
    std::os::unix::fs::symlink(&outside_dir, ws_path.join("Sub")).unwrap();
    std::os::unix::fs::symlink(&outside_file, ws_path.join("Leak.lean")).unwrap();

    let post_json = |uri: &str, body: Value| {
        Request::post(uri)
            .header("Content-Type", "application/json")
            .body(Body::from(serde_json::to_vec(&body).unwrap()))
            .unwrap()
    };

    // 1. /sync write through symlinked dir and to symlinked leaf MUST fail with 400 symlink_escape.
    let (st, err1) = send_req(
        &app,
        post_json(
            "/v1/workspaces/ws1/sync",
            json!({ "project": "demo", "files": { "Sub/Evil.lean": "pwned\n" } }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::BAD_REQUEST);
    assert_eq!(err1["error"]["code"], "symlink_escape");
    assert!(!outside_dir.join("Evil.lean").exists());

    let (st, err2) = send_req(
        &app,
        post_json(
            "/v1/workspaces/ws1/sync",
            json!({ "project": "demo", "files": { "Leak.lean": "overwritten\n" } }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::BAD_REQUEST);
    assert_eq!(err2["error"]["code"], "symlink_escape");
    assert_eq!(
        fs::read_to_string(&outside_file).unwrap(),
        "theorem secret_file : True := trivial\n"
    );

    // 2. /sync delete through symlinked dir and of symlinked leaf MUST fail without touching outside!
    let (st, err3) = send_req(
        &app,
        post_json(
            "/v1/workspaces/ws1/sync",
            json!({ "project": "demo", "deleted_files": ["Sub/Target.lean"] }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::BAD_REQUEST);
    assert_eq!(err3["error"]["code"], "symlink_escape");
    assert!(outside_target.is_file());

    let (st, err4) = send_req(
        &app,
        post_json(
            "/v1/workspaces/ws1/sync",
            json!({ "project": "demo", "deleted_files": ["Leak.lean"] }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::BAD_REQUEST);
    assert_eq!(err4["error"]["code"], "symlink_escape");
    assert!(outside_file.is_file());

    // 3. /check read of symlinked leaf and through symlinked dir MUST fail closed with 400 symlink_escape!
    let (st, err5) = send_req(
        &app,
        post_json(
            "/v1/workspaces/ws1/check",
            json!({ "files": ["Leak.lean"] }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::BAD_REQUEST);
    assert_eq!(err5["error"]["code"], "symlink_escape");

    let (st, err6) = send_req(
        &app,
        post_json(
            "/v1/workspaces/ws1/check",
            json!({ "files": ["Sub/Target.lean"] }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::BAD_REQUEST);
    assert_eq!(err6["error"]["code"], "symlink_escape");

    engine.shutdown().await;
}

#[tokio::test]
async fn p0_4_lake_config_protection_and_default_full_false() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());
    let proj = setup_test_project(tmp.path(), "demo", &tc_dir);
    fs::write(proj.path.join("lakefile.lean"), "-- lakefile.lean\n").unwrap();

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj.clone()]);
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

    let post_json = |uri: &str, body: Value| {
        Request::post(uri)
            .header("Content-Type", "application/json")
            .body(Body::from(serde_json::to_vec(&body).unwrap()))
            .unwrap()
    };

    // 1. Default `full` is `false`: seeded BaseMod.lean is preserved!
    let (st, r1) = send_req(
        &app,
        post_json(
            "/v1/workspaces/ws1/sync",
            json!({ "project": "demo", "files": { "Extra.lean": "theorem e : True := trivial\n" } }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(r1["full"], false);
    assert_eq!(r1["overlay_files"], json!(["Extra.lean"]));
    let ws_path = engine.workspace_manager.get("ws1").unwrap().path.clone();
    assert!(ws_path.join("BaseMod.lean").is_file());

    // 2. Inline sync with `full: true` MUST NOT delete lakefile.lean / lakefile.toml / lean-toolchain!
    let (st, r2) = send_req(
        &app,
        post_json(
            "/v1/workspaces/ws1/sync",
            json!({ "project": "demo", "full": true, "files": { "Extra.lean": "theorem e : True := trivial\n" } }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(r2["full"], true);
    assert!(ws_path.join("lean-toolchain").is_file());
    assert!(ws_path.join("lakefile.toml").is_file());
    assert!(ws_path.join("lakefile.lean").is_file());

    // 3. Manifest sync omitting LAKE_CONFIG_FILES MUST NOT delete them!
    let extra_bytes = b"theorem e : True := trivial\n";
    let extra_sha = sha256_hex(extra_bytes);
    let (st, r3) = send_req(
        &app,
        post_json(
            "/v1/workspaces/ws1/sync",
            json!({ "project": "demo", "manifest": { "Extra.lean": extra_sha.as_str() } }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::OK);
    assert_eq!(r3["applied"], true);
    assert!(ws_path.join("lean-toolchain").is_file());
    assert!(ws_path.join("lakefile.toml").is_file());
    assert!(ws_path.join("lakefile.lean").is_file());

    // 4. Attempting to modify or delete a LAKE_CONFIG_FILE returns 409 metadata_change_requires_layer_rebuild!
    let (st, mod_err) = send_req(
        &app,
        post_json(
            "/v1/workspaces/ws1/sync",
            json!({ "project": "demo", "files": { "lakefile.toml": "name = \"hacked\"\n" } }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::CONFLICT);
    assert_eq!(
        mod_err["error"]["code"],
        "metadata_change_requires_layer_rebuild"
    );

    let (st, del_err) = send_req(
        &app,
        post_json(
            "/v1/workspaces/ws1/sync",
            json!({ "project": "demo", "deleted_files": ["lean-toolchain"] }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::CONFLICT);
    assert_eq!(
        del_err["error"]["code"],
        "metadata_change_requires_layer_rebuild"
    );

    let bad_tc_sha = sha256_hex(b"leanprover/lean4:v4.99.0\n");
    let (st, man_err) = send_req(
        &app,
        post_json(
            "/v1/workspaces/ws1/sync",
            json!({ "project": "demo", "manifest": { "lean-toolchain": bad_tc_sha.as_str() } }),
        ),
    )
    .await;
    assert_eq!(st, StatusCode::CONFLICT);
    assert_eq!(
        man_err["error"]["code"],
        "metadata_change_requires_layer_rebuild"
    );

    engine.shutdown().await;
}

static ENV_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

struct EnvRestoreGuard(Vec<(&'static str, Option<std::ffi::OsString>)>);

impl EnvRestoreGuard {
    fn set(pairs: &[(&'static str, Option<&str>)]) -> Self {
        let mut prev = Vec::with_capacity(pairs.len());
        for &(k, v) in pairs {
            prev.push((k, std::env::var_os(k)));
            // SAFETY: serialized by ENV_LOCK within this test binary; no other tests read LEAN_SERVER_*.
            unsafe {
                match v {
                    Some(val) => std::env::set_var(k, val),
                    None => std::env::remove_var(k),
                }
            }
        }
        Self(prev)
    }
}

impl Drop for EnvRestoreGuard {
    fn drop(&mut self) {
        for (k, old) in &self.0 {
            // SAFETY: serialized by ENV_LOCK within this test binary.
            unsafe {
                match old {
                    Some(val) => std::env::set_var(k, val),
                    None => std::env::remove_var(k),
                }
            }
        }
    }
}

#[test]
fn p1_1_and_p2_2_cli_serve_isolation_conflicts_client_conn_and_warm_alias() {
    // Clap command tree must have zero flag/conflict collisions.
    Cli::command().debug_assert();

    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvRestoreGuard::set(&[
        ("LEAN_SERVER_TOKEN", Some("env-leaked-token")),
        ("LEAN_SERVER_TOKEN_FILE", Some("/tmp/env-leaked.tok")),
        ("LEAN_SERVER_SOCKET", Some("/tmp/live-server.sock")),
        ("LEAN_SERVER_URL", Some("http://127.0.0.1:9999")),
    ]);

    // 1. P1-1: `serve` MUST ignore LEAN_SERVER_TOKEN / LEAN_SERVER_TOKEN_FILE / LEAN_SERVER_SOCKET / LEAN_SERVER_URL!
    let cli_tcp = Cli::try_parse_from([
        "lean-server",
        "serve",
        "--host",
        "127.0.0.1",
        "--port",
        "8765",
    ])
    .expect("TCP-only serve parses cleanly");
    assert!(!cli_tcp.conn.has_any());
    match cli_tcp.command {
        Command::Serve(args) => {
            assert_eq!(args.socket, None, "serve must ignore LEAN_SERVER_SOCKET");
            assert_eq!(args.token, None, "serve must ignore LEAN_SERVER_TOKEN");
            assert_eq!(
                args.token_file, None,
                "serve must ignore LEAN_SERVER_TOKEN_FILE"
            );
        }
        other => panic!("expected Serve, got {other:?}"),
    }

    // 2. P1-1: `serve --socket ...` works cleanly with zero token even when LEAN_SERVER_TOKEN is exported.
    let cli_sock = Cli::try_parse_from(["lean-server", "serve", "--socket", "/tmp/new.sock"])
        .expect("serve --socket parses cleanly");
    match cli_sock.command {
        Command::Serve(args) => {
            assert_eq!(args.socket, Some(PathBuf::from("/tmp/new.sock")));
            assert_eq!(args.token, None);
            assert_eq!(args.token_file, None);
        }
        other => panic!("expected Serve, got {other:?}"),
    }

    // 3. P1-1: `serve --token-file ...` is NOT overridden by LEAN_SERVER_TOKEN.
    let cli_tf = Cli::try_parse_from(["lean-server", "serve", "--token-file", "/tmp/my.tok"])
        .expect("serve --token-file parses cleanly");
    match cli_tf.command {
        Command::Serve(args) => {
            assert_eq!(args.token, None);
            assert_eq!(args.token_file, Some(PathBuf::from("/tmp/my.tok")));
        }
        other => panic!("expected Serve, got {other:?}"),
    }

    // 4. P1-1: `serve --token ... --token-file ...` MUST be rejected as mutually exclusive!
    let conflict = Cli::try_parse_from([
        "lean-server",
        "serve",
        "--token",
        "abc",
        "--token-file",
        "/tmp/my.tok",
    ]);
    assert!(
        conflict.is_err(),
        "serve must reject --token and --token-file together"
    );

    // 5. P1-1: Both `lean-server --socket ... check` and `lean-server check --socket ...` work cleanly!
    let cli_before = Cli::try_parse_from([
        "lean-server",
        "--socket",
        "/tmp/cli.sock",
        "check",
        "--project",
        "demo",
        "Foo.lean",
    ])
    .expect("top-level --socket before check parses");
    match cli_before.command {
        Command::Check(args) => {
            let merged = cli_before.conn.merged_with(&args.conn).unwrap();
            assert_eq!(merged.socket, Some(PathBuf::from("/tmp/cli.sock")));
            let client = LeanClient::from_conn(&merged).unwrap();
            assert_eq!(client.socket_path, Some(PathBuf::from("/tmp/cli.sock")));
            assert_eq!(client.token.as_deref(), Some("env-leaked-token"));
        }
        other => panic!("expected Check, got {other:?}"),
    }

    let tmp = tempfile::tempdir().unwrap();
    let tok_file = tmp.path().join("client.tok");
    fs::write(&tok_file, "file-token-wins\n").unwrap();
    let cli_after = Cli::try_parse_from([
        "lean-server",
        "check",
        "--url",
        "http://127.0.0.1:7777",
        "--token-file",
        tok_file.to_str().unwrap(),
        "--project",
        "demo",
        "Foo.lean",
    ])
    .expect("subcommand --url and --token-file parse");
    match cli_after.command {
        Command::Check(args) => {
            let merged = cli_after.conn.merged_with(&args.conn).unwrap();
            let client = LeanClient::from_conn(&merged).unwrap();
            assert_eq!(client.url, "http://127.0.0.1:7777");
            assert_eq!(
                client.socket_path, None,
                "explicit --url must not be shadowed by LEAN_SERVER_SOCKET"
            );
            assert_eq!(
                client.token.as_deref(),
                Some("file-token-wins"),
                "explicit --token-file must not be overridden by LEAN_SERVER_TOKEN"
            );
        }
        other => panic!("expected Check, got {other:?}"),
    }

    // 6. P2-2: `warm --imports` alias AND `--import` canonical flag both parse cleanly!
    let cli_warm_alias = Cli::try_parse_from([
        "lean-server",
        "warm",
        "--project",
        "demo",
        "--imports",
        "Init",
    ])
    .expect("warm --imports alias parses cleanly");
    match cli_warm_alias.command {
        Command::Warm(args) => {
            assert_eq!(args.project, "demo");
            assert_eq!(args.imports, vec!["Init".to_owned()]);
        }
        other => panic!("expected Warm, got {other:?}"),
    }

    let cli_warm_canon = Cli::try_parse_from([
        "lean-server",
        "warm",
        "--project",
        "demo",
        "--import",
        "Init",
    ])
    .expect("warm --import parses cleanly");
    match cli_warm_canon.command {
        Command::Warm(args) => {
            assert_eq!(args.imports, vec!["Init".to_owned()]);
        }
        other => panic!("expected Warm, got {other:?}"),
    }
}
