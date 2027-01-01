//! Minimal generic unit and HTTP/MCP smoke tests for `lean-server`.

use axum::body::Body;
use axum::http::{Request, StatusCode, header};
use http_body_util::BodyExt;
use lean_server::ServerConfig;
use lean_server::engine::LeanEngine;
use lean_server::http::{AppState, LeanClient, build_router};
use lean_server::imports::{
    WorkerRoute, compute_reverse_import_closure, extract_import_header_sha256,
    find_shared_slot_lib_root, parse_lakefile_libs, parse_lakefile_src_dirs, parse_lean_header,
    relpath_to_module, route_check_guarded,
};
use lean_server::lean::{
    LeanDeclName, LeanModuleName, OneBasedLine, RelPath, SessionGen, parse_axioms_output,
    render_axioms_driver, sha256_hex,
};
use lean_server::lsp::{compute_incremental_change, goal_line_columns, utf16_len};
use lean_server::mcp::McpServer;
use lean_server::overlay::{
    FsOp, OverlayTrie, apply_fs_ops, list_layer_dir_from_map, resolve_within_root_no_symlinks,
};
use lean_server::pool::{
    CheckGate, GIB, HostMemSnapshot, ResourceScheduler, ScheduleDecision, WorkerMetrics,
    auto_size_concurrency, safety_floor_bytes,
};
use lean_server::sandbox::{DirRole, MountPlan, MountPlanSpec};
use lean_server::slots::extract_heavy_body_prefix_sha256;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::os::unix::fs::symlink;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use tokio::sync::{Notify, watch};
use tower::ServiceExt;

#[test]
fn validates_paths_and_lean_names() {
    assert_eq!(
        RelPath::parse_writable("Foo/Bar.lean").unwrap().as_str(),
        "Foo/Bar.lean"
    );
    assert!(RelPath::parse_writable("../escape.lean").is_err());
    assert!(RelPath::parse_writable("/abs/path.lean").is_err());
    assert!(RelPath::parse_writable(".git/config").is_err());
    assert!(RelPath::parse_writable(".lake/build/x").is_err());

    assert_eq!(
        LeanModuleName::parse("Mathlib.Algebra.Group")
            .unwrap()
            .segments()
            .len(),
        3
    );
    assert!(LeanModuleName::parse("Foo.«bar/baz»").is_err());
    assert!(LeanModuleName::parse("Foo.«..»").is_err());

    let decl = LeanDeclName::parse("MyNs.«a.b».thm₁").unwrap();
    assert_eq!(decl.segments(), &["MyNs", "a.b", "thm₁"]);

    let mod_name = LeanModuleName::parse("Demo.Basic").unwrap();
    let driver = render_axioms_driver(&mod_name, std::slice::from_ref(&decl));
    assert!(driver.contains("Lean.collectAxioms"));

    let out =
        "noise\nAXIOMS_JSON:{\"MyNs.«a.b».thm₁\":{\"found\":true,\"axioms\":[\"propext\"]}}\n";
    let parsed = parse_axioms_output(out, &[decl], "Demo.Basic").unwrap();
    assert!(parsed["MyNs.«a.b».thm₁"].found);
    assert_eq!(parsed["MyNs.«a.b».thm₁"].axioms, vec!["propext"]);
}

#[test]
fn parses_imports_lakefiles_and_reverse_closure() {
    let src = "-- comment\n/- nested /- comment -/ -/\nimport Mathlib.Data.Nat.Basic\npublic import Foo Bar\n\ntheorem x : True := trivial\nimport NotHeader\n";
    let parsed = parse_lean_header(src);
    assert!(!parsed.has_malformed_import);
    assert_eq!(parsed.imports, vec!["Mathlib.Data.Nat.Basic", "Foo", "Bar"]);

    let malformed = parse_lean_header("import 123invalid\n");
    assert!(malformed.has_malformed_import);

    let toml = r#"
srcDir = "src"
[[lean_lib]]
name = "Demo"
globs = ["Demo.*"]
[[lean_lib]]
name = "Single"
globs = ["Single"]
"#;
    let libs = parse_lakefile_libs(toml);
    assert_eq!(libs.len(), 2);
    assert_eq!(
        find_shared_slot_lib_root("src/Demo/Sub/A.lean", &libs).as_deref(),
        Some("src/Demo")
    );
    assert_eq!(find_shared_slot_lib_root("src/Single.lean", &libs), None);
    assert_eq!(parse_lakefile_src_dirs(Some(toml), None), vec!["src", ""]);
    assert_eq!(
        relpath_to_module("src/Demo/Sub/A.lean", &["src".into(), "".into()]).as_deref(),
        Some("Demo.Sub.A")
    );

    let mod_imports = BTreeMap::from([
        ("A".into(), vec![]),
        ("B".into(), vec!["A".into()]),
        ("C".into(), vec!["B".into()]),
        ("D".into(), vec![]),
    ]);
    let mod_to_file = BTreeMap::from([
        ("A".into(), "A.lean".into()),
        ("B".into(), "B.lean".into()),
        ("C".into(), "C.lean".into()),
        ("D".into(), "D.lean".into()),
    ]);
    let closure =
        compute_reverse_import_closure(&mod_imports, &mod_to_file, &["A".into()], &["".into()]);
    assert_eq!(closure.affected_modules, vec!["A", "B", "C"]);
    assert_eq!(closure.affected_files, vec!["A.lean", "B.lean", "C.lean"]);

    let hdr = extract_import_header_sha256("import A\n");
    let route_shared = route_check_guarded(
        "ws1",
        "base",
        Some("Demo"),
        hdr.clone(),
        &BTreeSet::from(["A".into()]),
        &BTreeSet::from(["B".into()]),
        false,
        "never",
        false,
        true,
    );
    assert!(matches!(route_shared, WorkerRoute::SharedHeaderSlot { .. }));

    let route_ded = route_check_guarded(
        "ws1",
        "base",
        Some("Demo"),
        hdr,
        &BTreeSet::from(["A".into()]),
        &BTreeSet::from(["A".into()]),
        false,
        "never",
        false,
        true,
    );
    assert!(matches!(route_ded, WorkerRoute::WorkspaceDedicated { .. }));
}

#[test]
fn utf16_incremental_diff_and_heavy_prefix() {
    assert_eq!(utf16_len("a😀b"), 4);
    let old = "import Mathlib\n\ntheorem a : True := trivial\n";
    let new = "import Mathlib\n\ntheorem a : True := by trivial\n";
    let ch = compute_incremental_change(old, new);
    let rng = ch.range.expect("prefix should be preserved");
    assert_eq!(rng.start.line, 2);
    assert_eq!(ch.text, "theorem a : True := by trivial\n");

    let (start_c, end_c) = goal_line_columns("  😀x\n", OneBasedLine::new(1).unwrap()).unwrap();
    assert_eq!(start_c.get(), 3);
    assert_eq!(end_c.get(), 6);

    assert!(extract_heavy_body_prefix_sha256("import A\n").is_none());
    let mut big = String::from("import A\n");
    for i in 0..260 {
        big.push_str(&format!("def f{i} := {i}\n"));
    }
    let p1 = extract_heavy_body_prefix_sha256(&big).unwrap();
    big.push_str("def tail := 999\n");
    assert_eq!(extract_heavy_body_prefix_sha256(&big), Some(p1));
}

#[test]
fn overlay_trie_splits_rebases_and_rejects_symlink_escapes() {
    let tmp = tempfile::tempdir().unwrap();
    let layer1 = tmp.path().join("layer1");
    let layer2 = tmp.path().join("layer2");
    let ws = tmp.path().join("ws");
    fs::create_dir_all(layer1.join("Pkg")).unwrap();
    fs::create_dir_all(layer2.join("Pkg")).unwrap();
    fs::write(layer1.join("Pkg/A.lean"), "def a := 1\n").unwrap();
    fs::write(layer1.join("Pkg/B.lean"), "def b := 1\n").unwrap();
    fs::write(layer2.join("Pkg/A.lean"), "def a := 2\n").unwrap();
    fs::write(layer2.join("Pkg/B.lean"), "def b := 2\n").unwrap();

    let layer_paths = BTreeMap::from([
        ("layer1".into(), layer1.clone()),
        ("layer2".into(), layer2.clone()),
    ]);
    let (mut trie, init_ops) =
        OverlayTrie::from_layer_top_entries("layer1", &BTreeSet::from(["Pkg".into()]));
    fs::create_dir_all(&ws).unwrap();
    apply_fs_ops(&ws, &init_ops, &layer_paths).unwrap();
    assert!(
        ws.join("Pkg")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_symlink()
    );

    let split_ops = trie
        .split_for_writable_paths(&BTreeSet::from(["Pkg/A.lean".into()]), |l, d| {
            list_layer_dir_from_map(&layer_paths, l, d)
        });
    assert!(
        split_ops
            .iter()
            .any(|op| matches!(op, FsOp::MkdirAll { rel } if rel == "Pkg"))
    );
    apply_fs_ops(&ws, &split_ops, &layer_paths).unwrap();
    fs::write(ws.join("Pkg/A.lean"), "def a := 99\n").unwrap();
    assert!(
        ws.join("Pkg/B.lean")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_symlink()
    );

    let rebase_ops = trie.plan_rebase("layer2", &BTreeSet::from(["Pkg/A.lean".into()]), |l, d| {
        list_layer_dir_from_map(&layer_paths, l, d)
    });
    apply_fs_ops(&ws, &rebase_ops, &layer_paths).unwrap();
    assert_eq!(
        fs::read_to_string(ws.join("Pkg/A.lean")).unwrap(),
        "def a := 99\n"
    );
    assert_eq!(
        fs::read_to_string(ws.join("Pkg/B.lean")).unwrap(),
        "def b := 2\n"
    );

    let outside = tmp.path().join("outside.lean");
    fs::write(&outside, "secret").unwrap();
    symlink(&outside, ws.join("escape.lean")).unwrap();
    let rel = RelPath::parse("escape.lean").unwrap();
    assert!(resolve_within_root_no_symlinks(&ws, &rel, false).is_err());
}

#[test]
fn mount_plan_sizing_and_scheduler_decisions() {
    let plan = MountPlan::build(MountPlanSpec {
        role: DirRole::WritableWorkspace,
        cwd: "/work/ws1".into(),
        toolchain_dir: "/opt/lean".into(),
        project_root: Some("/layers/base".into()),
        promoted_layers_root: Some("/work/promoted".into()),
        lake_packages_resolved: None,
        extra_ro_binds: vec![],
    })
    .unwrap();
    let plan_nested = MountPlan::build(MountPlanSpec {
        role: DirRole::WritableWorkspace,
        cwd: "/work/ws1".into(),
        toolchain_dir: "/opt/lean".into(),
        project_root: Some("/work/promoted/l2".into()),
        promoted_layers_root: Some("/work/promoted".into()),
        lake_packages_resolved: None,
        extra_ro_binds: vec![],
    })
    .unwrap();
    assert_ne!(plan.mount_fingerprint(), plan_nested.mount_fingerprint());

    let conflict = MountPlan::build(MountPlanSpec {
        role: DirRole::WritableWorkspace,
        cwd: "/layers/base/sub".into(),
        toolchain_dir: "/opt/lean".into(),
        project_root: Some("/layers/base".into()),
        promoted_layers_root: None,
        lake_packages_resolved: None,
        extra_ro_binds: vec![],
    });
    assert!(conflict.is_err());

    let b = auto_size_concurrency(50 * GIB, 8);
    assert!(b.max_lsp_sessions >= 4 && b.max_concurrent_checks <= b.max_lsp_sessions);
    assert_eq!(safety_floor_bytes(50 * GIB), 4 * GIB);

    let mut sched = ResourceScheduler::new(16 * GIB);
    sched.observe_worker_pss("proj", "Lib", 2 * GIB);
    let workers = vec![
        WorkerMetrics {
            session_key: "s1".into(),
            session_gen: SessionGen::new(1),
            doc_uri: "Lib/A.lean".into(),
            project: "proj".into(),
            lib_root: "Lib".into(),
            pss_bytes: 2 * GIB,
            cold_import_ms: 500,
            hit_count: 1,
            last_used_ms: 100,
            busy: false,
            is_primary_file: false,
        },
        WorkerMetrics {
            session_key: "s2".into(),
            session_gen: SessionGen::new(1),
            doc_uri: "Lib/B.lean".into(),
            project: "proj".into(),
            lib_root: "Lib".into(),
            pss_bytes: 2 * GIB,
            cold_import_ms: 5000,
            hit_count: 8,
            last_used_ms: 900,
            busy: false,
            is_primary_file: true,
        },
    ];
    let dec = sched.plan_acquire(
        HostMemSnapshot {
            total_bytes: 16 * GIB,
            avail_bytes: 2 * GIB,
            now_ms: 1000,
        },
        "proj",
        "Lib",
        false,
        &workers,
        &[],
        0,
    );
    match dec {
        ScheduleDecision::AdmitSpawn { close_docs, .. } => {
            assert_eq!(close_docs.len(), 1);
            assert_eq!(close_docs[0].session_key, "s1");
        }
        other => panic!("expected AdmitSpawn evicting s1, got {other:?}"),
    }
    assert_eq!(sha256_hex(b"").as_str().len(), 64);
}

#[tokio::test]
async fn check_gate_http_auth_and_mcp_smoke() {
    let active_builds = Arc::new(AtomicUsize::new(0));
    let build_notify = Arc::new(Notify::new());
    let gate = CheckGate::with_build_load(4, Arc::clone(&active_builds), Arc::clone(&build_notify));
    assert_eq!(gate.effective_limit(), 4);
    active_builds.store(1, Ordering::Release);
    assert_eq!(gate.effective_limit(), 3);
    let _p = gate
        .acquire(Instant::now() + Duration::from_secs(1))
        .await
        .unwrap();
    assert_eq!(gate.stats().0, 1);

    let tmp = tempfile::tempdir().unwrap();
    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![]);
    cfg.watchdog_interval_s = 0.0;
    let engine = LeanEngine::new(cfg).unwrap();
    let (tx, _rx) = watch::channel(false);
    let app = build_router(AppState {
        engine: Arc::clone(&engine),
        bearer_token: Some(Arc::new(b"secret-tok".to_vec())),
        shutdown_tx: tx,
    });

    let unauth = app
        .clone()
        .oneshot(
            Request::builder()
                .uri("/v1/health")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(unauth.status(), StatusCode::UNAUTHORIZED);

    let ok = app
        .clone()
        .oneshot(
            Request::builder()
                .uri("/v1/health")
                .header(header::AUTHORIZATION, "Bearer secret-tok")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(ok.status(), StatusCode::OK);
    let body = ok.into_body().collect().await.unwrap().to_bytes();
    let v: Value = serde_json::from_slice(&body).unwrap();
    assert_eq!(v["ok"], json!(true));
    assert_eq!(v["pool_sizing_mode"], json!("dynamic"));

    let layers = app
        .oneshot(
            Request::builder()
                .uri("/v1/layers")
                .header(header::AUTHORIZATION, "Bearer secret-tok")
                .body(Body::empty())
                .unwrap(),
        )
        .await
        .unwrap();
    assert_eq!(layers.status(), StatusCode::OK);

    let client = LeanClient::new("http://127.0.0.1:9", None, None).unwrap();
    let mut mcp = McpServer::new(
        client,
        "demo".into(),
        "ws1".into(),
        tmp.path().to_path_buf(),
    );
    let init = mcp
        .handle_message(&json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-06-18"}}))
        .await
        .unwrap();
    assert_eq!(init["result"]["serverInfo"]["name"], json!("lean-server"));
    let tools = mcp
        .handle_message(&json!({"jsonrpc": "2.0", "id": 2, "method": "tools/list"}))
        .await
        .unwrap();
    assert_eq!(tools["result"]["tools"].as_array().unwrap().len(), 6);

    engine.shutdown().await;
}
