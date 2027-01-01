use super::*;
use crate::config::SandboxMode;
use crate::lsp_proc::LeanLspSession;
use crate::lsp_proc::LspSessionConfig;
use crate::pool::SessionSpawner;
use crate::pool::{CheckGate, LspPool};
use crate::projects::build_mount_plan;
use crate::sandbox::Sandbox;
use lean_kernel::mount::DirRole;
use lean_kernel::types::LayerName;
use std::os::unix::fs::PermissionsExt;

fn write_minimal_mock_lsp(dir: &Path) -> PathBuf {
    let script = dir.join("mock_lsp_eph.py");
    let code = r#"#!/usr/bin/env python3
import json, sys

def send(obj):
    raw = json.dumps(obj).encode("utf-8")
    sys.stdout.buffer.write(f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii") + raw)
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
    if method == "initialize":
        send({"jsonrpc": "2.0", "id": req_id, "result": {"capabilities": {"textDocumentSync": 2}}})
    elif method == "shutdown":
        send({"jsonrpc": "2.0", "id": req_id, "result": None})
    elif method == "exit":
        break
    elif req_id is not None:
        send({"jsonrpc": "2.0", "id": req_id, "result": None})
"#;
    fs::write(&script, code).unwrap();
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
    script
}

fn setup_mgr_and_pool(tmp: &Path) -> (Arc<EphemeralManager>, Arc<LspPool>, ProjectSpec, PathBuf) {
    let tc_dir = tmp.join("tc");
    fs::create_dir_all(tc_dir.join("bin")).unwrap();
    let proj_dir = tmp.join("demo");
    fs::create_dir_all(proj_dir.join(".lake/build/lib/lean")).unwrap();
    fs::create_dir_all(proj_dir.join(".lake/config")).unwrap();
    fs::create_dir_all(proj_dir.join(".lake/packages")).unwrap();
    fs::write(
        proj_dir.join("lean-toolchain"),
        "leanprover/lean4:v4.37.0\n",
    )
    .unwrap();
    fs::write(proj_dir.join("lakefile.toml"), "name = \"demo\"\n").unwrap();
    fs::write(
        proj_dir.join("BaseMod.lean"),
        "theorem base_original : True := trivial\n",
    )
    .unwrap();

    let proj = ProjectSpec {
        name: LayerName::parse("demo").unwrap(),
        path: fs::canonicalize(&proj_dir).unwrap(),
        toolchain: "v4.37.0".to_owned(),
        toolchain_dir: fs::canonicalize(&tc_dir).unwrap(),
        promoted: false,
        parent_project: None,
    };

    let mock_lsp = write_minimal_mock_lsp(tmp);
    let work_root = tmp.join("work");
    let mgr = Arc::new(EphemeralManager::new(&work_root, 1, 0).unwrap());
    let sb = Sandbox::detect(SandboxMode::Direct, None, vec![]).unwrap();

    let mgr_c = Arc::clone(&mgr);
    let argv = vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ];
    let spawner: SessionSpawner = Arc::new(move |key: &str, session_gen: SessionGen| {
        let info = mgr_c.lookup_slot(key).expect("slot registered");
        let plan = build_mount_plan(
            &info.project,
            &info.path,
            DirRole::ReadOnlyEphemeralSlot,
            None,
            &[],
        )?;
        let on_close = mgr_c.register_lsp_generation(key, session_gen);
        Ok(Arc::new(LeanLspSession::new(LspSessionConfig {
            session_gen,
            project_name: info.project.name.as_str().to_owned(),
            workspace_dir: info.path,
            toolchain_dir: info.project.toolchain_dir,
            mount_plan: plan,
            sandbox: sb.clone(),
            lean_threads: 1,
            max_open_files: 4,
            init_timeout: Duration::from_secs(10),
            max_memory_mb: None,
            max_heartbeats: None,
            dependency_build_mode: "never".to_owned(),
            shims_dir: None,
            server_argv: Some(argv.clone()),
            on_close,
        })))
    });
    let pool = Arc::new(LspPool::new(1, spawner, None));
    let slot_dir = work_root.join("ephemeral/demo/slot-0");
    (mgr, pool, proj, slot_dir)
}

#[tokio::test]
async fn p1_5_cleanup_restores_or_unlinks_when_op_fails_before_open() {
    let tmp = tempfile::tempdir().unwrap();
    let (mgr, pool, proj, slot_dir) = setup_mgr_and_pool(tmp.path());
    let gate = CheckGate::new(1);
    let timeout = Duration::from_secs(15);

    // 1. Custom nested ephemeral file: op returns Err before touching session (open_files never updated).
    let custom_rel = RelPath::parse_writable("nested/Leaked.lean").unwrap();
    let err = mgr
        .run_in_slot(
            &proj,
            &custom_rel,
            "theorem contaminated : True := trivial\n",
            timeout,
            &gate,
            &pool,
            |_sess, slot_path, _dl| async move {
                assert!(slot_path.join("nested/Leaked.lean").is_file());
                Err::<(), ApiError>(ApiError::server_error(
                    500,
                    "injected_op_failure",
                    false,
                    "fail before open_files.insert",
                ))
            },
        )
        .await
        .unwrap_err();
    assert_eq!(err.code, "injected_op_failure");
    assert!(
        !slot_dir.join("nested/Leaked.lean").exists(),
        "custom ephemeral file must be unlinked on op error before open_files.insert"
    );
    assert!(
        !slot_dir.join("nested").exists(),
        "empty parent dir must be pruned on cleanup"
    );

    // 2. Base-seeded file: op returns Err before open_files.insert -> restored to base content!
    let base_rel = RelPath::parse_writable("BaseMod.lean").unwrap();
    let err2 = mgr
        .run_in_slot(
            &proj,
            &base_rel,
            "theorem overwritten_by_failed_req : True := trivial\n",
            timeout,
            &gate,
            &pool,
            |_sess, slot_path, _dl| async move {
                let cur = fs::read_to_string(slot_path.join("BaseMod.lean")).unwrap();
                assert!(cur.contains("overwritten_by_failed_req"));
                Err::<(), ApiError>(ApiError::server_error(
                    500,
                    "injected_op_failure",
                    false,
                    "fail before open_files.insert",
                ))
            },
        )
        .await
        .unwrap_err();
    assert_eq!(err2.code, "injected_op_failure");
    let restored = fs::read_to_string(slot_dir.join("BaseMod.lean")).unwrap();
    assert!(
        restored.contains("base_original"),
        "base-seeded file must be restored from project.path, got: {restored:?}"
    );

    pool.evict_all().await;
}

#[tokio::test]
async fn p1_5_cleanup_restores_or_unlinks_when_op_cancelled_before_open() {
    let tmp = tempfile::tempdir().unwrap();
    let (mgr, pool, proj, slot_dir) = setup_mgr_and_pool(tmp.path());
    let gate = Arc::new(CheckGate::new(1));

    // 1. Cancel while op is pending on custom nested file.
    let entered = Arc::new(Notify::new());
    let entered_c = Arc::clone(&entered);
    let mgr_c = Arc::clone(&mgr);
    let pool_c = Arc::clone(&pool);
    let gate_c = Arc::clone(&gate);
    let proj_c = proj.clone();
    let handle = tokio::spawn(async move {
        let rel = RelPath::parse_writable("cancel_dir/Cancelled.lean").unwrap();
        let timeout = Duration::from_secs(15);
        let _ = mgr_c
            .run_in_slot(
                &proj_c,
                &rel,
                "theorem cancelled : True := trivial\n",
                timeout,
                &gate_c,
                &pool_c,
                move |_sess, slot_path, _dl| async move {
                    assert!(slot_path.join("cancel_dir/Cancelled.lean").is_file());
                    entered_c.notify_one();
                    std::future::pending::<Result<(), ApiError>>().await
                },
            )
            .await;
    });
    entered.notified().await;
    handle.abort();
    let _ = handle.await;

    assert!(
        !slot_dir.join("cancel_dir/Cancelled.lean").exists(),
        "custom file must be unlinked when run_in_acquired_slot future is cancelled"
    );
    assert!(
        !slot_dir.join("cancel_dir").exists(),
        "empty parent dir must be pruned on cancellation"
    );

    // 2. Cancel while op is pending on base-seeded file -> restored before slot is reused!
    let entered2 = Arc::new(Notify::new());
    let entered2_c = Arc::clone(&entered2);
    let mgr_c2 = Arc::clone(&mgr);
    let pool_c2 = Arc::clone(&pool);
    let gate_c2 = Arc::clone(&gate);
    let proj_c2 = proj.clone();
    let handle2 = tokio::spawn(async move {
        let rel = RelPath::parse_writable("BaseMod.lean").unwrap();
        let timeout = Duration::from_secs(15);
        let _ = mgr_c2
            .run_in_slot(
                &proj_c2,
                &rel,
                "theorem cancelled_override : True := trivial\n",
                timeout,
                &gate_c2,
                &pool_c2,
                move |_sess, slot_path, _dl| async move {
                    let cur = fs::read_to_string(slot_path.join("BaseMod.lean")).unwrap();
                    assert!(cur.contains("cancelled_override"));
                    entered2_c.notify_one();
                    std::future::pending::<Result<(), ApiError>>().await
                },
            )
            .await;
    });
    entered2.notified().await;
    handle2.abort();
    let _ = handle2.await;

    // Re-acquiring the slot immediately must see the restored base file (slot released only after cleanup).
    let timeout = Duration::from_secs(10);
    let rel = RelPath::parse_writable("Scratch.lean").unwrap();
    let observed = mgr
        .run_in_slot(
            &proj,
            &rel,
            "theorem ok : True := trivial\n",
            timeout,
            &gate,
            &pool,
            |_sess, slot_path, _dl| async move {
                Ok(fs::read_to_string(slot_path.join("BaseMod.lean")).unwrap())
            },
        )
        .await
        .unwrap();
    assert!(
        observed.contains("base_original"),
        "base-seeded file must be restored before next request acquires slot, got: {observed:?}"
    );

    pool.evict_all().await;
}
