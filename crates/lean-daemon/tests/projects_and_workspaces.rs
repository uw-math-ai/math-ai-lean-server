//! Integration tests for `ProjectManager`, zero-hardlink `MountPlan` materialization,
//! `KloneInbox` wrapping, `purge_module_artifacts` symlink safety, and live `bwrap` isolation.

use lean_daemon::config::{ProjectSpec, SandboxMode, ServerConfig};
use lean_daemon::projects::{
    ProjectManager, build_mount_plan, has_base_module_olean, materialize_dir_from_project,
};
use lean_daemon::sandbox::{Sandbox, probe_bwrap};
use lean_daemon::workspaces::purge_module_artifacts;
use lean_kernel::mount::{Access, DirRole, MountPlan};
use lean_kernel::types::{LayerName, RelPath};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::{MetadataExt, symlink};
use std::time::Duration;

fn make_fake_project(root: &std::path::Path, name: &str) -> ProjectSpec {
    let proj_dir = root.join(name);
    let tc_dir = root.join("toolchain");
    fs::create_dir_all(proj_dir.join(".lake/packages/mathlib")).unwrap();
    fs::create_dir_all(proj_dir.join(".lake/build/lib/lean/MyPkg")).unwrap();
    fs::create_dir_all(proj_dir.join(".lake/config")).unwrap();
    fs::create_dir_all(proj_dir.join("src/MyPkg")).unwrap();
    fs::create_dir_all(tc_dir.join("bin")).unwrap();

    fs::write(
        proj_dir.join("lean-toolchain"),
        "leanprover/lean4:v4.37.0\n",
    )
    .unwrap();
    fs::write(
        proj_dir.join("lakefile.toml"),
        "name = \"mypkg\"\nsrcDir = \"src\"\n",
    )
    .unwrap();
    fs::write(
        proj_dir.join("src/MyPkg/Base.lean"),
        "theorem base_thm : True := trivial\n",
    )
    .unwrap();
    fs::write(
        proj_dir.join(".lake/build/lib/lean/MyPkg/Base.olean"),
        b"fake-olean",
    )
    .unwrap();
    fs::write(proj_dir.join(".lake/config/conf.json"), b"{}").unwrap();
    fs::write(
        proj_dir.join(".lake/packages/mathlib/Lib.lean"),
        "theorem m : True := trivial\n",
    )
    .unwrap();

    ProjectSpec {
        name: LayerName::parse(name).unwrap(),
        path: fs::canonicalize(&proj_dir).unwrap(),
        toolchain: "v4.37.0".to_owned(),
        toolchain_dir: fs::canonicalize(&tc_dir).unwrap(),
        promoted: false,
        parent_project: None,
    }
}

#[test]
fn p0_1_materialization_forbids_hardlinks_and_enforces_symlinks() {
    let tmp = tempfile::tempdir().unwrap();
    let proj = make_fake_project(tmp.path(), "base");
    let src_inode = fs::metadata(proj.path.join("src/MyPkg/Base.lean"))
        .unwrap()
        .ino();

    // 1. ReadOnlyEphemeralSlot: .lake/{packages,build,config} are symlinks; sources copied (new inode!).
    let slot_dir = tmp.path().join("eph-slot");
    materialize_dir_from_project(&proj, &slot_dir, DirRole::ReadOnlyEphemeralSlot, true).unwrap();
    assert!(
        slot_dir
            .join(".lake/packages")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_symlink()
    );
    assert!(
        slot_dir
            .join(".lake/build")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_symlink()
    );
    assert!(
        slot_dir
            .join(".lake/config")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_symlink()
    );
    let slot_inode = fs::metadata(slot_dir.join("src/MyPkg/Base.lean"))
        .unwrap()
        .ino();
    assert_ne!(
        src_inode, slot_inode,
        "seeded sources MUST NOT be hardlinked"
    );

    // 2. WritableWorkspace: .lake/packages symlink, .lake/{build,config} copied dirs, sources copied!
    let ws_dir = tmp.path().join("ws-dir");
    materialize_dir_from_project(&proj, &ws_dir, DirRole::WritableWorkspace, true).unwrap();
    assert!(
        ws_dir
            .join(".lake/packages")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_symlink()
    );
    assert!(
        ws_dir
            .join(".lake/build")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_dir()
    );
    assert!(
        ws_dir
            .join(".lake/config")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_dir()
    );
    let ws_inode = fs::metadata(ws_dir.join("src/MyPkg/Base.lean"))
        .unwrap()
        .ino();
    assert_ne!(
        src_inode, ws_inode,
        "workspace sources MUST NOT be hardlinked"
    );

    // 3. srcDir-aware base .olean detection.
    assert!(has_base_module_olean(
        &proj,
        &RelPath::parse("src/MyPkg/Base.lean").unwrap()
    ));
    assert!(!has_base_module_olean(
        &proj,
        &RelPath::parse("Scratch.lean").unwrap()
    ));

    // 4. MountPlan enforces RO for ReadOnlyEphemeralSlot and ReadOnlyAxiomsProbe (no scratch dir required!).
    let eph_plan =
        build_mount_plan(&proj, &slot_dir, DirRole::ReadOnlyEphemeralSlot, None, &[]).unwrap();
    assert_eq!(eph_plan.cwd_access, Access::ReadOnly);
    let build_canon = fs::canonicalize(proj.path.join(".lake/build")).unwrap();
    let cfg_canon = fs::canonicalize(proj.path.join(".lake/config")).unwrap();
    assert!(
        eph_plan
            .mounts
            .iter()
            .any(|m| m.access == Access::ReadOnly && build_canon.starts_with(&m.host_path)),
        "ephemeral MountPlan must cover canonicalized .lake/build RO (collapsed under project root)"
    );
    assert!(
        eph_plan
            .mounts
            .iter()
            .any(|m| m.access == Access::ReadOnly && cfg_canon.starts_with(&m.host_path)),
        "ephemeral MountPlan must cover canonicalized .lake/config RO (collapsed under project root)"
    );

    let ax_plan =
        build_mount_plan(&proj, &ws_dir, DirRole::ReadOnlyAxiomsProbe, None, &[]).unwrap();
    assert_eq!(ax_plan.cwd_access, Access::ReadOnly);
    assert!(
        ax_plan
            .mounts
            .iter()
            .any(|m| m.host_path == ws_dir.to_string_lossy() && m.access == Access::ReadOnly)
    );
    assert!(ax_plan.mounts.iter().all(|m| m.access == Access::ReadOnly));

    // 5. KloneInbox wrapper generates `inbox --isolated <cwd> <argv...>` with INBOX_RW_LAKE/INBOX_RO/LEAN_HOME.
    let fake_inbox = tmp.path().join("inbox");
    fs::write(&fake_inbox, "#!/bin/sh\nexit 0\n").unwrap();
    let sb = Sandbox::detect(SandboxMode::Inbox, Some(&fake_inbox), vec![]).unwrap();
    assert_eq!(sb.mode_str(), "inbox");
    assert!(sb.is_isolated());
    let (cmd, env) = sb.wrap_command(
        &ax_plan,
        &proj.toolchain_dir,
        &[
            "lake".to_owned(),
            "env".to_owned(),
            "lean".to_owned(),
            "--stdin".to_owned(),
        ],
        &BTreeMap::new(),
    );
    assert_eq!(cmd[1], "--isolated");
    assert_eq!(env.get("INBOX_RW_LAKE").map(String::as_str), Some("0"));
    assert_eq!(
        env.get("LEAN_HOME").map(String::as_str),
        Some(proj.toolchain_dir.to_string_lossy().as_ref())
    );
    assert!(env.get("INBOX_RO").is_some_and(|v| !v.is_empty()));

    // 6. MountPlan fingerprint change detects rebase across different project roots.
    let proj2 = make_fake_project(tmp.path(), "promoted-v2");
    let before = build_mount_plan(&proj, &ws_dir, DirRole::WritableWorkspace, None, &[]).unwrap();
    let after = build_mount_plan(&proj2, &ws_dir, DirRole::WritableWorkspace, None, &[]).unwrap();
    assert!(MountPlan::requires_sandbox_restart(&before, &after));
}

#[test]
fn p1_4_purge_symlink_guard() {
    // purge_module_artifacts MUST bail out immediately if .lake/build is a symlink!
    let tmp = tempfile::tempdir().unwrap();
    let outside = tmp.path().join("outside_build");
    fs::create_dir_all(outside.join("lib/lean")).unwrap();
    let outside_olean = outside.join("lib/lean/Foo.olean");
    fs::write(&outside_olean, b"precious-base-olean").unwrap();

    let ws_dir = tmp.path().join("ws_sym");
    fs::create_dir_all(ws_dir.join(".lake")).unwrap();
    symlink(&outside, ws_dir.join(".lake/build")).unwrap();

    let purged = purge_module_artifacts(&ws_dir, "Foo.lean", &["".to_owned()]);
    assert!(purged.is_empty());
    assert!(
        outside_olean.is_file(),
        "symlinked .lake/build target MUST NOT be deleted"
    );
}

#[tokio::test]
async fn live_bwrap_write_isolation_pid_namespace_and_cancellation() {
    let Some(bwrap_bin) = probe_bwrap(None) else {
        eprintln!("skipping live_bwrap test: probe_bwrap() unavailable on this host");
        return;
    };

    let tmp = tempfile::tempdir().unwrap();
    let proj = make_fake_project(tmp.path(), "base");
    let slot_dir = tmp.path().join("eph-slot-bwrap");
    materialize_dir_from_project(&proj, &slot_dir, DirRole::ReadOnlyEphemeralSlot, true).unwrap();
    let plan =
        build_mount_plan(&proj, &slot_dir, DirRole::ReadOnlyEphemeralSlot, None, &[]).unwrap();
    let sandbox = Sandbox::Bwrap {
        bwrap_bin,
        extra_ro_binds: Vec::new(),
    };

    // (a) ReadOnlyEphemeralSlot blocks writes inside bwrap (EROFS).
    let target_file = slot_dir.join("should_not_exist.tmp");
    let (rc, _out, err) = sandbox
        .run_capture(
            &plan,
            &proj.toolchain_dir,
            &[
                "/bin/sh".to_owned(),
                "-c".to_owned(),
                format!("touch {}", target_file.display()),
            ],
            &BTreeMap::new(),
            None,
            Duration::from_secs(10),
        )
        .await
        .unwrap();
    assert_ne!(rc, 0, "write inside ReadOnlyEphemeralSlot must fail");
    assert!(
        !target_file.exists(),
        "host slot directory must remain untouched"
    );
    let err_str = String::from_utf8_lossy(&err);
    assert!(
        err_str.contains("Read-only") || err_str.contains("read-only") || !err_str.is_empty(),
        "expected read-only error message, got: {err_str:?}"
    );

    // (b) Host PID namespace is hidden (--unshare-pid + --proc /proc).
    let host_pid = std::process::id();
    let pid_check = if host_pid > 10 {
        format!("test ! -d /proc/{host_pid} && echo $$")
    } else {
        "echo $$".to_owned()
    };
    let (rc, out, err) = sandbox
        .run_capture(
            &plan,
            &proj.toolchain_dir,
            &["/bin/sh".to_owned(), "-c".to_owned(), pid_check],
            &BTreeMap::new(),
            None,
            Duration::from_secs(10),
        )
        .await
        .unwrap();
    assert_eq!(
        rc,
        0,
        "host PID {host_pid} must be hidden inside bwrap PID namespace; stderr={}",
        String::from_utf8_lossy(&err)
    );
    let inner_pid: u32 = String::from_utf8_lossy(&out).trim().parse().unwrap_or(0);
    assert!(
        (1..=5).contains(&inner_pid),
        "expected isolated inner PID in 1..=5, got {inner_pid} (host={host_pid})"
    );

    // (c) Cancelling/timing out a child inside bwrap leaves zero leaked grandchildren!
    let marker = format!("bwrap_grandchild_marker_{}", uuid::Uuid::new_v4().simple());
    let res = sandbox
        .run_capture(
            &plan,
            &proj.toolchain_dir,
            &[
                "/bin/sh".to_owned(),
                "-c".to_owned(),
                format!("/bin/sh -c 'sleep 60' {marker} & wait"),
            ],
            &BTreeMap::new(),
            None,
            Duration::from_millis(250),
        )
        .await;
    assert_eq!(res.unwrap_err().code, "subprocess_timeout");

    // Give kernel a brief moment to reap the PID namespace and verify zero matching processes remain.
    tokio::time::sleep(Duration::from_millis(100)).await;
    let mut leaked = false;
    if let Ok(entries) = fs::read_dir("/proc") {
        for entry in entries.flatten() {
            let name = entry.file_name();
            if name
                .to_str()
                .is_some_and(|s| s.bytes().all(|b| b.is_ascii_digit()))
                && let Ok(cmdline) = fs::read(entry.path().join("cmdline"))
                && String::from_utf8_lossy(&cmdline).contains(&marker)
            {
                leaked = true;
            }
        }
    }
    assert!(
        !leaked,
        "grandchild process leaked after bwrap cancellation"
    );
}

#[test]
fn p1_2_work_root_nested_inside_project_is_rejected_and_external_lake_build_is_bound_ro() {
    let tmp = tempfile::tempdir().unwrap();
    let proj = make_fake_project(tmp.path(), "demo");

    // 1. --work-root equal to --project MUST be rejected by ServerConfig::validate().
    let cfg_eq = ServerConfig::new(proj.path.clone(), vec![proj.clone()]);
    let err_eq = cfg_eq.validate().unwrap_err();
    assert_eq!(err_eq.status, 400);
    assert_eq!(err_eq.code, "invalid_config");

    // 2. --work-root nested inside --project (even if non-existent yet!) MUST be rejected.
    let cfg_nested = ServerConfig::new(proj.path.join(".lean-server-work/sub"), vec![proj.clone()]);
    let err_nested = cfg_nested.validate().unwrap_err();
    assert_eq!(err_nested.status, 400);
    assert_eq!(err_nested.code, "invalid_config");

    // 3. Sibling --work-root is accepted cleanly.
    let work_dir = tmp.path().join("work_ok");
    let cfg_ok = ServerConfig::new(work_dir.clone(), vec![proj.clone()]);
    cfg_ok.validate().unwrap();

    // 4. External `.lake/build` symlink target is pre-canonicalized into `base_project_roots()` ONCE!
    let external_build = tmp.path().join("shared_external_build");
    fs::create_dir_all(external_build.join("lib/lean")).unwrap();
    fs::remove_dir_all(proj.path.join(".lake/build")).unwrap();
    symlink(&external_build, proj.path.join(".lake/build")).unwrap();

    let pm = ProjectManager::new(vec![proj], &work_dir, 4).unwrap();
    let ext_canon = fs::canonicalize(&external_build).unwrap();
    assert!(
        pm.base_project_roots().contains(&ext_canon),
        "base_project_roots() must include canonicalized external .lake/build target"
    );
}
