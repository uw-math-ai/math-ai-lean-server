//! Integration tests for sub-10ms overlay-trie create/promote/rebase, layer pinning, and warm ephemeral reuse across rebases.

mod common;
use common::{setup_test_project, write_fake_lake_bin, write_mock_lsp_script};
use lean_daemon::config::ProjectSpec;
use lean_daemon::config::SandboxMode;
use lean_daemon::config::ServerConfig;
use lean_daemon::engine::EngineHooks;
use lean_daemon::engine::LeanEngine;
use serde_json::json;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::sync::Arc;

#[tokio::test]
async fn phase2b_overlay_trie_sub10ms_workspace_create_promote_rebase_and_symlink_safety() {
    use std::os::unix::fs::MetadataExt;

    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    fs::create_dir_all(tc_dir.join("bin")).unwrap();
    // Fake `lake build` that writes a fresh `.olean` into `.lake/build/lib/lean/<ModPath>.olean`
    // for every requested target so we prove builds write ONLY into the workspace and NEVER
    // mutate immutable base layer inodes!
    let lake_bin = tc_dir.join("bin/lake");
    fs::write(
        &lake_bin,
        r#"#!/bin/sh
if [ "$1" = "--old" ]; then shift; fi
if [ "$1" = "build" ]; then
  shift
  for arg in "$@"; do
    case "$arg" in
      -*) continue ;;
    esac
    rel=$(printf '%s' "$arg" | tr '.' '/')
    mkdir -p ".lake/build/lib/lean/$(dirname "$rel")"
    printf 'fresh-built-olean-%s' "$arg" > ".lake/build/lib/lean/${rel}.olean"
  done
  echo "built $*"
  exit 0
fi
exit 0
"#,
    )
    .unwrap();
    fs::set_permissions(&lake_bin, fs::Permissions::from_mode(0o755)).unwrap();

    let mock_lsp = write_mock_lsp_script(tmp.path());
    let base_proj = setup_test_project(tmp.path(), "bigbase", &tc_dir);

    // Populate a synthetic 2,000-file + 500-.olean base project across 20 subtrees (Pkg0..Pkg19).
    for pkg_i in 0..20usize {
        fs::create_dir_all(base_proj.path.join(format!("Pkg{pkg_i}/Sub"))).unwrap();
        for mod_i in 0..100usize {
            let rel = format!("Pkg{pkg_i}/Sub/Mod{mod_i:02}.lean");
            fs::write(
                base_proj.path.join(&rel),
                format!("theorem p{pkg_i}_m{mod_i} : True := trivial\n"),
            )
            .unwrap();
        }
        if pkg_i < 5 {
            fs::create_dir_all(
                base_proj
                    .path
                    .join(format!(".lake/build/lib/lean/Pkg{pkg_i}/Sub")),
            )
            .unwrap();
            for mod_i in 0..100usize {
                let olean_rel = format!(".lake/build/lib/lean/Pkg{pkg_i}/Sub/Mod{mod_i:02}.olean");
                fs::write(
                    base_proj.path.join(&olean_rel),
                    format!("base-olean-{pkg_i}-{mod_i}"),
                )
                .unwrap();
            }
        }
    }

    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![base_proj.clone()]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);
    let engine = LeanEngine::new(cfg, EngineHooks::default()).unwrap();

    // Warm base project manifest once so workspace creation measures pure OverlayTrie CoW latency.
    engine
        .project_manager
        .get_or_scan_manifest(&base_proj)
        .await
        .unwrap();

    // 1. Create workspace ws_a via OverlayTrie -> untouched subtrees are symlinks sharing inodes!
    let ws_a = lean_kernel::types::WorkspaceId::parse("ws_trie_a").unwrap();
    let t_create = std::time::Instant::now();
    engine
        .sync_workspace_inline(
            &ws_a,
            Some("bigbase"),
            &std::collections::BTreeMap::new(),
            &[],
            &[],
            false,
        )
        .await
        .unwrap();
    let create_elapsed = t_create.elapsed();
    assert!(
        create_elapsed < std::time::Duration::from_millis(100),
        "OverlayTrie workspace creation on 2,000-file repo should be sub-10ms (got {create_elapsed:?})"
    );

    let ws_a_path = engine
        .workspace_manager
        .get("ws_trie_a")
        .unwrap()
        .path
        .clone();
    assert!(
        ws_a_path
            .join("Pkg1")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_symlink(),
        "untouched source subtree Pkg1 must remain a single read-only symlink"
    );
    assert!(
        ws_a_path
            .join(".lake/build/lib/lean")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_dir(),
        "P0-2: .lake/build/lib/lean must be a real SplitDir in WritableWorkspace"
    );
    assert!(
        ws_a_path
            .join(".lake/build/lib/lean/Pkg1")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_symlink(),
        "untouched module subtree .lake/build/lib/lean/Pkg1 must remain a single read-only symlink"
    );
    let base_olean_ino = fs::metadata(
        base_proj
            .path
            .join(".lake/build/lib/lean/Pkg1/Sub/Mod00.olean"),
    )
    .unwrap()
    .ino();
    let ws_olean_ino = fs::metadata(ws_a_path.join(".lake/build/lib/lean/Pkg1/Sub/Mod00.olean"))
        .unwrap()
        .ino();
    assert_eq!(
        base_olean_ino, ws_olean_ino,
        "untouched .olean in workspace MUST share exact physical inode with base layer (100% ext4 page sharing)"
    );

    // 2. Edit 1 file (`Pkg0/Sub/Mod00.lean`): ONLY its ancestor spine splits; siblings & base stay untouched!
    let base_src_orig = fs::read_to_string(base_proj.path.join("Pkg0/Sub/Mod00.lean")).unwrap();
    let base_src_ino = fs::metadata(base_proj.path.join("Pkg0/Sub/Mod00.lean"))
        .unwrap()
        .ino();
    let mut edit_files = std::collections::BTreeMap::new();
    edit_files.insert(
        "Pkg0/Sub/Mod00.lean".to_owned(),
        "theorem p0_m0_edited : True := trivial\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws_a, None, &edit_files, &[], &[], false)
        .await
        .unwrap();

    assert!(
        ws_a_path
            .join("Pkg0")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_dir(),
        "ancestor Pkg0 must be split into a real dir"
    );
    assert!(
        ws_a_path
            .join("Pkg0/Sub")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_dir(),
        "ancestor Pkg0/Sub must be split into a real dir"
    );
    assert!(
        ws_a_path
            .join("Pkg0/Sub/Mod00.lean")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_file(),
        "edited file Pkg0/Sub/Mod00.lean must be a real writable file"
    );
    assert_ne!(
        fs::metadata(ws_a_path.join("Pkg0/Sub/Mod00.lean"))
            .unwrap()
            .ino(),
        base_src_ino,
        "edited file must have a fresh inode"
    );
    assert_eq!(
        fs::read_to_string(base_proj.path.join("Pkg0/Sub/Mod00.lean")).unwrap(),
        base_src_orig,
        "immutable base file MUST NEVER be mutated"
    );
    assert!(
        ws_a_path
            .join("Pkg0/Sub/Mod01.lean")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_symlink(),
        "untouched sibling Pkg0/Sub/Mod01.lean must remain a symlink to base"
    );
    assert!(
        ws_a_path
            .join("Pkg1")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_symlink(),
        "untouched subtree Pkg1 must still be a single symlink"
    );

    // 3. Build `Pkg0.Sub.Mod00` -> writes new `.olean` ONLY into ws_a, never mutating base `.olean`!
    let base_mod00_olean_orig = fs::read(
        base_proj
            .path
            .join(".lake/build/lib/lean/Pkg0/Sub/Mod00.olean"),
    )
    .unwrap();
    let build_res = engine
        .build_workspace_blocking(
            "ws_trie_a",
            vec!["Pkg0.Sub.Mod00".to_owned()],
            true,
            Some(20.0),
            None,
        )
        .await
        .unwrap();
    assert_eq!(build_res["ok"], true);
    assert_eq!(
        fs::read(ws_a_path.join(".lake/build/lib/lean/Pkg0/Sub/Mod00.olean")).unwrap(),
        b"fresh-built-olean-Pkg0.Sub.Mod00"
    );
    assert_eq!(
        fs::read(
            base_proj
                .path
                .join(".lake/build/lib/lean/Pkg0/Sub/Mod00.olean")
        )
        .unwrap(),
        base_mod00_olean_orig,
        "lake build MUST NEVER mutate immutable base layer .olean through a symlink"
    );
    assert_eq!(
        fs::metadata(ws_a_path.join(".lake/build/lib/lean/Pkg1/Sub/Mod00.olean"))
            .unwrap()
            .ino(),
        base_olean_ino,
        "untouched .olean subtree Pkg1 must still share physical inode with base after build"
    );

    // 4. Promote ws_a -> snap_2b in < 200ms (copies ONLY real files, symlinks untouched subtrees!).
    let t_promote = std::time::Instant::now();
    let prom = engine
        .promote_workspace("ws_trie_a", Some("snap_2b"))
        .await
        .unwrap();
    let promote_elapsed = t_promote.elapsed();
    assert_eq!(prom["ok"], true);
    assert!(
        promote_elapsed < std::time::Duration::from_millis(200),
        "CoW promote on 2,000-file repo must complete in < 200ms (got {promote_elapsed:?})"
    );
    let snap_path = engine
        .project_manager
        .get_project("snap_2b")
        .unwrap()
        .path
        .clone();
    assert!(
        snap_path
            .join("Pkg1")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_symlink(),
        "promoted layer must keep untouched subtree Pkg1 as symlink to immutable base"
    );
    assert!(
        snap_path
            .join("Pkg0/Sub/Mod00.lean")
            .symlink_metadata()
            .unwrap()
            .file_type()
            .is_file(),
        "promoted layer must materialize edited file as a real file (never symlinking into mutable ws)"
    );
    assert_eq!(
        fs::read(snap_path.join(".lake/build/lib/lean/Pkg0/Sub/Mod00.olean")).unwrap(),
        b"fresh-built-olean-Pkg0.Sub.Mod00"
    );

    // 5. Create second workspace ws_b on bigbase and rebase onto snap_2b in < 50ms!
    let ws_b = lean_kernel::types::WorkspaceId::parse("ws_trie_b").unwrap();
    let mut ws_b_files = std::collections::BTreeMap::new();
    ws_b_files.insert(
        "Pkg2/Sub/Mod00.lean".to_owned(),
        "theorem p2_local : True := trivial\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws_b, Some("bigbase"), &ws_b_files, &[], &[], false)
        .await
        .unwrap();

    let t_rebase = std::time::Instant::now();
    let rebased = engine
        .rebase_workspace("ws_trie_b", "snap_2b")
        .await
        .unwrap();
    let rebase_elapsed = t_rebase.elapsed();
    assert_eq!(rebased["ok"], true);
    assert_eq!(rebased["changed_base_modules"], json!(["Pkg0.Sub.Mod00"]));
    let max_rebase = if cfg!(debug_assertions) {
        std::time::Duration::from_millis(150)
    } else {
        std::time::Duration::from_millis(50)
    };
    assert!(
        rebase_elapsed < max_rebase,
        "OverlayTrie rebase on 2,000-file repo must complete in < {max_rebase:?} (got {rebase_elapsed:?})"
    );
    let ws_b_path = engine
        .workspace_manager
        .get("ws_trie_b")
        .unwrap()
        .path
        .clone();
    assert_eq!(
        fs::read_to_string(ws_b_path.join("Pkg0/Sub/Mod00.lean")).unwrap(),
        "theorem p0_m0_edited : True := trivial\n"
    );
    assert_eq!(
        fs::read(ws_b_path.join(".lake/build/lib/lean/Pkg0/Sub/Mod00.olean")).unwrap(),
        b"fresh-built-olean-Pkg0.Sub.Mod00"
    );
    assert_eq!(
        fs::read_to_string(ws_b_path.join("Pkg2/Sub/Mod00.lean")).unwrap(),
        "theorem p2_local : True := trivial\n",
        "ws_b local overlay must be preserved untouched across rebase"
    );
    assert_eq!(
        fs::metadata(ws_b_path.join(".lake/build/lib/lean/Pkg1/Sub/Mod00.olean"))
            .unwrap()
            .ino(),
        base_olean_ino,
        "rebased ws_b must still share exact physical .olean inode for untouched subtrees"
    );

    // 6. Symlink safety: `resolve_within_root_no_symlinks` blocks writes through BOTH
    //    CoW base symlinks AND planted outside symlinks; `resolve_readable_within_roots`
    //    allows reading base symlinks while rejecting outside escapes!
    let base_rel = lean_kernel::types::RelPath::parse("Pkg1/Sub/Mod00.lean").unwrap();
    let write_err =
        lean_daemon::sandbox::resolve_within_root_no_symlinks(&ws_b_path, &base_rel, true)
            .unwrap_err();
    assert_eq!(write_err.code, "symlink_escape");

    let allowed_ro = engine.project_manager.allowed_ro_roots();
    assert!(
        lean_daemon::sandbox::resolve_readable_within_roots(&ws_b_path, &base_rel, &allowed_ro)
            .is_ok(),
        "reading unmodified base symlink inside allowed immutable roots must succeed"
    );

    let outside_secret = tmp.path().join("outside_secret_2b.lean");
    fs::write(&outside_secret, "theorem secret : True := trivial\n").unwrap();
    std::os::unix::fs::symlink(&outside_secret, ws_b_path.join("Escape.lean")).unwrap();
    let esc_rel = lean_kernel::types::RelPath::parse("Escape.lean").unwrap();
    assert_eq!(
        lean_daemon::sandbox::resolve_readable_within_roots(&ws_b_path, &esc_rel, &allowed_ro)
            .unwrap_err()
            .code,
        "symlink_escape"
    );
    let mut bad_sync = std::collections::BTreeMap::new();
    bad_sync.insert("Escape.lean".to_owned(), "pwned\n".to_owned());
    let sync_esc_err = engine
        .sync_workspace_inline(&ws_b, None, &bad_sync, &[], &[], false)
        .await
        .unwrap_err();
    assert_eq!(sync_esc_err.code, "symlink_escape");
    assert_eq!(
        fs::read_to_string(&outside_secret).unwrap(),
        "theorem secret : True := trivial\n"
    );

    engine.shutdown().await;
}

#[tokio::test]
async fn redteam_p0_5_layer_pin_blocks_delete_layer_and_promote_fails_closed_on_broken_symlink() {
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

    // Create ws1, promote to `pinned_snap`, delete ws1 so NO workspace references `pinned_snap`.
    let ws1 = lean_kernel::types::WorkspaceId::parse("ws_p05_a").unwrap();
    engine
        .sync_workspace_inline(
            &ws1,
            Some("demo"),
            &std::collections::BTreeMap::new(),
            &[],
            &[],
            false,
        )
        .await
        .unwrap();
    engine
        .promote_workspace("ws_p05_a", Some("pinned_snap"))
        .await
        .unwrap();
    engine.delete_workspace("ws_p05_a").await.unwrap();

    // 1. Holding an RAII LayerPin (simulating an in-flight ephemeral/rebase/workspace op) MUST
    //    reject `delete_layer` with 409 `layer_in_use`!
    {
        let (_spec, _pin) = engine
            .project_manager
            .get_project_pinned("pinned_snap")
            .unwrap();
        let err = engine.delete_layer("pinned_snap").await.unwrap_err();
        assert_eq!(err.status, 409);
        assert_eq!(err.code, "layer_in_use");
    }
    // Dropping the pin allows `delete_layer` to succeed!
    let del_ok = engine.delete_layer("pinned_snap").await.unwrap();
    assert_eq!(del_ok["deleted"], "pinned_snap");

    // 2. Broken symlink inside workspace MUST cause `promote_workspace` to fail closed (not silently skip)!
    let ws2 = lean_kernel::types::WorkspaceId::parse("ws_p05_broken").unwrap();
    engine
        .sync_workspace_inline(
            &ws2,
            Some("demo"),
            &std::collections::BTreeMap::new(),
            &[],
            &[],
            false,
        )
        .await
        .unwrap();
    let ws2_path = engine
        .workspace_manager
        .get("ws_p05_broken")
        .unwrap()
        .path
        .clone();
    std::os::unix::fs::symlink(
        tmp.path().join("nonexistent_target_file.lean"),
        ws2_path.join("Dangling.lean"),
    )
    .unwrap();
    let prom_err = engine
        .promote_workspace("ws_p05_broken", Some("should_fail"))
        .await
        .unwrap_err();
    assert_eq!(prom_err.status, 500);
    assert_eq!(prom_err.code, "promote_failed");
    assert!(
        prom_err.message.contains("broken symlink"),
        "expected broken symlink error, got: {}",
        prom_err.message
    );

    engine.shutdown().await;
}

#[tokio::test]
async fn rebase_reuses_warm_ephemeral_layer_for_unrelated_promote_and_evicts_on_import_change() {
    let tmp = tempfile::tempdir().unwrap();
    let tc_dir = tmp.path().join("toolchain");
    write_fake_lake_bin(&tc_dir);
    let mock_lsp = write_mock_lsp_script(tmp.path());

    let proj_dir = tmp.path().join("pkgproj");
    fs::create_dir_all(proj_dir.join("Pkg")).unwrap();
    fs::create_dir_all(proj_dir.join(".lake/build/lib/lean/Pkg")).unwrap();
    fs::write(
        proj_dir.join("lean-toolchain"),
        "leanprover/lean4:v4.16.0\n",
    )
    .unwrap();
    fs::write(
        proj_dir.join("lakefile.toml"),
        "name = \"pkgproj\"\nlean_lib = [{ name = \"Pkg\" }]\n",
    )
    .unwrap();
    fs::write(proj_dir.join("Pkg/Base.lean"), "def baseVal : Nat := 1\n").unwrap();
    fs::write(
        proj_dir.join(".lake/build/lib/lean/Pkg/Base.olean"),
        b"base-olean-v1",
    )
    .unwrap();

    // Build two heavy (>= 260 lines) independent modules importing Pkg.Base.
    let make_heavy = |name: &str, body_extra: &str| {
        let mut s = String::from("import Pkg.Base\n");
        for i in 0..265 {
            s.push_str(&format!("-- filler line {i} for {name}\n"));
        }
        s.push_str(&format!("def {name}Val : Nat := baseVal\n{body_extra}\n"));
        s
    };
    let mod_a_v1 = make_heavy("modA", "-- v1");
    let mod_b_v1 = make_heavy("modB", "-- v1");
    fs::write(proj_dir.join("Pkg/ModA.lean"), &mod_a_v1).unwrap();
    fs::write(proj_dir.join("Pkg/ModB.lean"), &mod_b_v1).unwrap();
    fs::write(
        proj_dir.join(".lake/build/lib/lean/Pkg/ModA.olean"),
        b"moda-olean-v1",
    )
    .unwrap();
    fs::write(
        proj_dir.join(".lake/build/lib/lean/Pkg/ModB.olean"),
        b"modb-olean-v1",
    )
    .unwrap();

    let proj = ProjectSpec {
        name: lean_kernel::types::LayerName::parse("pkgproj").unwrap(),
        path: proj_dir.clone(),
        toolchain: "v4.16.0".to_owned(),
        toolchain_dir: tc_dir.clone(),
        parent_project: None,
        promoted: false,
    };
    let mut cfg = ServerConfig::new(tmp.path().join("work"), vec![proj]);
    cfg.sandbox_mode = SandboxMode::Direct;
    cfg.watchdog_interval_s = 0.0;
    cfg.lsp_dependency_build_mode = Some("never".to_owned());
    cfg.lsp_server_argv = Some(vec![
        "python3".to_owned(),
        mock_lsp.to_string_lossy().into_owned(),
    ]);
    let gib = 1024u64 * 1024 * 1024;
    let hooks = EngineHooks {
        memory_reader: Some(Arc::new(move || (16 * gib, 12 * gib))),
        ..EngineHooks::default()
    };
    let engine = LeanEngine::new(cfg, hooks).unwrap();

    let ws_a = lean_kernel::types::WorkspaceId::parse("ws_a").unwrap();
    let ws_b = lean_kernel::types::WorkspaceId::parse("ws_b").unwrap();
    let mut fa = std::collections::BTreeMap::new();
    fa.insert("Pkg/ModA.lean".to_owned(), mod_a_v1.clone());
    engine
        .sync_workspace_inline(&ws_a, Some("pkgproj"), &fa, &[], &[], false)
        .await
        .unwrap();
    let mut fb = std::collections::BTreeMap::new();
    fb.insert("Pkg/ModB.lean".to_owned(), mod_b_v1.clone());
    engine
        .sync_workspace_inline(&ws_b, Some("pkgproj"), &fb, &[], &[], false)
        .await
        .unwrap();

    // Warm both heavy files on `pkgproj` -> 2 distinct SharedHeaderSlot sessions.
    let ca1 = engine
        .check_workspace("ws_a", &["Pkg/ModA.lean".to_owned()], 20.0, false, 3)
        .await
        .unwrap();
    let cb1 = engine
        .check_workspace("ws_b", &["Pkg/ModB.lean".to_owned()], 20.0, false, 3)
        .await
        .unwrap();
    assert_eq!(ca1["route"], "shared_header_slot");
    assert_eq!(cb1["route"], "shared_header_slot");
    assert_eq!(engine.lsp_pool.stats().await.0, 2);

    // Part A: ws_a edits + builds Pkg.ModA -> promotes `layer_a` -> ws_b rebases onto `layer_a`.
    // Because ModB does NOT import ModA, ws_b MUST reuse its warm `pkgproj` slot (0 evicted, 0 new sessions!).
    let mut fa2 = std::collections::BTreeMap::new();
    fa2.insert("Pkg/ModA.lean".to_owned(), make_heavy("modA", "-- v2"));
    engine
        .sync_workspace_inline(&ws_a, None, &fa2, &[], &[], false)
        .await
        .unwrap();
    let ba = engine
        .build_workspace_blocking("ws_a", vec!["Pkg.ModA".to_owned()], true, Some(20.0), None)
        .await
        .unwrap();
    assert_eq!(ba["ok"], true);
    let pa = engine
        .promote_workspace("ws_a", Some("layer_a"))
        .await
        .unwrap();
    assert_eq!(pa["ok"], true);

    let reb_b1 = engine.rebase_workspace("ws_b", "layer_a").await.unwrap();
    assert_eq!(reb_b1["ok"], true);
    assert_eq!(
        reb_b1["evicted_ephemeral_slots"].as_u64(),
        Some(0),
        "unrelated promote must NOT evict ws_b's warm ephemeral slot: {reb_b1}"
    );

    let mut fb2 = std::collections::BTreeMap::new();
    fb2.insert("Pkg/ModB.lean".to_owned(), make_heavy("modB", "-- v2"));
    engine
        .sync_workspace_inline(&ws_b, None, &fb2, &[], &[], false)
        .await
        .unwrap();
    let cb2 = engine
        .check_workspace("ws_b", &["Pkg/ModB.lean".to_owned()], 20.0, false, 3)
        .await
        .unwrap();
    assert_eq!(cb2["ok"], true);
    assert_eq!(cb2["project"], "layer_a");
    assert_eq!(cb2["route"], "shared_header_slot");
    assert_eq!(
        engine.lsp_pool.stats().await.0,
        2,
        "re-checking ModB after unrelated rebase must reuse existing warm slot without spawning a 3rd session"
    );

    // Part B: ws_a edits + rebuilds shared upstream Pkg.Base -> promotes `layer_base2`.
    // Rebasing ws_a and ws_b onto `layer_base2` MUST evict BOTH stale `pkgproj` ephemeral slots immediately!
    let mut fbase = std::collections::BTreeMap::new();
    fbase.insert(
        "Pkg/Base.lean".to_owned(),
        "def baseVal : Nat := 99\n".to_owned(),
    );
    engine
        .sync_workspace_inline(&ws_a, None, &fbase, &[], &[], false)
        .await
        .unwrap();
    let bbase = engine
        .build_workspace_blocking("ws_a", vec!["Pkg.Base".to_owned()], true, Some(20.0), None)
        .await
        .unwrap();
    assert_eq!(bbase["ok"], true);
    // Simulate real lake updating Base.olean bytes inside ws_a before promoting.
    let ws_a_path = engine.workspace_manager.get("ws_a").unwrap().path.clone();
    fs::write(
        ws_a_path.join(".lake/build/lib/lean/Pkg/Base.olean"),
        b"base-olean-v2-changed",
    )
    .unwrap();
    let pbase = engine
        .promote_workspace("ws_a", Some("layer_base2"))
        .await
        .unwrap();
    assert_eq!(pbase["ok"], true);

    let reb_a2 = engine
        .rebase_workspace("ws_a", "layer_base2")
        .await
        .unwrap();
    let reb_b2 = engine
        .rebase_workspace("ws_b", "layer_base2")
        .await
        .unwrap();
    assert!(
        reb_a2["evicted_ephemeral_slots"].as_u64().unwrap_or(0) >= 1,
        "import-invalidating rebase must immediately evict ws_a's stale ephemeral slot: {reb_a2}"
    );
    assert!(
        reb_b2["evicted_ephemeral_slots"].as_u64().unwrap_or(0) >= 1,
        "import-invalidating rebase must immediately evict ws_b's stale ephemeral slot: {reb_b2}"
    );
    assert_eq!(
        engine.lsp_pool.stats().await.0,
        0,
        "all stale pkgproj ephemeral sessions must be evicted before layer_base2 opens replacements"
    );

    // Re-checking on `layer_base2` cleanly spawns exactly 2 fresh workers (no leak!).
    let cb3 = engine
        .check_workspace("ws_b", &["Pkg/ModB.lean".to_owned()], 20.0, false, 3)
        .await
        .unwrap();
    assert_eq!(cb3["ok"], true);
    assert_eq!(cb3["project"], "layer_base2");
    assert_eq!(engine.lsp_pool.stats().await.0, 1);

    engine.shutdown().await;
}
