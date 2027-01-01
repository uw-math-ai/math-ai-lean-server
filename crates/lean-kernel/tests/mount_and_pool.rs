use lean_kernel::mount::{
    Access, CopyMode, DirRole, LakeSubdirStrategy, LinkMode, MountPlan, MountPlanSpec,
};
use lean_kernel::pool_state::{
    AcquireAction, CloseFileAction, EphemeralAffinityState, LspPoolState,
};
use lean_kernel::types::{SessionGen, sha256_hex};
use std::collections::BTreeMap;

#[test]
fn mount_plan_enforces_role_invariants_and_fingerprint_restart() {
    let eph_pol = DirRole::ReadOnlyEphemeralSlot.materialization_policy();
    assert_eq!(eph_pol.cwd_access, Access::ReadOnly);
    assert_eq!(eph_pol.lake_packages, LinkMode::ReadOnlySymlink);
    assert_eq!(eph_pol.lake_build, LakeSubdirStrategy::ReadOnlySymlink);
    assert_eq!(eph_pol.seeded_sources, CopyMode::CopyNoHardlink);

    let ws_pol = DirRole::WritableWorkspace.materialization_policy();
    assert_eq!(ws_pol.cwd_access, Access::ReadWrite);
    assert_eq!(ws_pol.lake_packages, LinkMode::ReadOnlySymlink);
    assert_eq!(ws_pol.lake_build, LakeSubdirStrategy::CowCopy);
    assert_eq!(ws_pol.lake_config, LakeSubdirStrategy::CowCopy);
    assert_eq!(ws_pol.seeded_sources, CopyMode::CopyNoHardlink);

    let eph_plan = MountPlan::build(MountPlanSpec {
        role: DirRole::ReadOnlyEphemeralSlot,
        cwd: "/work/ephemeral/p/slot-0".into(),
        toolchain_dir: "/opt/lean".into(),
        project_root: Some("/layers/base".into()),
        promoted_layers_root: None,
        lake_packages_resolved: Some("/layers/base/.lake/packages".into()),
        scratch_dir: None,
        extra_ro_binds: vec![],
        extra_rw_binds: vec![],
    })
    .unwrap();
    assert_eq!(eph_plan.cwd_access, Access::ReadOnly);
    assert!(eph_plan.mounts.iter().all(|m| m.access == Access::ReadOnly));

    // Attempting to RW-mount the ephemeral slot cwd must fail!
    let bad_eph = MountPlan::build(MountPlanSpec {
        role: DirRole::ReadOnlyEphemeralSlot,
        cwd: "/work/ephemeral/p/slot-0".into(),
        toolchain_dir: "/opt/lean".into(),
        project_root: None,
        promoted_layers_root: None,
        lake_packages_resolved: None,
        scratch_dir: None,
        extra_ro_binds: vec![],
        extra_rw_binds: vec!["/work/ephemeral/p/slot-0".into()],
    });
    assert_eq!(bad_eph.unwrap_err().status, 400);

    // Axioms probe works with scratch_dir: None (--stdin, zero RW mounts!) as well as optional scratch_dir.
    assert!(
        !DirRole::ReadOnlyAxiomsProbe
            .materialization_policy()
            .separate_scratch_rw
    );
    let ax_stdin_plan = MountPlan::build(MountPlanSpec {
        role: DirRole::ReadOnlyAxiomsProbe,
        cwd: "/work/ws/w1".into(),
        toolchain_dir: "/opt/lean".into(),
        project_root: Some("/layers/base".into()),
        promoted_layers_root: None,
        lake_packages_resolved: None,
        scratch_dir: None,
        extra_ro_binds: vec![],
        extra_rw_binds: vec![],
    })
    .unwrap();
    assert_eq!(ax_stdin_plan.cwd_access, Access::ReadOnly);
    assert!(
        ax_stdin_plan
            .mounts
            .iter()
            .all(|m| m.access == Access::ReadOnly)
    );

    let ax_plan = MountPlan::build(MountPlanSpec {
        role: DirRole::ReadOnlyAxiomsProbe,
        cwd: "/work/ws/w1".into(),
        toolchain_dir: "/opt/lean".into(),
        project_root: Some("/layers/base".into()),
        promoted_layers_root: None,
        lake_packages_resolved: Some("/layers/base/.lake/packages".into()),
        scratch_dir: Some("/work/scratch/ax-1".into()),
        extra_ro_binds: vec![],
        extra_rw_binds: vec![],
    })
    .unwrap();
    assert_eq!(ax_plan.cwd_access, Access::ReadOnly);
    assert!(
        ax_plan
            .mounts
            .iter()
            .any(|m| m.host_path == "/work/scratch/ax-1" && m.access == Access::ReadWrite)
    );

    // Rebase changing `.lake/packages` must flip mount_fingerprint and require sandbox restart!
    let ws_before = MountPlan::build(MountPlanSpec {
        role: DirRole::WritableWorkspace,
        cwd: "/work/ws/w1".into(),
        toolchain_dir: "/opt/lean".into(),
        project_root: Some("/layers/v1".into()),
        promoted_layers_root: None,
        lake_packages_resolved: Some("/layers/v1/.lake/packages".into()),
        scratch_dir: None,
        extra_ro_binds: vec![],
        extra_rw_binds: vec![],
    })
    .unwrap();

    let ws_same = ws_before.clone();
    assert!(!MountPlan::requires_sandbox_restart(&ws_before, &ws_same));

    let ws_after = MountPlan::build(MountPlanSpec {
        role: DirRole::WritableWorkspace,
        cwd: "/work/ws/w1".into(),
        toolchain_dir: "/opt/lean".into(),
        project_root: Some("/layers/v1".into()),
        promoted_layers_root: None,
        lake_packages_resolved: Some("/layers/v2/.lake/packages".into()),
        scratch_dir: None,
        extra_ro_binds: vec![],
        extra_rw_binds: vec![],
    })
    .unwrap();
    assert_ne!(ws_before.mount_fingerprint(), ws_after.mount_fingerprint());
    assert!(MountPlan::requires_sandbox_restart(&ws_before, &ws_after));

    // Verify pure bwrap argument generation.
    let mut env = BTreeMap::new();
    env.insert("LEAN_NUM_THREADS".into(), "2".into());
    let args = ws_before.to_bwrap_args(
        "bwrap",
        &["/usr", "/lib"],
        &env,
        &["lake".into(), "serve".into()],
    );
    assert_eq!(args[0], "bwrap");
    assert!(args.contains(&"--unshare-net".to_owned()));
    assert!(args.contains(&"--unshare-pid".to_owned()));
    assert!(
        !args.contains(&"--new-session".to_owned()),
        "pre_exec already calls setsid(); --new-session must not be passed"
    );
    assert!(
        args.windows(3)
            .any(|w| w == ["--ro-bind", "/opt/lean", "/opt/lean"])
    );
    assert!(
        args.windows(3)
            .any(|w| w == ["--bind", "/work/ws/w1", "/work/ws/w1"])
    );
    assert!(args.ends_with(&[
        "--chdir".into(),
        "/work/ws/w1".into(),
        "--".into(),
        "lake".into(),
        "serve".into()
    ]));
}

#[test]
fn lsp_pool_lru_eviction_and_session_gen_fencing() {
    let mut pool = LspPoolState::new(2);

    let g1 = match pool.acquire_decision("ws-a", 100) {
        AcquireAction::SpawnNew {
            session_gen,
            evict_victim: None,
        } => session_gen,
        other => panic!("unexpected: {other:?}"),
    };
    assert!(pool.is_current_gen("ws-a", g1));
    assert_eq!(pool.acquire_decision("ws-a", 110), AcquireAction::WaitBusy);

    let g2 = match pool.acquire_decision("ws-b", 120) {
        AcquireAction::SpawnNew {
            session_gen,
            evict_victim: None,
        } => session_gen,
        other => panic!("unexpected: {other:?}"),
    };
    assert_eq!(pool.acquire_decision("ws-c", 130), AcquireAction::WaitBusy);

    // Release ws-a (older) and ws-b (newer).
    assert!(pool.release("ws-a", g1, 200, false));
    assert!(pool.release("ws-b", g2, 250, false));
    assert_eq!(pool.stats(), (2, 0));

    // Acquiring ws-c must evict LRU idle victim ws-a.
    let g3 = match pool.acquire_decision("ws-c", 300) {
        AcquireAction::SpawnNew {
            session_gen,
            evict_victim: Some((victim, vgen)),
        } => {
            assert_eq!(victim, "ws-a");
            assert_eq!(vgen, g1);
            session_gen
        }
        other => panic!("unexpected: {other:?}"),
    };
    assert!(!pool.is_current_gen("ws-a", g1));
    assert!(!pool.release("ws-a", g1, 310, false)); // Stale release ignored!

    // Reuse warm ws-b.
    assert_eq!(
        pool.acquire_decision("ws-b", 320),
        AcquireAction::ReuseWarm { session_gen: g2 }
    );
    assert!(pool.update_pss("ws-b", g2, 500_000));
    assert!(pool.update_pss("ws-c", g3, 1_500_000));
    assert!(pool.release("ws-b", g2, 330, false));
    assert!(pool.release("ws-c", g3, 340, false));

    let largest = pool.evict_largest_idle().unwrap();
    assert_eq!(largest, ("ws-c".to_owned(), g3, 1_500_000));

    let stale = pool.evict_idle_older_than(10_000, 5_000);
    assert_eq!(stale, vec![("ws-b".to_owned(), g2)]);
    assert_eq!(pool.stats(), (0, 0));
}

#[test]
fn ephemeral_affinity_four_tiers_and_close_fencing() {
    let mut aff = EphemeralAffinityState::new(4);
    let h_math = sha256_hex(b"import Mathlib");
    let h_init = sha256_hex(b"import Init");
    let c_v1 = sha256_hex(b"import Mathlib\ntheorem t1 : True := trivial");
    let c_v2 = sha256_hex(b"import Mathlib\ntheorem t2 : True := trivial");
    let c_other = sha256_hex(b"import Init\ntheorem t3 : True := trivial");

    // Populate slots:
    // slot 0: other file with h_math (Tier 3 candidate)
    // slot 1: Scratch.lean with h_math + c_v2 (Tier 2 candidate for Scratch.lean + c_v1)
    // slot 2: Scratch.lean with h_math + c_v1 (Tier 1 exact match!)
    // slot 3: empty LRU (Tier 4 candidate)
    let g0 = aff.acquire_slot(0, 10).unwrap();
    assert!(aff.record_open_file(0, g0, "Other.lean".into(), c_v2.clone(), h_math.clone()));
    aff.release_slot(0, 11);

    let g1 = aff.acquire_slot(1, 20).unwrap();
    assert!(aff.record_open_file(1, g1, "Scratch.lean".into(), c_v2.clone(), h_math.clone()));
    aff.release_slot(1, 21);

    let g2 = aff.acquire_slot(2, 30).unwrap();
    assert!(aff.record_open_file(2, g2, "Scratch.lean".into(), c_v1.clone(), h_math.clone()));
    aff.release_slot(2, 31);

    // Tier 1: exact (file, content) -> slot 2
    assert_eq!(aff.pick_idle_slot("Scratch.lean", &c_v1, &h_math), Some(2));

    // Make slot 2 busy -> Tier 2: same (file, header) -> slot 1
    assert!(aff.acquire_slot(2, 40).is_some());
    assert_eq!(aff.pick_idle_slot("Scratch.lean", &c_v1, &h_math), Some(1));

    // Make slot 1 busy -> Tier 3: any open file matching header -> slot 0
    assert!(aff.acquire_slot(1, 41).is_some());
    assert_eq!(aff.pick_idle_slot("Scratch.lean", &c_v1, &h_math), Some(0));

    // Unrelated header -> Tier 4: LRU idle slot -> slot 3 (never used yet, lowest lru_seq)
    assert_eq!(aff.pick_idle_slot("Fresh.lean", &c_other, &h_init), Some(3));

    // SessionGen fencing on close callbacks (kills P0-2 by construction):
    assert_eq!(
        aff.can_unlink_on_close(0, g0, "Other.lean", false),
        CloseFileAction::UnlinkAndPrune
    );
    assert_eq!(
        aff.can_unlink_on_close(0, g0, "Base/File.lean", true),
        CloseFileAction::RestoreFromBase
    );

    // Evict/restart slot 0 -> generation advances; stale callback from g0 MUST be ignored!
    let g0_next = g0.next();
    assert!(aff.reset_slot_session(0, g0_next));
    assert_eq!(
        aff.can_unlink_on_close(0, g0, "Other.lean", false),
        CloseFileAction::IgnoreStaleGen
    );
    assert_eq!(
        aff.can_unlink_on_close(0, g0, "Base/File.lean", true),
        CloseFileAction::IgnoreStaleGen
    );
    assert_eq!(
        aff.can_unlink_on_close(0, g0_next, "Other.lean", false),
        CloseFileAction::UnlinkAndPrune
    );
    assert_eq!(
        aff.can_unlink_on_close(99, SessionGen::new(1), "X.lean", false),
        CloseFileAction::IgnoreStaleGen
    );
}

#[test]
fn mount_plan_rejects_rw_overlap_and_pool_handles_recycle_and_busy_evict() {
    // WritableWorkspace must reject RW overlap with project_root or lake_packages_resolved.
    assert_eq!(
        MountPlan::build(MountPlanSpec {
            role: DirRole::WritableWorkspace,
            cwd: "/work/ws/w1".into(),
            toolchain_dir: "/opt/lean".into(),
            project_root: Some("/layers/base".into()),
            promoted_layers_root: None,
            lake_packages_resolved: Some("/layers/base/.lake/packages".into()),
            scratch_dir: None,
            extra_ro_binds: vec![],
            extra_rw_binds: vec!["/layers/base/sub".into()],
        })
        .unwrap_err()
        .status,
        400
    );

    // ReadOnlyAxiomsProbe must reject scratch_dir nested inside read-only cwd.
    assert_eq!(
        MountPlan::build(MountPlanSpec {
            role: DirRole::ReadOnlyAxiomsProbe,
            cwd: "/work/ws/w1".into(),
            toolchain_dir: "/opt/lean".into(),
            project_root: None,
            promoted_layers_root: None,
            lake_packages_resolved: None,
            scratch_dir: Some("/work/ws/w1/scratch".into()),
            extra_ro_binds: vec![],
            extra_rw_binds: vec![],
        })
        .unwrap_err()
        .status,
        400
    );

    let mut pool = LspPoolState::new(2);
    let g1 = match pool.acquire_decision("w1", 10) {
        AcquireAction::SpawnNew { session_gen, .. } => session_gen,
        other => panic!("unexpected: {other:?}"),
    };
    // Cannot evict busy session when only_if_idle = true; can force-evict when false.
    assert_eq!(pool.evict("w1", true), None);
    assert_eq!(pool.evict("w1", false), Some(g1));
    assert!(!pool.is_current_gen("w1", g1));

    // Releasing with needs_recycle = true removes the session immediately.
    let g2 = match pool.acquire_decision("w1", 20) {
        AcquireAction::SpawnNew { session_gen, .. } => session_gen,
        other => panic!("unexpected: {other:?}"),
    };
    assert_ne!(g1, g2);
    assert!(pool.release("w1", g2, 30, true));
    assert!(!pool.is_current_gen("w1", g2));
    assert_eq!(pool.stats(), (0, 0));
}

#[test]
fn mount_plan_hardening_normalizes_slashes_rejects_dotdot_and_protects_extra_ro() {
    // Collapses `//` and trailing slashes.
    let plan = MountPlan::build(MountPlanSpec {
        role: DirRole::WritableWorkspace,
        cwd: "/work//ws///w1/".into(),
        toolchain_dir: "/opt//lean/".into(),
        project_root: Some("/layers//base/".into()),
        promoted_layers_root: None,
        lake_packages_resolved: None,
        scratch_dir: None,
        extra_ro_binds: vec!["/extra//ro/".into()],
        extra_rw_binds: vec![],
    })
    .unwrap();
    assert_eq!(plan.cwd, "/work/ws/w1");
    assert!(
        plan.mounts
            .iter()
            .any(|m| m.host_path == "/extra/ro" && m.access == Access::ReadOnly)
    );

    // Rejects `.` and `..` segments.
    for bad in ["/work/ws/../escape", "/work/./ws/w1"] {
        let err = MountPlan::build(MountPlanSpec {
            role: DirRole::WritableWorkspace,
            cwd: bad.into(),
            toolchain_dir: "/opt/lean".into(),
            project_root: None,
            promoted_layers_root: None,
            lake_packages_resolved: None,
            scratch_dir: None,
            extra_ro_binds: vec![],
            extra_rw_binds: vec![],
        })
        .unwrap_err();
        assert_eq!(err.status, 400);
        assert_eq!(err.code, "invalid_mount_path");
    }

    // Protects `extra_ro_binds` from overlapping RW mounts.
    let err = MountPlan::build(MountPlanSpec {
        role: DirRole::WritableWorkspace,
        cwd: "/work/ws/w1".into(),
        toolchain_dir: "/opt/lean".into(),
        project_root: None,
        promoted_layers_root: None,
        lake_packages_resolved: None,
        scratch_dir: None,
        extra_ro_binds: vec!["/shared/ro".into()],
        extra_rw_binds: vec!["/shared/ro/sub".into()],
    })
    .unwrap_err();
    assert_eq!(err.status, 400);
    assert_eq!(err.code, "mount_access_violation");
}

#[test]
fn mount_plan_promoted_layers_root_keeps_fingerprint_invariant_across_rebases() {
    let before = MountPlan::build(MountPlanSpec {
        role: DirRole::WritableWorkspace,
        cwd: "/work/ws/w1".into(),
        toolchain_dir: "/opt/lean".into(),
        project_root: Some("/var/lib/lean/promoted/layer-1".into()),
        promoted_layers_root: Some("/var/lib/lean/promoted".into()),
        lake_packages_resolved: Some("/repos/base/.lake/packages".into()),
        scratch_dir: None,
        extra_ro_binds: vec![],
        extra_rw_binds: vec![],
    })
    .unwrap();

    let after = MountPlan::build(MountPlanSpec {
        role: DirRole::WritableWorkspace,
        cwd: "/work/ws/w1".into(),
        toolchain_dir: "/opt/lean".into(),
        project_root: Some("/var/lib/lean/promoted/layer-2".into()),
        promoted_layers_root: Some("/var/lib/lean/promoted".into()),
        lake_packages_resolved: Some("/repos/base/.lake/packages".into()),
        scratch_dir: None,
        extra_ro_binds: vec![],
        extra_rw_binds: vec![],
    })
    .unwrap();

    assert_eq!(before.mount_fingerprint(), after.mount_fingerprint());
    assert!(!MountPlan::requires_sandbox_restart(&before, &after));
    assert!(
        before
            .mounts
            .iter()
            .any(|m| m.host_path == "/var/lib/lean/promoted" && m.access == Access::ReadOnly)
    );
    assert!(
        !before
            .mounts
            .iter()
            .any(|m| m.host_path == "/var/lib/lean/promoted/layer-1")
    );

    // RW mount overlapping `promoted_layers_root` must be rejected.
    let err = MountPlan::build(MountPlanSpec {
        role: DirRole::WritableWorkspace,
        cwd: "/work/ws/w1".into(),
        toolchain_dir: "/opt/lean".into(),
        project_root: None,
        promoted_layers_root: Some("/var/lib/lean/promoted".into()),
        lake_packages_resolved: None,
        scratch_dir: None,
        extra_ro_binds: vec![],
        extra_rw_binds: vec!["/var/lib/lean/promoted/layer-1".into()],
    })
    .unwrap_err();
    assert_eq!(err.status, 400);
    assert_eq!(err.code, "mount_access_violation");
}

#[test]
fn p1_2_mount_plan_collapses_nested_extra_ro_binds_for_rebase_invariance() {
    let before = MountPlan::build(MountPlanSpec {
        role: DirRole::WritableWorkspace,
        cwd: "/work/ws/w1".into(),
        toolchain_dir: "/opt/lean".into(),
        project_root: Some("/work/promoted-layers/layer1".into()),
        promoted_layers_root: Some("/work/promoted-layers".into()),
        lake_packages_resolved: Some("/repos/base/.lake/packages".into()),
        scratch_dir: None,
        extra_ro_binds: vec![
            "/repos/base".into(),
            "/work/promoted-layers/layer1/.lake/build".into(),
            "/work/promoted-layers/layer1/.lake/config".into(),
            "/repos/base/.lake/build".into(),
        ],
        extra_rw_binds: vec![],
    })
    .unwrap();

    let after = MountPlan::build(MountPlanSpec {
        role: DirRole::WritableWorkspace,
        cwd: "/work/ws/w1".into(),
        toolchain_dir: "/opt/lean".into(),
        project_root: Some("/work/promoted-layers/layer2".into()),
        promoted_layers_root: Some("/work/promoted-layers".into()),
        lake_packages_resolved: Some("/repos/base/.lake/packages".into()),
        scratch_dir: None,
        extra_ro_binds: vec![
            "/repos/base".into(),
            "/work/promoted-layers/layer2/.lake/build".into(),
        ],
        extra_rw_binds: vec![],
    })
    .unwrap();

    assert_eq!(
        before.mount_fingerprint(),
        after.mount_fingerprint(),
        "nested RO binds under /work/promoted-layers or /repos/base must collapse so rebase fingerprint is 100% invariant"
    );
    assert!(!MountPlan::requires_sandbox_restart(&before, &after));
    assert!(
        !before.mounts.iter().any(|m| m.host_path.contains("layer1")),
        "nested layer1 child mount must be collapsed into /work/promoted-layers"
    );
}

#[test]
fn p1_3_maintenance_acquire_release_preserves_last_used_and_lru_order() {
    let mut pool = LspPoolState::new(4);
    let g_a = match pool.acquire_decision("ws-a", 100) {
        AcquireAction::SpawnNew { session_gen, .. } => session_gen,
        other => panic!("unexpected: {other:?}"),
    };
    assert!(pool.release("ws-a", g_a, 100, false));
    let g_b = match pool.acquire_decision("ws-b", 200) {
        AcquireAction::SpawnNew { session_gen, .. } => session_gen,
        other => panic!("unexpected: {other:?}"),
    };
    assert!(pool.release("ws-b", g_b, 200, false));

    let before_a = pool.entry("ws-a").unwrap().clone();
    let before_b = pool.entry("ws-b").unwrap().clone();
    assert!(before_a.lru_seq < before_b.lru_seq);

    // Maintenance cycle on ws-a MUST preserve exact `last_used_ms` and `lru_seq`!
    let mgen = pool.acquire_for_maintenance("ws-a").unwrap();
    assert_eq!(mgen, g_a);
    assert!(pool.release_preserving_lru("ws-a", mgen, false));

    let after_a = pool.entry("ws-a").unwrap();
    assert_eq!(after_a.last_used_ms, before_a.last_used_ms);
    assert_eq!(after_a.lru_seq, before_a.lru_seq);
    assert!(after_a.lru_seq < pool.entry("ws-b").unwrap().lru_seq);

    // ws-a properly ages out at TTL without being kept alive forever by maintenance ticks.
    let stale = pool.evict_idle_older_than(250, 120);
    assert_eq!(stale, vec![("ws-a".to_owned(), g_a)]);
}

#[test]
fn p1_4_pick_idle_shared_slot_hits_tier1_on_slot1_without_thrashing_slot0() {
    let mut aff = EphemeralAffinityState::new(3);
    let h_a = sha256_hex(b"import CFSG.A");
    let h_b = sha256_hex(b"import CFSG.B");
    let c_a = sha256_hex(b"import CFSG.A\ntheorem a : True := trivial");
    let c_b = sha256_hex(b"import CFSG.B\ntheorem b : True := trivial");
    let c_b2 = sha256_hex(b"import CFSG.B\ntheorem b2 : True := trivial");

    // Slot 0 holds CFSG/__ls_slot_0.lean with header A.
    let g0 = aff.acquire_slot(0, 10).unwrap();
    assert!(aff.record_open_file(
        0,
        g0,
        "CFSG/__ls_slot_0.lean".into(),
        c_a.clone(),
        h_a.clone()
    ));
    aff.release_slot(0, 11);

    // Slot 1 holds CFSG/__ls_slot_1.lean with header B + content B.
    let g1 = aff.acquire_slot(1, 20).unwrap();
    assert!(aff.record_open_file(
        1,
        g1,
        "CFSG/__ls_slot_1.lean".into(),
        c_b.clone(),
        h_b.clone()
    ));
    aff.release_slot(1, 21);

    // Slot 2 holds OtherLib/__ls_slot_2.lean with header B (different lib_root!).
    let g2 = aff.acquire_slot(2, 30).unwrap();
    assert!(aff.record_open_file(
        2,
        g2,
        "OtherLib/__ls_slot_2.lean".into(),
        c_b.clone(),
        h_b.clone()
    ));
    aff.release_slot(2, 31);

    // Tier 1 exact match on slot 1 -> picks slot 1 without thrashing slot 0!
    assert_eq!(aff.pick_idle_shared_slot("CFSG", &c_b, &h_b), Some(1));

    // Tier 2 same header match on slot 1 (different content c_b2) -> still picks slot 1!
    assert_eq!(aff.pick_idle_shared_slot("CFSG", &c_b2, &h_b), Some(1));

    // Make slot 1 busy: Tier 3 MUST stay scoped to `CFSG/` (NOT pick slot 2's OtherLib file!),
    // so it falls through to Tier 4 LRU (slot 0, lru_seq 1 < slot 2's lru_seq)!
    assert!(aff.acquire_slot(1, 40).is_some());
    assert_eq!(aff.pick_idle_shared_slot("CFSG", &c_b2, &h_b), Some(0));

    // Coalesced picker: when slot 1 is busy with `(CFSG, h_b)` (either warming or already open),
    // another request with `(CFSG, h_b)` MUST return `None` (wait/coalesce onto slot 1) rather
    // than spawning a redundant cold worker on slot 0, while a DIFFERENT header `(CFSG, h_a)`
    // immediately picks slot 0 in parallel!
    assert_eq!(aff.pick_shared_slot_coalesced("CFSG", &c_b2, &h_b), None);
    assert_eq!(aff.pick_shared_slot_coalesced("CFSG", &c_a, &h_a), Some(0));

    // Fresh cold single-flight test: slot 0 acquires `(CFSG, h_new)` before any file is open;
    // concurrent `(CFSG, h_new)` coalesces (returns None) until slot 0 releases!
    let mut aff2 = EphemeralAffinityState::new(3);
    let h_new = sha256_hex(b"import Mathlib");
    let c_new = sha256_hex(b"import Mathlib\ntheorem x : True := trivial");
    let s0 = aff2
        .pick_shared_slot_coalesced("CFSG", &c_new, &h_new)
        .unwrap();
    assert!(
        aff2.acquire_shared_slot(s0, "CFSG", h_new.clone(), 100)
            .is_some()
    );
    assert_eq!(
        aff2.pick_shared_slot_coalesced("CFSG", &c_new, &h_new),
        None
    );
    // Distinct header STILL gets an idle slot in parallel!
    assert!(
        aff2.pick_shared_slot_coalesced("CFSG", &c_a, &h_a)
            .is_some()
    );
    aff2.release_slot(s0, 110);
    assert!(
        aff2.pick_shared_slot_coalesced("CFSG", &c_new, &h_new)
            .is_some()
    );
}

#[test]
fn heavy_prefix_invariance_and_lru_eviction_on_tier3_overflow() {
    use lean_kernel::pool_state::extract_heavy_body_prefix_sha256;

    // 1. Fixed leading prefix hash MUST stay 100% invariant when proving theorems below line 160!
    let mut base_lines: Vec<String> = vec!["import Mathlib".into(), "import P2M.Util".into()];
    for i in 0..320 {
        base_lines.push(format!("lemma helper_{i} : True := trivial"));
    }
    let v1 = base_lines.join("\n") + "\ntheorem goal1 : True := by\n  sorry\n";
    let mut v2 = v1.clone();
    for j in 0..180 {
        v2.push_str(&format!("-- proof step {j}\n"));
    }
    let p1 = extract_heavy_body_prefix_sha256(&v1).expect("heavy file");
    let p2 = extract_heavy_body_prefix_sha256(&v2).expect("heavy file");
    assert_eq!(
        p1, p2,
        "appending 180 proof lines at the bottom must not shift heavy body prefix hash"
    );

    // 2. 16 heavy files on 16 slots stay 100% sticky; 17th heavy file MUST evict LRU (slot 0), NOT MRU (slot 15)!
    let mut aff = EphemeralAffinityState::new(16);
    let h_math = sha256_hex(b"import Mathlib\nimport P2M.Util");
    let mut pfxs = Vec::new();
    for i in 0..16usize {
        let p = sha256_hex(format!("ws:ws-{i}:P2M/Sol/F{i}.lean").as_bytes());
        let c = sha256_hex(format!("v1-{i}").as_bytes());
        let idx = aff
            .pick_shared_slot_for_file("P2M", &c, &h_math, Some(&p))
            .unwrap();
        assert_eq!(idx, i, "each distinct heavy file gets its own empty slot");
        let g = aff
            .acquire_shared_slot_with_prefix(
                idx,
                "P2M",
                h_math.clone(),
                Some(p.clone()),
                100 + i as u64,
            )
            .unwrap();
        assert!(aff.record_open_file_with_prefix(
            idx,
            g,
            format!("P2M/__ls_slot_{idx}.lean"),
            c,
            h_math.clone(),
            Some(p.clone()),
        ));
        aff.release_slot(idx, 200 + i as u64);
        pfxs.push(p);
    }

    // Re-checking all 16 edited files MUST hit each file's exact sticky slot (0 evictions!).
    for (i, p) in pfxs.iter().enumerate() {
        let c_edit = sha256_hex(format!("v2-{i}").as_bytes());
        let idx = aff
            .pick_shared_slot_for_file("P2M", &c_edit, &h_math, Some(p))
            .unwrap();
        assert_eq!(idx, i, "edited heavy file {i} must stay pinned to slot {i}");
    }

    // 17th heavy file overflowing 16 occupied slots MUST evict LRU slot 0, NOT MRU slot 15!
    let p17 = sha256_hex(b"ws:ws-17:P2M/Sol/F17.lean");
    let c17 = sha256_hex(b"v1-17");
    let evicted = aff
        .pick_shared_slot_for_file("P2M", &c17, &h_math, Some(&p17))
        .unwrap();
    assert_eq!(
        evicted, 0,
        "Tier 3 fallback for overflowing heavy file must evict LRU slot 0, never MRU slot 15"
    );
}
