use lean_kernel::overlay_trie::{FsOp, OverlayTrie, TrieNode};
use lean_kernel::routing::{
    WorkerRoute, is_lakefile_or_toolchain_path, route_check, route_check_guarded,
    select_invalidated_open_docs, select_invalidated_open_docs_with_own_module,
    shared_slot_relpath,
};
use lean_kernel::scheduler::{
    BuildAdmission, GIB, HostMemSnapshot, MIB, ResourceScheduler, ScheduleDecision,
    WatchdogMetrics, WorkerMetrics, gdsf_score_scaled, plan_build_threads, safety_floor_bytes,
};
use lean_kernel::types::{SessionGen, sha256_hex};
use proptest::prelude::*;
use std::collections::{BTreeMap, BTreeSet};

fn worker_strategy() -> impl Strategy<Value = WorkerMetrics> {
    (
        0usize..8,
        1u64..=10,
        0usize..12,
        128u64..=4096,
        100u64..=30_000,
        1u64..=64,
        0u64..=100_000,
        any::<bool>(),
        any::<bool>(),
    )
        .prop_map(
            |(
                sess_idx,
                gen_id,
                doc_idx,
                pss_mb,
                cold_ms,
                hits,
                last_used_ms,
                busy,
                is_primary_file,
            )| WorkerMetrics {
                session_key: format!("sess-{sess_idx}"),
                session_gen: SessionGen::new(gen_id),
                doc_uri: format!("file:///ws/Mod{doc_idx}.lean"),
                project: "proj".to_owned(),
                lib_root: "Lib".to_owned(),
                pss_bytes: pss_mb * MIB,
                cold_import_ms: cold_ms,
                hit_count: hits,
                last_used_ms,
                busy,
                is_primary_file,
            },
        )
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn proptest_scheduler_safety_floor_and_two_tier_eviction(
        boot_gb in 4u64..=64,
        avail_mb in 0u64..=32_768,
        now_ms in 100_000u64..=500_000,
        workers_raw in prop::collection::vec(worker_strategy(), 1..12),
        spawning_count in 0usize..=3,
        hard_cap in prop::option::of(1usize..=8),
    ) {
        // Real LSP sessions have unique `(session_key, doc_uri)` entries in `open_files`.
        let mut seen_docs = BTreeSet::new();
        let workers: Vec<WorkerMetrics> = workers_raw
            .into_iter()
            .filter(|w| seen_docs.insert((w.session_key.clone(), w.doc_uri.clone())))
            .collect();
        let sched = ResourceScheduler::new(boot_gb * GIB);
        let mem = HostMemSnapshot {
            total_bytes: boot_gb * GIB,
            avail_bytes: avail_mb * MIB,
            now_ms,
        };
        let decision = sched.plan_acquire(
            mem,
            "proj",
            "Lib",
            false,
            &workers,
            &[],
            spawning_count,
            hard_cap,
        );

        let required = sched.est_worker_pss("proj", "Lib");
        let floor = sched.safety_floor_bytes();
        let effective_avail = mem
            .avail_bytes
            .saturating_sub((spawning_count as u64).saturating_mul(required));

        match decision {
            ScheduleDecision::AdmitWarm => unreachable!("target_already_open_idle is false"),
            ScheduleDecision::AdmitSpawn {
                close_docs,
                planned_reclaim_bytes,
                ..
            } => {
                // Reclaim accounting matches sum of chosen victims.
                let sum_reclaim: u64 = close_docs.iter().map(|d| d.estimated_reclaim_bytes).sum();
                prop_assert_eq!(sum_reclaim, planned_reclaim_bytes);

                // Safety floor invariant holds whenever pool is non-empty!
                prop_assert!(
                    effective_avail.saturating_add(planned_reclaim_bytes)
                        >= required.saturating_add(floor)
                );

                // Hard worker cap respected when configured.
                if let Some(cap) = hard_cap {
                    prop_assert!(
                        workers
                            .len()
                            .saturating_sub(close_docs.len())
                            .saturating_add(spawning_count)
                            < cap
                    );
                }

                // Never evict when memory and cap are already comfortably satisfied.
                let cap_ok = hard_cap.is_none_or(|c| workers.len() + spawning_count < c);
                if effective_avail >= required.saturating_add(floor) && cap_ok {
                    prop_assert!(close_docs.is_empty());
                }

                // Verify victim ordering: never busy, all secondary files closed before any primary file.
                let mut seen_primary = false;
                let mut prev_primary_score = 0u128;
                let mut prev_secondary_score = 0u128;
                for victim in &close_docs {
                    let w = workers
                        .iter()
                        .find(|w| {
                            w.session_key == victim.session_key
                                && w.session_gen == victim.session_gen
                                && w.doc_uri == victim.doc_uri
                                && !w.busy
                        })
                        .expect("victim must correspond to an idle worker");
                    let score = gdsf_score_scaled(w, now_ms);
                    if w.is_primary_file {
                        seen_primary = true;
                        prop_assert!(score >= prev_primary_score);
                        prev_primary_score = score;
                    } else {
                        prop_assert!(
                            !seen_primary,
                            "secondary open file must always be evicted before any primary file"
                        );
                        prop_assert!(score >= prev_secondary_score);
                        prev_secondary_score = score;
                    }
                }

                // If any primary file was evicted, ALL idle secondary files must have been evicted first!
                if seen_primary {
                    let total_idle_secondary = workers
                        .iter()
                        .filter(|w| !w.busy && !w.is_primary_file)
                        .count();
                    let closed_secondary = close_docs
                        .iter()
                        .filter(|v| {
                            workers.iter().any(|w| {
                                w.session_key == v.session_key
                                    && w.session_gen == v.session_gen
                                    && w.doc_uri == v.doc_uri
                                    && !w.busy
                                    && !w.is_primary_file
                            })
                        })
                        .count();
                    prop_assert!(closed_secondary >= total_idle_secondary);
                }
            }
            ScheduleDecision::WaitForRelease => {
                // Must only wait if draining ALL idle workers still fails memory or cap.
                let total_idle_reclaim: u64 = workers
                    .iter()
                    .filter(|w| !w.busy)
                    .map(|w| w.pss_bytes)
                    .sum();
                let idle_count = workers.iter().filter(|w| !w.busy).count();
                let mem_ok = effective_avail.saturating_add(total_idle_reclaim)
                    >= required.saturating_add(floor);
                let cap_ok = hard_cap
                    .is_none_or(|c| workers.len() - idle_count + spawning_count < c);
                prop_assert!(!(mem_ok && cap_ok));
            }
        }
    }

    #[test]
    fn proptest_scheduler_never_evicts_when_avail_comfortably_exceeds_target(
        boot_gb in 8u64..=64,
        extra_mb in 0u64..=16_384,
        workers in prop::collection::vec(worker_strategy(), 0..10),
    ) {
        let sched = ResourceScheduler::new(boot_gb * GIB);
        let required = sched.est_worker_pss("proj", "Lib");
        let floor = sched.safety_floor_bytes();
        let mem = HostMemSnapshot {
            total_bytes: boot_gb * GIB,
            avail_bytes: required + floor + extra_mb * MIB,
            now_ms: 200_000,
        };
        let decision = sched.plan_acquire(mem, "proj", "Lib", false, &workers, &[], 0, None);
        match decision {
            ScheduleDecision::AdmitSpawn {
                close_docs,
                planned_reclaim_bytes,
                ..
            } => {
                prop_assert!(close_docs.is_empty());
                prop_assert_eq!(planned_reclaim_bytes, 0);
            }
            other => prop_assert!(false, "expected AdmitSpawn without eviction, got {other:?}"),
        }
    }

    #[test]
    fn proptest_build_admission_solo_never_deadlocks(
        boot_gb in 2u64..=64,
        avail_mb in 0u64..=16_384,
        cpus in 1usize..=64,
        est_build_mb in 256u64..=8192,
        workers in prop::collection::vec(worker_strategy(), 0..10),
    ) {
        let sched = ResourceScheduler::new(boot_gb * GIB);
        let mem = HostMemSnapshot {
            total_bytes: boot_gb * GIB,
            avail_bytes: avail_mb * MIB,
            now_ms: 200_000,
        };
        let admission = sched.plan_build_admission(
            mem,
            cpus,
            0,
            None,
            est_build_mb * MIB,
            &workers,
            &[],
        );
        match admission {
            BuildAdmission::Admit { lean_threads, .. } => {
                prop_assert!(lean_threads >= 1);
                prop_assert!(lean_threads <= cpus);
                if cpus >= 2 {
                    prop_assert!(lean_threads >= 2);
                }
            }
            BuildAdmission::Wait => prop_assert!(false, "active_builds == 0 must never deadlock"),
        }
    }

    #[test]
    fn proptest_routing_shared_header_slot_iff_disjoint_and_no_override(
        imports in prop::collection::btree_set("[A-Z][a-z]{1,4}", 0..8),
        local_mods in prop::collection::btree_set("[A-Z][a-z]{1,4}", 0..8),
        has_lakefile_override in any::<bool>(),
        non_empty_lib_root in any::<bool>(),
    ) {
        let lib_root = if non_empty_lib_root { "FLT" } else { "" };
        let hdr = sha256_hex(b"import Mathlib");
        let route = route_check(
            "ws-1",
            "layer-1",
            lib_root,
            hdr.clone(),
            &imports,
            &local_mods,
            has_lakefile_override,
        );
        let expected_shared =
            non_empty_lib_root && !has_lakefile_override && imports.is_disjoint(&local_mods);
        if expected_shared {
            prop_assert_eq!(
                route,
                WorkerRoute::SharedHeaderSlot {
                    layer_id: "layer-1".to_owned(),
                    lib_root: "FLT".to_owned(),
                    header_sha256: hdr,
                }
            );
        } else {
            prop_assert_eq!(
                route,
                WorkerRoute::WorkspaceDedicated {
                    workspace_id: "ws-1".to_owned(),
                }
            );
        }
    }
}

#[test]
fn scheduler_ewma_converges_for_cfsg_and_flt_and_respects_watchdogs() {
    let mut sched = ResourceScheduler::new(14 * GIB).with_watchdog_idle_ttl_ms(60_000);
    assert_eq!(sched.safety_floor_bytes(), 1280 * MIB);
    assert_eq!(safety_floor_bytes(1024 * MIB), 512 * MIB);
    assert_eq!(sched.est_worker_pss("cfsg", "CFSG"), 2 * GIB);

    // Sub-64 MiB noise samples must be ignored.
    sched.observe_worker_pss("cfsg", "CFSG", 32 * MIB);
    assert_eq!(sched.est_worker_pss("cfsg", "CFSG"), 2 * GIB);

    let cfsg_target = (11 * GIB) / 10; // 1.1 GiB
    let flt_target = (26 * GIB) / 10; // 2.6 GiB
    for _ in 0..24 {
        sched.observe_worker_pss("cfsg", "CFSG", cfsg_target);
        sched.observe_worker_pss("flt", "FLT", flt_target);
    }
    let cfsg_est = sched.est_worker_pss("cfsg", "CFSG");
    let flt_est = sched.est_worker_pss("flt", "FLT");
    assert!(
        cfsg_est.abs_diff(cfsg_target) < 16 * MIB,
        "CFSG EWMA {cfsg_est} did not converge near {cfsg_target}"
    );
    assert!(
        flt_est.abs_diff(flt_target) < 16 * MIB,
        "FLT EWMA {flt_est} did not converge near {flt_target}"
    );

    // Clamping bounds `[256 MiB, 8 GiB]`.
    for _ in 0..40 {
        sched.observe_worker_pss("tiny", "T", 80 * MIB);
        sched.observe_worker_pss("huge", "H", 20 * GIB);
    }
    assert_eq!(sched.est_worker_pss("tiny", "T"), 256 * MIB);
    assert_eq!(sched.est_worker_pss("huge", "H"), 8 * GIB);

    // Build thread sizing on 8 CPUs gives solo build 6..=8 threads.
    assert_eq!(plan_build_threads(8, 0, 0), 8);
    assert_eq!(plan_build_threads(8, 0, 1), 7);
    assert_eq!(plan_build_threads(8, 0, 2), 6);
    assert_eq!(plan_build_threads(8, 1, 0), 4);
    assert_eq!(plan_build_threads(1, 0, 0), 1);

    // Warm hit immediately admits without closing anything.
    assert_eq!(
        sched.plan_acquire(
            HostMemSnapshot {
                total_bytes: 14 * GIB,
                avail_bytes: 0,
                now_ms: 500_000,
            },
            "flt",
            "FLT",
            true,
            &[],
            &[],
            0,
            None,
        ),
        ScheduleDecision::AdmitWarm
    );

    // Watchdog GC: collect stale empty watchdog AND watchdog whose single open doc is closed.
    let workers = vec![WorkerMetrics {
        session_key: "ws-old".into(),
        session_gen: SessionGen::new(2),
        doc_uri: "file:///ws-old/Sec.lean".into(),
        project: "flt".into(),
        lib_root: "FLT".into(),
        pss_bytes: 2 * GIB,
        cold_import_ms: 5_000,
        hit_count: 1,
        last_used_ms: 100_000,
        busy: false,
        is_primary_file: false,
    }];
    let watchdogs = vec![
        WatchdogMetrics {
            session_key: "ws-empty-stale".into(),
            session_gen: SessionGen::new(1),
            last_used_ms: 100_000,
            open_doc_count: 0,
            busy: false,
        },
        WatchdogMetrics {
            session_key: "ws-old".into(),
            session_gen: SessionGen::new(2),
            last_used_ms: 110_000,
            open_doc_count: 1,
            busy: false,
        },
        WatchdogMetrics {
            session_key: "ws-fresh".into(),
            session_gen: SessionGen::new(3),
            last_used_ms: 480_000,
            open_doc_count: 0,
            busy: false,
        },
    ];
    let decision = sched.plan_acquire(
        HostMemSnapshot {
            total_bytes: 14 * GIB,
            avail_bytes: 2500 * MIB,
            now_ms: 500_000,
        },
        "flt",
        "FLT",
        false,
        &workers,
        &watchdogs,
        0,
        None,
    );
    match decision {
        ScheduleDecision::AdmitSpawn {
            close_docs,
            evict_watchdogs,
            planned_reclaim_bytes,
        } => {
            assert_eq!(close_docs.len(), 1);
            assert_eq!(close_docs[0].session_key, "ws-old");
            assert_eq!(planned_reclaim_bytes, 2 * GIB);
            assert_eq!(
                evict_watchdogs,
                vec![
                    ("ws-empty-stale".to_owned(), SessionGen::new(1)),
                    ("ws-old".to_owned(), SessionGen::new(2)),
                ]
            );
        }
        other => panic!("expected AdmitSpawn, got {other:?}"),
    }
}

#[test]
fn routing_selective_invalidation_and_slot_paths() {
    let mut open_docs: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    open_docs.insert(
        "FLT/WeierstrassCurve.lean".into(),
        ["FLT.WeierstrassCurve", "Mathlib.Algebra.Ring"]
            .into_iter()
            .map(str::to_owned)
            .collect(),
    );
    open_docs.insert(
        "FLT/ModularCurve.lean".into(),
        ["FLT.ModularCurve", "FLT.Shimura"]
            .into_iter()
            .map(str::to_owned)
            .collect(),
    );
    open_docs.insert(
        "FLT/Downstream.lean".into(),
        ["FLT.Downstream", "FLT.ModularCurve"]
            .into_iter()
            .map(str::to_owned)
            .collect(),
    );

    let changed: BTreeSet<String> = ["FLT.ModularCurve".to_owned()].into_iter().collect();
    let invalidated = select_invalidated_open_docs(&open_docs, &changed);
    assert_eq!(
        invalidated,
        ["FLT/ModularCurve.lean", "FLT/Downstream.lean"]
            .into_iter()
            .map(str::to_owned)
            .collect()
    );
    assert!(!invalidated.contains("FLT/WeierstrassCurve.lean"));

    // Variant with separate own_module.
    let mut open_with_own = BTreeMap::new();
    open_with_own.insert(
        "FLT/A.lean".to_owned(),
        (
            Some("FLT.A".to_owned()),
            ["Mathlib.Data.Nat".to_owned()].into_iter().collect(),
        ),
    );
    open_with_own.insert(
        "FLT/B.lean".to_owned(),
        (
            Some("FLT.B".to_owned()),
            ["FLT.A".to_owned()].into_iter().collect(),
        ),
    );
    open_with_own.insert(
        "FLT/C.lean".to_owned(),
        (
            Some("FLT.C".to_owned()),
            ["Mathlib.Data.Nat".to_owned()].into_iter().collect(),
        ),
    );
    let inv2 = select_invalidated_open_docs_with_own_module(
        &open_with_own,
        &["FLT.A".to_owned()].into_iter().collect(),
    );
    assert_eq!(
        inv2,
        ["FLT/A.lean".to_owned(), "FLT/B.lean".to_owned()]
            .into_iter()
            .collect()
    );

    // Shared slot paths & validation.
    assert_eq!(
        shared_slot_relpath("FLT", 0).unwrap().as_str(),
        "FLT/__ls_slot_0.lean"
    );
    assert_eq!(
        shared_slot_relpath(".", 3).unwrap().as_str(),
        "__ls_slot_3.lean"
    );
    assert!(shared_slot_relpath("", 0).is_err());
    assert!(shared_slot_relpath(".lake", 0).is_err());
    assert!(shared_slot_relpath(".git", 0).is_err());
    assert!(shared_slot_relpath("../escape", 0).is_err());

    assert!(is_lakefile_or_toolchain_path("lakefile.toml"));
    assert!(is_lakefile_or_toolchain_path("lakefile.lean"));
    assert!(is_lakefile_or_toolchain_path("lean-toolchain"));
    assert!(!is_lakefile_or_toolchain_path("FLT/Basic.lean"));

    // P0-1: `route_check_guarded` enforces every safety guard!
    let hdr = sha256_hex(b"import Mathlib");
    let imps: BTreeSet<String> = ["Mathlib".to_owned()].into_iter().collect();
    let local: BTreeSet<String> = BTreeSet::new();

    // All guards pass -> SharedHeaderSlot.
    assert!(matches!(
        route_check_guarded("ws-1", "base", Some("FLT"), hdr.clone(), &imps, &local, false, "never", false, true),
        WorkerRoute::SharedHeaderSlot { ref lib_root, .. } if lib_root == "FLT"
    ));
    // No matching lean_lib (None) -> WorkspaceDedicated.
    assert!(matches!(
        route_check_guarded(
            "ws-1",
            "base",
            None,
            hdr.clone(),
            &imps,
            &local,
            false,
            "never",
            false,
            true
        ),
        WorkerRoute::WorkspaceDedicated { .. }
    ));
    // dependency_build_mode != "never" -> WorkspaceDedicated.
    assert!(matches!(
        route_check_guarded(
            "ws-1",
            "base",
            Some("FLT"),
            hdr.clone(),
            &imps,
            &local,
            false,
            "once",
            false,
            true
        ),
        WorkerRoute::WorkspaceDedicated { .. }
    ));
    // Malformed import header -> WorkspaceDedicated.
    assert!(matches!(
        route_check_guarded(
            "ws-1",
            "base",
            Some("FLT"),
            hdr.clone(),
            &imps,
            &local,
            false,
            "never",
            true,
            true
        ),
        WorkerRoute::WorkspaceDedicated { .. }
    ));
    // Missing base .olean for a local transitive import -> WorkspaceDedicated.
    assert!(matches!(
        route_check_guarded(
            "ws-1",
            "base",
            Some("FLT"),
            hdr,
            &imps,
            &local,
            false,
            "never",
            false,
            false
        ),
        WorkerRoute::WorkspaceDedicated { .. }
    ));
}

#[test]
fn p0_4_scheduler_cold_busy_worker_reserve_and_max_project_pss() {
    let mut sched = ResourceScheduler::new(16 * GIB);
    sched.observe_worker_pss("proj", "Small", 512 * MIB);
    sched.observe_worker_pss("proj", "Big", 4 * GIB);
    assert_eq!(
        sched.max_est_worker_pss_for_project("proj"),
        sched.est_worker_pss("proj", "Big")
    );
    assert_eq!(sched.max_est_worker_pss_for_project("unknown"), 2 * GIB);
    // Freshly promoted layers inherit learned EWMA PSS for build admission while keeping
    // `max_est_worker_pss_for_project` strict per-project.
    assert_eq!(
        sched.est_build_pss_for_project("promoted_layer_1"),
        sched.max_est_worker_pss_for_project("proj")
    );
    // On an 8-CPU host, dynamic build admission caps concurrent builds at 2 (`(cpus / 4).clamp(1, 4)`),
    // preventing 4-way build + check CPU thrashing.
    let mem_8cpu = HostMemSnapshot {
        total_bytes: 51 * GIB,
        avail_bytes: 20 * GIB,
        now_ms: 100_000,
    };
    assert!(matches!(
        sched.plan_build_admission(mem_8cpu, 8, 1, None, 2 * GIB, &[], &[]),
        BuildAdmission::Admit { .. }
    ));
    assert!(matches!(
        sched.plan_build_admission(mem_8cpu, 8, 2, None, 2 * GIB, &[], &[]),
        BuildAdmission::Wait
    ));

    // A busy worker with `cold_import_ms == 0` and tiny current `pss_bytes` (just started
    // `didOpen`, hasn't loaded `.olean`s yet!) MUST reserve `est_worker_pss - pss_bytes`
    // so a concurrent second request cannot thundering-herd OOM!
    let cold_busy = vec![WorkerMetrics {
        session_key: "ws-1".into(),
        session_gen: SessionGen::new(1),
        doc_uri: "CFSG/A.lean".into(),
        project: "cfsg".into(),
        lib_root: "CFSG".into(),
        pss_bytes: 50 * MIB,
        cold_import_ms: 0,
        hit_count: 1,
        last_used_ms: 1000,
        busy: true,
        is_primary_file: true,
    }];
    // Host has 4.5 GiB available; safety floor = 1.28 GiB; 1 cold busy worker reserves ~1.95 GiB;
    // remaining ~2.55 GiB < required 2.0 GiB + floor 1.28 GiB = 3.28 GiB -> MUST WaitForRelease!
    let dec = sched.plan_acquire(
        HostMemSnapshot {
            total_bytes: 16 * GIB,
            avail_bytes: 4500 * MIB,
            now_ms: 1000,
        },
        "cfsg",
        "CFSG",
        false,
        &cold_busy,
        &[],
        0,
        None,
    );
    assert_eq!(dec, ScheduleDecision::WaitForRelease);
}

#[test]
fn p2_2_overlay_trie_remove_writable_path_and_split_dir() {
    let mut layers = LayerStore::new();
    layers.insert(
        "L0".to_owned(),
        BTreeMap::from([
            (
                ".lake/packages/mathlib/Lib.lean".to_owned(),
                "pkg".to_owned(),
            ),
            (
                ".lake/build/lib/lean/Pkg0/A.olean".to_owned(),
                "a".to_owned(),
            ),
            ("Pkg0/A.lean".to_owned(), "src".to_owned()),
        ]),
    );
    let top = list_layer_dir(&layers, "L0", "");
    let (mut trie, _) = OverlayTrie::from_layer_top_entries("L0", &top);

    // P0-2: `split_dir` turns `.lake/build/lib/lean` into SplitDir while keeping Pkg0 and packages as symlinks!
    let ops = trie.split_dir(".lake/build/lib/lean", |lid, dir| {
        list_layer_dir(&layers, lid, dir)
    });
    assert!(!ops.is_empty());
    assert!(matches!(
        trie.get(".lake/build/lib/lean"),
        Some(TrieNode::SplitDir { .. })
    ));
    assert!(matches!(
        trie.get(".lake/build/lib/lean/Pkg0"),
        Some(TrieNode::ImmutableSymlink { .. })
    ));
    assert!(matches!(
        trie.get(".lake/packages"),
        Some(TrieNode::ImmutableSymlink { .. })
    ));

    // P2-2: `remove_writable_path` removes nested writable file and prunes empty split dirs.
    let writable: BTreeSet<String> = ["scratch/deep/Temp.lean".to_owned()].into_iter().collect();
    let _ = trie.split_for_writable_paths(&writable, |lid, dir| list_layer_dir(&layers, lid, dir));
    assert!(trie.is_writable_file("scratch/deep/Temp.lean"));
    assert!(trie.remove_writable_path("scratch/deep/Temp.lean"));
    assert!(!trie.is_writable_file("scratch/deep/Temp.lean"));
    assert!(
        trie.get("scratch").is_none(),
        "empty ancestor SplitDirs must be pruned"
    );
    // ImmutableSymlink must never be removed by remove_writable_path.
    assert!(!trie.remove_writable_path("Pkg0"));
    assert!(matches!(
        trie.get("Pkg0"),
        Some(TrieNode::ImmutableSymlink { .. })
    ));
}

// ---------------------------------------------------------------------------
// Virtual Filesystem (VFS) Simulator for OverlayTrie Correctness Proofs
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum VfsNode {
    Dir(BTreeMap<String, VfsNode>),
    File(String),
    Symlink { layer_id: String, layer_rel: String },
}

/// Immutable layer store: `layer_id -> (rel_file_path -> contents)`.
type LayerStore = BTreeMap<String, BTreeMap<String, String>>;

fn list_layer_dir(layers: &LayerStore, layer_id: &str, dir_rel: &str) -> BTreeSet<String> {
    let mut entries = BTreeSet::new();
    let Some(files) = layers.get(layer_id) else {
        return entries;
    };
    for path in files.keys() {
        let rest = if dir_rel.is_empty() {
            Some(path.as_str())
        } else {
            path.strip_prefix(dir_rel).and_then(|s| s.strip_prefix('/'))
        };
        if let Some(rest) = rest
            && let Some(seg) = rest.split('/').next()
            && !seg.is_empty()
        {
            entries.insert(seg.to_owned());
        }
    }
    entries
}

#[derive(Debug, Default)]
struct VirtualWs {
    root: BTreeMap<String, VfsNode>,
}

impl VirtualWs {
    fn split_segs(rel: &str) -> Vec<&str> {
        rel.split('/').filter(|s| !s.is_empty()).collect()
    }

    fn apply_ops(&mut self, ops: &[FsOp], layers: &LayerStore) {
        for op in ops {
            match op {
                FsOp::MkdirAll { rel } => {
                    let segs = Self::split_segs(rel);
                    let mut cur = &mut self.root;
                    for seg in segs {
                        let entry = cur
                            .entry(seg.to_owned())
                            .or_insert_with(|| VfsNode::Dir(BTreeMap::new()));
                        match entry {
                            VfsNode::Dir(children) => cur = children,
                            other => panic!("MkdirAll hit non-dir at {rel:?}: {other:?}"),
                        }
                    }
                }
                FsOp::Remove { rel } => {
                    let segs = Self::split_segs(rel);
                    if segs.is_empty() {
                        continue;
                    }
                    let mut cur = &mut self.root;
                    for seg in &segs[..segs.len() - 1] {
                        match cur.get_mut(*seg) {
                            Some(VfsNode::Dir(children)) => cur = children,
                            _ => return,
                        }
                    }
                    cur.remove(segs[segs.len() - 1]);
                }
                FsOp::SymlinkToLayer {
                    rel,
                    layer_id,
                    layer_rel,
                } => {
                    let segs = Self::split_segs(rel);
                    let mut cur = &mut self.root;
                    for seg in &segs[..segs.len() - 1] {
                        match cur.get_mut(*seg) {
                            Some(VfsNode::Dir(children)) => cur = children,
                            other => {
                                panic!("SymlinkToLayer missing parent dir for {rel:?}: {other:?}")
                            }
                        }
                    }
                    let leaf = segs[segs.len() - 1];
                    assert!(
                        !cur.contains_key(leaf),
                        "SymlinkToLayer collision at existing path {rel:?}"
                    );
                    cur.insert(
                        leaf.to_owned(),
                        VfsNode::Symlink {
                            layer_id: layer_id.clone(),
                            layer_rel: layer_rel.clone(),
                        },
                    );
                }
                FsOp::CopyFromLayer {
                    rel,
                    layer_id,
                    layer_rel,
                } => {
                    let content = layers
                        .get(layer_id)
                        .and_then(|m| m.get(layer_rel))
                        .cloned()
                        .unwrap_or_else(|| panic!("CopyFromLayer missing {layer_id}:{layer_rel}"));
                    self.write_file(rel, content);
                }
            }
        }
    }

    fn write_file(&mut self, rel: &str, content: String) {
        let segs = Self::split_segs(rel);
        let mut cur = &mut self.root;
        for seg in &segs[..segs.len() - 1] {
            match cur.get_mut(*seg) {
                Some(VfsNode::Dir(children)) => cur = children,
                other => panic!("write_file cannot traverse non-dir {seg:?} in {rel:?}: {other:?}"),
            }
        }
        let leaf = segs[segs.len() - 1];
        assert!(
            !matches!(cur.get(leaf), Some(VfsNode::Symlink { .. })),
            "write_file refused to write through immutable symlink at {rel:?}"
        );
        cur.insert(leaf.to_owned(), VfsNode::File(content));
    }

    /// Resolve the full visible file tree (expanding symlinks against `layers`).
    fn visible_files(&self, layers: &LayerStore) -> BTreeMap<String, String> {
        fn collect(
            map: &BTreeMap<String, VfsNode>,
            prefix: &str,
            layers: &LayerStore,
            out: &mut BTreeMap<String, String>,
        ) {
            for (name, node) in map {
                let rel = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{prefix}/{name}")
                };
                match node {
                    VfsNode::File(content) => {
                        out.insert(rel, content.clone());
                    }
                    VfsNode::Dir(children) => {
                        collect(children, &rel, layers, out);
                    }
                    VfsNode::Symlink {
                        layer_id,
                        layer_rel,
                    } => {
                        let files = layers
                            .get(layer_id)
                            .unwrap_or_else(|| panic!("dangling symlink layer {layer_id}"));
                        if let Some(content) = files.get(layer_rel) {
                            out.insert(rel, content.clone());
                        } else {
                            let dir_prefix = format!("{layer_rel}/");
                            for (p, c) in files {
                                if let Some(suffix) = p.strip_prefix(&dir_prefix) {
                                    out.insert(format!("{rel}/{suffix}"), c.clone());
                                }
                            }
                        }
                    }
                }
            }
        }
        let mut out = BTreeMap::new();
        collect(&self.root, "", layers, &mut out);
        out
    }
}

fn rel_path_strategy() -> impl Strategy<Value = String> {
    prop::collection::vec(prop::sample::select(vec!["a", "b", "c", "d", "sub"]), 1..=3)
        .prop_flat_map(|dirs| {
            prop::sample::select(vec!["f1.lean", "f2.lean", "f3.lean", "f4.lean"])
                .prop_map(move |file| format!("{}/{file}", dirs.join("/")))
        })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn proptest_overlay_trie_vfs_equivalence_across_split_and_rebase(
        l0_files in prop::collection::btree_map(rel_path_strategy(), "[a-z0-9]{1,8}", 1..20),
        l1_files in prop::collection::btree_map(rel_path_strategy(), "[a-z0-9]{1,8}", 1..20),
        overlays_init in prop::collection::btree_map(rel_path_strategy(), "[A-Z]{2,6}", 0..6),
        keep_mask in prop::collection::vec(any::<bool>(), 6),
    ) {
        let mut layers = LayerStore::new();
        layers.insert("L0".to_owned(), l0_files.clone());
        layers.insert("L1".to_owned(), l1_files.clone());

        // 1. Initialize from L0 top entries.
        let top0 = list_layer_dir(&layers, "L0", "");
        let (mut trie, init_ops) = OverlayTrie::from_layer_top_entries("L0", &top0);
        let mut vfs = VirtualWs::default();
        vfs.apply_ops(&init_ops, &layers);
        prop_assert_eq!(vfs.visible_files(&layers), l0_files.clone());

        // 2. Split for writable overlays and write local overlay contents.
        let init_overlay_paths: BTreeSet<String> = overlays_init.keys().cloned().collect();
        let split_ops = trie.split_for_writable_paths(&init_overlay_paths, |lid, dir| {
            list_layer_dir(&layers, lid, dir)
        });
        vfs.apply_ops(&split_ops, &layers);
        for (path, content) in &overlays_init {
            prop_assert!(!trie.is_beneath_symlink(path));
            prop_assert!(trie.is_writable_file(path));
            vfs.write_file(path, content.clone());
        }

        // Verify visible files == L0 overlaid with overlays_init.
        let mut expected_after_split = l0_files.clone();
        for (p, c) in &overlays_init {
            expected_after_split.insert(p.clone(), c.clone());
        }
        prop_assert_eq!(vfs.visible_files(&layers), expected_after_split);

        // 3. Rebase onto L1 keeping a subset of overlays.
        let overlays_after: BTreeMap<String, String> = overlays_init
            .iter()
            .enumerate()
            .filter(|(i, _)| keep_mask[*i % keep_mask.len()])
            .map(|(_, (k, v))| (k.clone(), v.clone()))
            .collect();
        let after_overlay_paths: BTreeSet<String> = overlays_after.keys().cloned().collect();

        let mut changed = BTreeSet::new();
        for k in l0_files.keys().chain(l1_files.keys()) {
            if l0_files.get(k) != l1_files.get(k) {
                changed.insert(k.clone());
            }
        }

        let rebase_ops = trie.plan_rebase("L1", &changed, &after_overlay_paths, |lid, dir| {
            list_layer_dir(&layers, lid, dir)
        });
        vfs.apply_ops(&rebase_ops, &layers);

        // No overlay path is ever beneath a symlink.
        for path in &after_overlay_paths {
            prop_assert!(!trie.is_beneath_symlink(path));
            prop_assert!(trie.is_writable_file(path));
        }

        // Exact visible tree equivalence vs fresh materialized L1 + overlays_after!
        let mut expected_after_rebase = l1_files.clone();
        for (p, c) in &overlays_after {
            expected_after_rebase.insert(p.clone(), c.clone());
        }
        prop_assert_eq!(vfs.visible_files(&layers), expected_after_rebase);

        // Rebase idempotency: rebasing onto L1 again with same overlays emits 0 ops!
        let noop_ops = trie.plan_rebase("L1", &BTreeSet::new(), &after_overlay_paths, |lid, dir| {
            list_layer_dir(&layers, lid, dir)
        });
        prop_assert!(noop_ops.is_empty());
    }
}

#[test]
fn overlay_trie_sublinear_ops_on_large_repo_and_skips_git() {
    // Build a synthetic 2,000-file repository across 20 untouched subtrees + 1 edited subtree.
    let mut l0 = BTreeMap::new();
    l0.insert(".git/HEAD".to_owned(), "ref: refs/heads/main".to_owned());
    l0.insert("lakefile.toml".to_owned(), "name = \"FLT\"".to_owned());
    for dir_i in 0..20 {
        for file_i in 0..100 {
            l0.insert(
                format!("Pkg{dir_i}/Sub/Mod{file_i}.lean"),
                format!("-- L0 {dir_i}:{file_i}"),
            );
        }
    }
    l0.insert("FLT/Basic/A.lean".to_owned(), "-- L0 A".to_owned());
    l0.insert("FLT/Basic/B.lean".to_owned(), "-- L0 B".to_owned());
    l0.insert("FLT/Other/C.lean".to_owned(), "-- L0 C".to_owned());

    let mut l1 = l0.clone();
    l1.insert("Pkg7/Sub/Mod42.lean".to_owned(), "-- L1 updated".to_owned());
    l1.insert("FLT/Other/C.lean".to_owned(), "-- L1 C updated".to_owned());
    l1.insert("FLT/Basic/D.lean".to_owned(), "-- L1 D added".to_owned());

    let mut layers = LayerStore::new();
    layers.insert("L0".to_owned(), l0);
    layers.insert("L1".to_owned(), l1.clone());

    let top0 = list_layer_dir(&layers, "L0", "");
    let (mut trie, init_ops) = OverlayTrie::from_layer_top_entries("L0", &top0);
    assert!(!trie.root_children().contains_key(".git"));
    // 20 Pkg* dirs + FLT + lakefile.toml = 22 symlinks (NOT 2,003 files!).
    assert_eq!(init_ops.len(), 22);

    let mut vfs = VirtualWs::default();
    vfs.apply_ops(&init_ops, &layers);

    // Split for 1 writable file: `FLT/Basic/A.lean`.
    let overlays: BTreeSet<String> = ["FLT/Basic/A.lean".to_owned()].into_iter().collect();
    let split_ops =
        trie.split_for_writable_paths(&overlays, |lid, dir| list_layer_dir(&layers, lid, dir));
    assert!(
        split_ops.len() <= 10,
        "expected O(depth) split ops, got {}",
        split_ops.len()
    );
    // Untouched siblings remain ImmutableSymlink!
    assert!(matches!(
        trie.get("Pkg0"),
        Some(TrieNode::ImmutableSymlink { .. })
    ));
    assert!(matches!(
        trie.get("FLT/Other"),
        Some(TrieNode::ImmutableSymlink { .. })
    ));
    assert!(matches!(
        trie.get("FLT/Basic/B.lean"),
        Some(TrieNode::ImmutableSymlink { .. })
    ));
    assert!(trie.is_writable_file("FLT/Basic/A.lean"));
    assert!(!trie.is_beneath_symlink("FLT/Basic/A.lean"));

    vfs.apply_ops(&split_ops, &layers);
    vfs.write_file("FLT/Basic/A.lean", "-- local overlay".to_owned());

    // Rebase onto L1: never walks any Pkg0..Pkg19 subtree!
    let list_calls = std::cell::Cell::new(0usize);
    let changed: BTreeSet<String> = [
        "Pkg7/Sub/Mod42.lean".to_owned(),
        "FLT/Other/C.lean".to_owned(),
        "FLT/Basic/D.lean".to_owned(),
    ]
    .into_iter()
    .collect();
    let rebase_ops = trie.plan_rebase("L1", &changed, &overlays, |lid, dir| {
        list_calls.set(list_calls.get() + 1);
        list_layer_dir(&layers, lid, dir)
    });
    // Only 3 SplitDirs visited: root "", "FLT", "FLT/Basic"!
    assert_eq!(list_calls.get(), 3);
    // Total ops is O(top_entries + split_dir_siblings) << 2,000 files!
    assert!(
        rebase_ops.len() < 80,
        "expected O(split_nodes) rebase ops, got {}",
        rebase_ops.len()
    );

    vfs.apply_ops(&rebase_ops, &layers);
    let visible = vfs.visible_files(&layers);
    let mut expected: BTreeMap<String, String> = l1
        .into_iter()
        .filter(|(k, _)| !k.starts_with(".git/"))
        .collect();
    expected.insert("FLT/Basic/A.lean".to_owned(), "-- local overlay".to_owned());
    assert_eq!(visible, expected);
}
