use lean_kernel::lsp_diff::{
    apply_incremental_change, compute_incremental_change, goal_line_columns,
    is_setup_failure_diagnostic, normalize_lsp_diagnostic, utf16_len,
};
use lean_kernel::sizing::{HostResources, auto_size_concurrency, plan_pre_build_shed};
use lean_kernel::types::{DiagnosticSeverity, OneBasedLine};
use proptest::prelude::*;
use serde_json::json;

const GIB: u64 = 1024 * 1024 * 1024;

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    #[test]
    fn proptest_auto_size_concurrency_invariants(
        ram_gb in 1u64..=1024u64,
        cpus in 1usize..=256usize,
    ) {
        let b = auto_size_concurrency(HostResources {
            effective_ram_bytes: ram_gb * GIB,
            effective_cpus: cpus,
        });

        prop_assert!(b.max_lsp_sessions >= 1);
        prop_assert!(b.max_lsp_sessions <= 24);
        prop_assert!(b.max_concurrent_checks >= 1);
        prop_assert!(b.max_concurrent_checks <= b.max_lsp_sessions);
        prop_assert!(b.ephemeral_slots_per_layer >= 1);
        prop_assert!(b.ephemeral_slots_per_layer >= b.max_concurrent_checks);
        prop_assert_eq!(b.ephemeral_slots_per_layer, b.max_lsp_sessions);
        prop_assert_eq!(b.lsp_threads_per_session, (cpus / 4).clamp(2, 8).min(cpus));
        prop_assert!((3072..=12288).contains(&b.max_session_mem_mb));
        prop_assert!((1..=2).contains(&b.build_slots));
        prop_assert_eq!(b.build_lean_threads, cpus.clamp(1, 16));
        prop_assert_eq!(b.build_memory_headroom_mb, 3584);

        if ram_gb < 10 {
            prop_assert_eq!(b.max_lsp_sessions, 1);
        } else {
            let ram_bound = (((ram_gb as f64) - 3.5) / 3.0).floor().max(1.0) as usize;
            prop_assert!(b.max_lsp_sessions <= ram_bound);
        }
    }

    #[test]
    fn proptest_incremental_change_reconstructs_new_text_byte_for_byte(
        old_text in "([a-zA-Z0-9 _α₁😀𝔽]{0,12}(\\r\\n|\\n|\\r)?){0,8}",
        new_text in "([a-zA-Z0-9 _α₁😀𝔽]{0,12}(\\r\\n|\\n|\\r)?){0,8}",
    ) {
        let change = compute_incremental_change(&old_text, &new_text);
        let reconstructed = apply_incremental_change(&old_text, &change).unwrap();
        prop_assert_eq!(reconstructed, new_text);
    }

    #[test]
    fn proptest_incremental_change_preserves_shared_import_prefix(
        prefix in "(import [A-Z][a-z]{1,6}\\n){1,4}",
        old_body in "([a-z0-9 _α₁😀]{0,16}\\n?){0,4}",
        new_body in "([a-z0-9 _α₁😀]{0,16}\\n?){0,4}",
    ) {
        let old_text = format!("{prefix}{old_body}");
        let new_text = format!("{prefix}{new_body}");
        let prefix_lines = prefix.lines().count() as u32;
        let change = compute_incremental_change(&old_text, &new_text);
        let range = change.range.expect("shared import prefix must produce ranged edit");
        prop_assert!(range.start.line >= prefix_lines);
        let reconstructed = apply_incremental_change(&old_text, &change).unwrap();
        prop_assert_eq!(reconstructed, new_text);
    }
}

#[test]
fn auto_size_skewed_topologies() {
    // 12 GB / 32 CPUs -> RAM-bounded to 2 sessions!
    let b12 = auto_size_concurrency(HostResources {
        effective_ram_bytes: 12 * GIB,
        effective_cpus: 32,
    });
    assert_eq!(b12.max_lsp_sessions, 2);
    assert_eq!(b12.max_concurrent_checks, 2);
    assert_eq!(b12.ephemeral_slots_per_layer, 2);
    assert_eq!(b12.lsp_threads_per_session, 8);
    assert_eq!(b12.build_lean_threads, 16);

    // 8 GB / 64 CPUs -> < 10 GB clamps to 1 session!
    let b8 = auto_size_concurrency(HostResources {
        effective_ram_bytes: 8 * GIB,
        effective_cpus: 64,
    });
    assert_eq!(b8.max_lsp_sessions, 1);
    assert_eq!(b8.max_concurrent_checks, 1);
    assert_eq!(b8.lsp_threads_per_session, 8);
    assert_eq!(b8.build_lean_threads, 16);

    // 50 GB / 8 CPUs -> 15 RAM sessions & 15 resident slots, 2 LSP threads/session, 4 concurrent checks, 8 build threads!
    let b50 = auto_size_concurrency(HostResources {
        effective_ram_bytes: 50 * GIB,
        effective_cpus: 8,
    });
    assert_eq!(b50.max_lsp_sessions, 15);
    assert_eq!(b50.lsp_threads_per_session, 2);
    assert_eq!(b50.max_concurrent_checks, 4);
    assert_eq!(b50.ephemeral_slots_per_layer, 15);
    assert_eq!(b50.build_slots, 2);
    assert_eq!(b50.build_lean_threads, 8);

    // 256 GB / 128 CPUs -> capped at 24 sessions, 8 LSP threads/session, 16 build threads!
    let b256 = auto_size_concurrency(HostResources {
        effective_ram_bytes: 256 * GIB,
        effective_cpus: 128,
    });
    assert_eq!(b256.max_lsp_sessions, 24);
    assert_eq!(b256.lsp_threads_per_session, 8);
    assert_eq!(b256.max_concurrent_checks, 16);
    assert_eq!(b256.max_session_mem_mb, 12288);
    assert_eq!(b256.build_lean_threads, 16);
}

#[test]
fn pre_build_shed_planner() {
    let ok_plan = plan_pre_build_shed(5 * GIB, 3584 * 1024 * 1024, &[("a".into(), 2 * GIB)]);
    assert!(!ok_plan.close_idle_files);
    assert!(ok_plan.evict_session_keys.is_empty());
    assert!(ok_plan.headroom_met);

    // Intentionally unsorted input: planner must pick largest PSS first.
    let idle = vec![
        ("small".to_owned(), 512 * 1024 * 1024),
        ("huge".to_owned(), 2 * GIB),
        ("med".to_owned(), GIB),
    ];
    let plan = plan_pre_build_shed(GIB, 4 * GIB, &idle);
    assert!(plan.close_idle_files);
    assert_eq!(plan.evict_session_keys, vec!["huge", "med"]);
    assert!(plan.headroom_met);
    assert_eq!(plan.deficit_bytes, 3 * GIB);

    let short = plan_pre_build_shed(GIB, 10 * GIB, &idle);
    assert!(short.close_idle_files);
    assert_eq!(short.evict_session_keys, vec!["huge", "med", "small"]);
    assert!(!short.headroom_met);
}

#[test]
fn utf16_goal_columns_diagnostics_and_setup_failure_detection() {
    assert_eq!(utf16_len("abc"), 3);
    assert_eq!(utf16_len("α₁"), 2);
    assert_eq!(utf16_len("😀𝔽"), 4); // Two non-BMP chars = 4 UTF-16 code units

    let src = "import Init\n  😀x\n\tα₁ := 1";
    let (start_col, end_col) = goal_line_columns(src, OneBasedLine::new(2).unwrap()).unwrap();
    assert_eq!((start_col.get(), end_col.get()), (3, 6)); // "  " (2) -> col 3; "  😀x" (5) -> col 6

    let (s3, e3) = goal_line_columns(src, OneBasedLine::new(3).unwrap()).unwrap();
    assert_eq!((s3.get(), e3.get()), (2, 9));

    assert_eq!(
        goal_line_columns(src, OneBasedLine::new(4).unwrap())
            .unwrap_err()
            .status,
        400
    );
    assert_eq!(
        goal_line_columns("", OneBasedLine::new(1).unwrap())
            .unwrap_err()
            .status,
        400
    );

    let raw = json!({
        "range": {
            "start": { "line": 0, "character": 4 },
            "end": { "line": 2, "character": 7 }
        },
        "severity": 3,
        "message": "unused variable"
    });
    let diag = normalize_lsp_diagnostic("Demo.lean", &raw);
    assert_eq!(diag.line.get(), 1);
    assert_eq!(diag.col.get(), 5);
    assert_eq!(diag.end_line.get(), 3);
    assert_eq!(diag.end_col.get(), 8);
    assert_eq!(diag.severity, DiagnosticSeverity::Info);

    assert!(is_setup_failure_diagnostic(
        "unknown module prefix 'Mathlib'"
    ));
    assert!(is_setup_failure_diagnostic(
        "lake setup-file failed with exit code 1"
    ));
    assert!(is_setup_failure_diagnostic(
        "object file '/x/Foo.olean' does not exist"
    ));
    assert!(is_setup_failure_diagnostic(
        "failed to read file '/x/Bar.lean'"
    ));
    assert!(!is_setup_failure_diagnostic(
        "type mismatch: expected Nat, got Bool"
    ));
}
