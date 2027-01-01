//! Integration tests for `lean-daemon` primitives: host/cgroup probes,
//! `ServerLock` flock exclusion, `BlobStore`, bounded definition previews,
//! `kill_process_group` safety guards, and CLI command tree invariants.

use base64::Engine as _;
use clap::CommandFactory;
use lean_daemon::blobs::BlobStore;
use lean_daemon::config::Cli;
use lean_daemon::host::{
    ServerLock, read_effective_cpu_count, read_effective_memory_bytes, read_host_memory_bytes,
    sweep_stale_staging_dirs,
};
use lean_daemon::lsp_proc::read_bounded_preview;
use lean_daemon::sandbox::kill_process_group;
use lean_kernel::types::sha256_hex;
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::time::Duration;

#[test]
fn server_lock_flock_exclusion_and_staging_sweep() {
    let tmp = tempfile::tempdir().unwrap();
    let lock1 = ServerLock::acquire(tmp.path()).expect("first lock succeeds");
    assert!(lock1.path().is_file());
    let lock_body = fs::read_to_string(lock1.path()).unwrap();
    assert!(lock_body.contains(&std::process::id().to_string()));

    // Second acquisition on the same work_root MUST fail without unlinking .server.lock!
    let err = ServerLock::acquire(tmp.path())
        .err()
        .expect("second lock must fail");
    assert_eq!(err.status, 409);
    assert_eq!(err.code, "server_lock_held");
    assert!(lock1.path().is_file());

    // Create stale staging/tmp dirs and verify sweep cleans them cleanly.
    fs::create_dir_all(tmp.path().join("promoted-layers/.staging-old")).unwrap();
    fs::create_dir_all(tmp.path().join("workspaces/.tmp-crash")).unwrap();
    let swept = sweep_stale_staging_dirs(tmp.path());
    assert_eq!(swept, 2);
    assert!(!tmp.path().join("promoted-layers/.staging-old").exists());
    assert!(!tmp.path().join("workspaces/.tmp-crash").exists());

    drop(lock1);
    // Lock file remains on disk (never unlinked!), and re-acquisition now succeeds.
    assert!(tmp.path().join(".server.lock").is_file());
    let _lock2 = ServerLock::acquire(tmp.path()).expect("re-acquire succeeds after drop");
}

#[test]
fn host_and_cgroup_v2_memory_and_cpu_probes() {
    assert!(read_effective_cpu_count() >= 1);
    let (host_total, _host_avail) = read_host_memory_bytes();
    assert!(host_total > 0);

    // Fake cgroup v2 directory with 512 MiB limit, 200 MiB current, 50 MiB inactive_file.
    let cg = tempfile::tempdir().unwrap();
    let limit = 512u64 * 1024 * 1024;
    let current = 200u64 * 1024 * 1024;
    let inactive = 50u64 * 1024 * 1024;
    fs::write(cg.path().join("memory.max"), format!("{limit}\n")).unwrap();
    fs::write(cg.path().join("memory.current"), format!("{current}\n")).unwrap();
    fs::write(
        cg.path().join("memory.stat"),
        format!("anon 1000\ninactive_file {inactive}\n"),
    )
    .unwrap();

    let (eff_total, eff_avail) = read_effective_memory_bytes(Some(cg.path()));
    assert_eq!(eff_total, limit);
    assert_eq!(eff_avail, limit - (current - inactive));

    // Hierarchical Slurm-style cgroup v1 tree: leaf `job_42/step_batch` has unlimited limit_in_bytes,
    // while ancestor `job_42` enforces 256 MiB limit with 100 MiB usage and 20 MiB reclaimable.
    let cg1 = tempfile::tempdir().unwrap();
    let job_dir = cg1.path().join("job_42");
    let step_dir = job_dir.join("step_batch");
    fs::create_dir_all(&step_dir).unwrap();
    let job_limit = 256u64 * 1024 * 1024;
    let job_usage = 100u64 * 1024 * 1024;
    let job_inact = 20u64 * 1024 * 1024;
    fs::write(
        job_dir.join("memory.limit_in_bytes"),
        format!("{job_limit}\n"),
    )
    .unwrap();
    fs::write(
        job_dir.join("memory.usage_in_bytes"),
        format!("{job_usage}\n"),
    )
    .unwrap();
    fs::write(
        job_dir.join("memory.stat"),
        format!("total_inactive_file {job_inact}\n"),
    )
    .unwrap();
    fs::write(
        step_dir.join("memory.limit_in_bytes"),
        "9223372036854771712\n",
    )
    .unwrap();
    fs::write(step_dir.join("memory.usage_in_bytes"), "1048576\n").unwrap();
    fs::write(step_dir.join("memory.stat"), "total_inactive_file 0\n").unwrap();

    let (eff_total_v1, eff_avail_v1) = read_effective_memory_bytes(Some(&step_dir));
    assert_eq!(eff_total_v1, job_limit);
    assert_eq!(eff_avail_v1, job_limit - (job_usage - job_inact));

    // Hierarchical cgroup v2 tree: leaf has `max`, ancestor enforces 384 MiB.
    let cg2 = tempfile::tempdir().unwrap();
    let job2 = cg2.path().join("job_99");
    let step2 = job2.join("step_batch");
    fs::create_dir_all(&step2).unwrap();
    let job2_limit = 384u64 * 1024 * 1024;
    let job2_cur = 128u64 * 1024 * 1024;
    fs::write(job2.join("memory.max"), format!("{job2_limit}\n")).unwrap();
    fs::write(job2.join("memory.current"), format!("{job2_cur}\n")).unwrap();
    fs::write(job2.join("memory.stat"), "inactive_file 0\n").unwrap();
    fs::write(step2.join("memory.max"), "max\n").unwrap();
    fs::write(step2.join("memory.current"), "1048576\n").unwrap();
    fs::write(step2.join("memory.stat"), "inactive_file 0\n").unwrap();

    let (eff_total_v2, eff_avail_v2) = read_effective_memory_bytes(Some(&step2));
    assert_eq!(eff_total_v2, job2_limit);
    assert_eq!(eff_avail_v2, job2_limit - job2_cur);
}

#[test]
fn blob_store_validation_pinning_and_pruning() {
    let tmp = tempfile::tempdir().unwrap();
    let store = BlobStore::new(tmp.path()).unwrap();

    let payload = b"theorem hello : 1 + 1 = 2 := rfl\n";
    let sha = sha256_hex(payload);
    let b64 = base64::engine::general_purpose::STANDARD.encode(payload);

    let mut map = BTreeMap::new();
    map.insert(sha.as_str().to_owned(), b64.clone());
    let (stored, bytes) = store.store_base64_blobs(&map).unwrap();
    assert_eq!(stored, 1);
    assert_eq!(bytes, payload.len());
    assert!(store.has_blob(&sha));
    assert_eq!(store.read_blob(&sha).unwrap(), payload);

    // Mismatched digest is rejected with 400.
    let mut bad = BTreeMap::new();
    bad.insert("0".repeat(64), b64);
    let err = store.store_base64_blobs(&bad).unwrap_err();
    assert_eq!(err.status, 400);
    assert_eq!(err.code, "blob_digest_mismatch");

    // Pinned blob survives aggressive prune(max_age=0).
    {
        let _pin = store.pin_blobs(std::iter::once(&sha));
        let (removed, _) = store.prune(Some(Duration::ZERO), Some(0));
        assert_eq!(removed, 0);
        assert!(store.has_blob(&sha));
    }
    let (removed, _) = store.prune(Some(Duration::ZERO), Some(0));
    assert_eq!(removed, 1);
    assert!(!store.has_blob(&sha));
}

#[test]
fn definition_preview_bounds_skip_large_files_and_truncate_lines() {
    let tmp = tempfile::tempdir().unwrap();

    // File > 2 MiB is skipped cleanly with empty preview.
    let big_path: PathBuf = tmp.path().join("Huge.lean");
    fs::write(&big_path, vec![b'a'; 2 * 1024 * 1024 + 100]).unwrap();
    let (start_big, prev_big) = read_bounded_preview(&big_path, 5, 15);
    assert_eq!(start_big, 3);
    assert!(prev_big.is_empty());

    // Long lines truncated to <= 512 chars and total <= 16 KiB.
    let long_path = tmp.path().join("Long.lean");
    let line = "x".repeat(1000);
    let content = (0..40)
        .map(|_| line.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(&long_path, content).unwrap();
    let (start_line, preview) = read_bounded_preview(&long_path, 4, 40);
    assert_eq!(start_line, 2);
    assert!(preview.len() <= 16 * 1024);
    for ln in preview.lines() {
        assert!(ln.chars().count() <= 512);
    }
}

#[test]
fn p0_2_safe_killpg_guards_invalid_pids() {
    // Guarded invalid PIDs must be harmless no-ops (never kill PID 0, PID 1, or overflow pid_t).
    kill_process_group(0, Duration::ZERO);
    kill_process_group(1, Duration::ZERO);
    kill_process_group(u32::MAX, Duration::ZERO);
}

#[test]
fn cli_clap_command_tree_is_valid() {
    // Clap command tree must have zero flag/conflict collisions.
    Cli::command().debug_assert();
}
