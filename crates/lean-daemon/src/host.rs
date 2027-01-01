//! Host & cgroup resource probes (`procfs`, `nix`, `jiff`), stdlib `File::try_lock` server lock,
//! stale staging cleanup, and rotating JSONL metrics writer. Zero `unsafe` blocks!

use jiff::Timestamp;
use lean_kernel::types::{ApiError, Blame};
use nix::sched::sched_getaffinity;
use nix::unistd::{Pid, gethostname};
use procfs::process::{Process, all_processes};
use procfs::{Current, Meminfo};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};
use tokio::sync::watch;

/// Injectable host/cgroup memory probe returning `(total_bytes, avail_bytes)`.
pub type MemoryReader = Arc<dyn Fn() -> (u64, u64) + Send + Sync>;

static MONO_EPOCH: OnceLock<Instant> = OnceLock::new();

/// Monotonic milliseconds since process epoch.
pub fn monotonic_ms() -> u64 {
    MONO_EPOCH
        .get_or_init(Instant::now)
        .elapsed()
        .as_millis()
        .min(u64::MAX as u128) as u64
}

/// Current UTC timestamp formatted as `YYYY-MM-DDTHH:MM:SSZ`.
pub fn utc_now_iso8601() -> String {
    Timestamp::now().strftime("%Y-%m-%dT%H:%M:%SZ").to_string()
}

/// Hostname via `nix::unistd::gethostname`.
pub fn read_hostname() -> String {
    gethostname()
        .ok()
        .and_then(|s| s.into_string().ok())
        .unwrap_or_else(|| "localhost".to_owned())
}

/// Read effective CPU count respecting process CPU affinity (`sched_getaffinity`).
pub fn read_effective_cpu_count() -> usize {
    if let Ok(set) = sched_getaffinity(Pid::from_raw(0)) {
        let count = (0..nix::sched::CpuSet::count())
            .filter(|&cpu| set.is_set(cpu).unwrap_or(false))
            .count();
        if count > 0 {
            return count;
        }
    }
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
}

/// Read `(total_bytes, available_bytes)` from Linux `/proc/meminfo` via `procfs`.
pub fn read_host_memory_bytes() -> (u64, u64) {
    let Ok(mi) = Meminfo::current() else {
        return (0, 0);
    };
    let total = mi.mem_total;
    let avail = mi.mem_available.unwrap_or_else(|| {
        mi.mem_free
            .saturating_add(mi.buffers)
            .saturating_add(mi.cached)
    });
    (total, if total > 0 { avail.min(total) } else { avail })
}

fn read_u64_file(path: &Path) -> Option<u64> {
    let raw = fs::read_to_string(path).ok()?;
    let trimmed = raw.trim();
    (trimmed != "max")
        .then(|| trimmed.parse::<u64>().ok())
        .flatten()
}

fn read_stat_key(path: &Path, key: &str) -> u64 {
    let Ok(raw) = fs::read_to_string(path) else {
        return 0;
    };
    for line in raw.lines() {
        let mut parts = line.split_whitespace();
        if parts.next() == Some(key)
            && let Some(val) = parts.next()
            && let Ok(n) = val.parse::<u64>()
        {
            return n;
        }
    }
    0
}

fn detect_self_cgroup_v2_dir() -> Option<PathBuf> {
    let raw = fs::read_to_string("/proc/self/cgroup").ok()?;
    for line in raw.lines() {
        if let Some(rel) = line.strip_prefix("0::") {
            let trimmed = rel.trim().trim_start_matches('/');
            let cand = if trimmed.is_empty() {
                PathBuf::from("/sys/fs/cgroup")
            } else {
                PathBuf::from("/sys/fs/cgroup").join(trimmed)
            };
            if cand.join("memory.max").is_file() {
                return Some(cand);
            }
        }
    }
    None
}

fn detect_self_cgroup_v1_mem_dir() -> Option<PathBuf> {
    let raw = fs::read_to_string("/proc/self/cgroup").ok()?;
    for line in raw.lines() {
        let mut parts = line.splitn(3, ':');
        let (_id, controllers, rel) = (parts.next()?, parts.next()?, parts.next()?);
        if controllers.split(',').any(|c| c == "memory") {
            let trimmed = rel.trim().trim_start_matches('/');
            let cand = if trimmed.is_empty() {
                PathBuf::from("/sys/fs/cgroup/memory")
            } else {
                PathBuf::from("/sys/fs/cgroup/memory").join(trimmed)
            };
            if cand.join("memory.limit_in_bytes").is_file() {
                return Some(cand);
            }
        }
    }
    None
}

fn walk_cgroup_ancestors(
    leaf: &Path,
    stop_root: &Path,
    host_total: u64,
    limit_file: &str,
    usage_file: &str,
    reclaim_stat_key: &str,
    max_sane_limit: u64,
) -> Option<(u64, u64)> {
    let mut best_limit: Option<u64> = None;
    let mut best_avail: Option<u64> = None;
    let mut cur = Some(leaf);
    while let Some(dir) = cur {
        if !dir.starts_with(stop_root) || !dir.join(limit_file).is_file() {
            break;
        }
        if let Some(limit) = read_u64_file(&dir.join(limit_file))
            && limit > 0
            && limit < max_sane_limit
            && (host_total == 0 || limit < host_total)
        {
            let usage = read_u64_file(&dir.join(usage_file)).unwrap_or(0);
            let reclaimable = read_stat_key(&dir.join("memory.stat"), reclaim_stat_key);
            let cg_avail = limit.saturating_sub(usage.saturating_sub(reclaimable));
            best_limit = Some(best_limit.map_or(limit, |b| b.min(limit)));
            best_avail = Some(best_avail.map_or(cg_avail, |b| b.min(cg_avail)));
        }
        if dir == stop_root {
            break;
        }
        cur = dir.parent();
    }
    let limit = best_limit?;
    Some((limit, best_avail.unwrap_or(limit).min(limit)))
}

fn clamp_effective_mem(limit: u64, avail: u64, host_total: u64, host_avail: u64) -> (u64, u64) {
    let eff_total = if host_total > 0 {
        limit.min(host_total)
    } else {
        limit
    };
    let eff_avail = if host_avail > 0 {
        avail.min(host_avail)
    } else {
        avail
    };
    (eff_total, eff_avail.min(eff_total))
}

fn read_slurm_mem_limit_bytes() -> Option<u64> {
    if let Ok(raw) = std::env::var("SLURM_MEM_PER_NODE")
        && let Ok(mb) = raw.trim().parse::<u64>()
        && mb > 0
    {
        return Some(mb.saturating_mul(1024 * 1024));
    }
    if let Ok(raw_cpu) = std::env::var("SLURM_MEM_PER_CPU")
        && let Ok(mb_per_cpu) = raw_cpu.trim().parse::<u64>()
        && mb_per_cpu > 0
    {
        let cpus = std::env::var("SLURM_CPUS_PER_TASK")
            .ok()
            .and_then(|s| s.trim().parse::<u64>().ok())
            .filter(|&n| n > 0)
            .unwrap_or_else(|| read_effective_cpu_count() as u64);
        return Some(mb_per_cpu.saturating_mul(cpus).saturating_mul(1024 * 1024));
    }
    None
}

struct CgroupSpec {
    limit_file: &'static str,
    usage_file: &'static str,
    stat_key: &'static str,
    cap_max: u64,
    detect_fn: fn() -> Option<PathBuf>,
    mount_root: &'static str,
}

const CGROUP_SPECS: [CgroupSpec; 2] = [
    CgroupSpec {
        limit_file: "memory.max",
        usage_file: "memory.current",
        stat_key: "inactive_file",
        cap_max: u64::MAX,
        detect_fn: detect_self_cgroup_v2_dir,
        mount_root: "/sys/fs/cgroup",
    },
    CgroupSpec {
        limit_file: "memory.limit_in_bytes",
        usage_file: "memory.usage_in_bytes",
        stat_key: "total_inactive_file",
        cap_max: 1u64 << 60,
        detect_fn: detect_self_cgroup_v1_mem_dir,
        mount_root: "/sys/fs/cgroup/memory",
    },
];

/// Read effective `(total_bytes, available_bytes)` respecting hierarchical cgroup v2/v1 and Slurm env vars.
pub fn read_effective_memory_bytes(cgroup_root: Option<&Path>) -> (u64, u64) {
    let (host_total, host_avail) = read_host_memory_bytes();

    for spec in &CGROUP_SPECS {
        let probe = if let Some(explicit) = cgroup_root {
            explicit
                .join(spec.limit_file)
                .is_file()
                .then(|| (explicit.to_path_buf(), PathBuf::from("/")))
        } else {
            (spec.detect_fn)().map(|leaf| (leaf, PathBuf::from(spec.mount_root)))
        };
        if let Some((leaf, stop_root)) = probe
            && let Some((limit, cg_avail)) = walk_cgroup_ancestors(
                &leaf,
                &stop_root,
                host_total,
                spec.limit_file,
                spec.usage_file,
                spec.stat_key,
                spec.cap_max,
            )
        {
            return clamp_effective_mem(limit, cg_avail, host_total, host_avail);
        }
    }

    if cgroup_root.is_none()
        && let Some(limit) = read_slurm_mem_limit_bytes()
        && (host_total == 0 || limit < host_total)
    {
        let used = read_process_tree_pss_bytes(std::process::id());
        return clamp_effective_mem(limit, limit.saturating_sub(used), host_total, host_avail);
    }

    (host_total, host_avail)
}

/// Snapshot of Linux `/proc` `ppid -> children` process hierarchy built ONCE per sweep (`P2-1`)
/// so multi-session PSS and VMA queries avoid repeatedly scanning `/proc`.
#[derive(Debug, Default)]
pub struct ProcTreeSnapshot {
    children: HashMap<i32, Vec<i32>>,
}

impl ProcTreeSnapshot {
    /// Scan `/proc` once and capture the `ppid -> children` map.
    pub fn capture() -> Self {
        let mut children: HashMap<i32, Vec<i32>> = HashMap::new();
        if let Ok(procs) = all_processes() {
            for proc in procs.flatten() {
                if let Ok(stat) = proc.stat() {
                    children.entry(stat.ppid).or_default().push(stat.pid);
                }
            }
        }
        Self { children }
    }

    /// Return `root_pid` and all descendant PIDs present in this snapshot.
    pub fn process_tree_pids(&self, root_pid: u32) -> Vec<i32> {
        let Ok(root_i32) = i32::try_from(root_pid) else {
            return Vec::new();
        };
        if root_i32 <= 0 || Process::new(root_i32).is_err() {
            return Vec::new();
        }
        let mut result = Vec::new();
        let mut seen = HashSet::new();
        let mut queue = VecDeque::from([root_i32]);
        while let Some(cur) = queue.pop_front() {
            if !seen.insert(cur) {
                continue;
            }
            result.push(cur);
            if let Some(kids) = self.children.get(&cur) {
                for &kid in kids {
                    if !seen.contains(&kid) {
                        queue.push_back(kid);
                    }
                }
            }
        }
        result
    }

    /// Sum Proportional Set Size (bytes) across `root_pid` and all descendant processes.
    pub fn process_tree_pss_bytes(&self, root_pid: u32) -> u64 {
        self.process_tree_pids(root_pid)
            .into_iter()
            .map(read_pid_pss_bytes)
            .fold(0u64, u64::saturating_add)
    }

    /// Scan descendant `lean --worker` children of `watchdog_pid` that pass a `file://...` URI
    /// in argv, returning `uri -> pss_bytes`.
    pub fn file_worker_pss_by_uri(&self, watchdog_pid: u32) -> BTreeMap<String, u64> {
        let mut out = BTreeMap::new();
        let Ok(root_i32) = i32::try_from(watchdog_pid) else {
            return out;
        };
        for pid in self.process_tree_pids(watchdog_pid) {
            if pid == root_i32 {
                continue;
            }
            let Ok(proc) = Process::new(pid) else {
                continue;
            };
            let Ok(cmdline) = proc.cmdline() else {
                continue;
            };
            let Some(uri) = extract_worker_file_uri(&cmdline) else {
                continue;
            };
            let pss = read_pid_pss_bytes(pid);
            *out.entry(uri).or_insert(0) = out.get(&uri).copied().unwrap_or(0).saturating_add(pss);
        }
        out
    }

    /// Read `/proc/<pid>/smaps_rollup` `Pss` in bytes for every descendant `lean --worker`
    /// child of `watchdog_pid` (works for standard upstream Lean 4, which passes the document
    /// URI over JSON-RPC stdin rather than in argv).
    pub fn lean_worker_children_pss(&self, watchdog_pid: u32) -> Vec<u64> {
        let mut out = Vec::new();
        let Ok(root_i32) = i32::try_from(watchdog_pid) else {
            return out;
        };
        for pid in self.process_tree_pids(watchdog_pid) {
            if pid == root_i32 {
                continue;
            }
            let Ok(proc) = Process::new(pid) else {
                continue;
            };
            let Ok(cmdline) = proc.cmdline() else {
                continue;
            };
            if cmdline.iter().any(|arg| arg == "--worker") {
                out.push(read_pid_pss_bytes(pid));
            }
        }
        out
    }

    /// Return approximate max `/proc/<pid>/maps` VMA count across `root_pid` and descendants.
    ///
    /// Samples only the single highest-RSS descendant (plus `root_pid`) rather than walking
    /// `/proc/<pid>/maps` across all 30–40 Lean workers (which otherwise forces kernel `mmap_lock`
    /// scans over >2M VMAs and stalls `/v1/health` for >4 seconds).
    pub fn process_tree_max_vmas(&self, root_pid: u32) -> usize {
        let pids = self.process_tree_pids(root_pid);
        let root_i32 = i32::try_from(root_pid).unwrap_or(-1);
        let mut sample_pids: Vec<i32> = Vec::with_capacity(2);
        if let Some((heaviest_pid, _)) = pids
            .iter()
            .copied()
            .filter(|&pid| pid != root_i32)
            .map(|pid| (pid, read_pid_pss_bytes(pid)))
            .max_by_key(|(_, mem)| *mem)
        {
            sample_pids.push(heaviest_pid);
        } else if root_i32 > 0 {
            sample_pids.push(root_i32);
        }
        sample_pids
            .into_iter()
            .filter_map(|pid| fs::read(format!("/proc/{pid}/maps")).ok())
            .map(|bytes| bytes.iter().filter(|&&b| b == b'\n').count())
            .max()
            .unwrap_or(0)
    }
}

/// Read private anonymous + shared-memory RSS (`RssAnon + RssShmem`, falling back to `VmRSS`)
/// in bytes from `/proc/<pid>/status` in O(1) without acquiring the target process's `mmap_lock`.
///
/// Unlike `/proc/<pid>/smaps_rollup` (which walks every VMA/PTE under `mmap_read_lock` and takes
/// 100–250 ms per 55k-VMA Mathlib `FileWorker`), `/proc/<pid>/status` reads atomic kernel counters
/// in <0.05 ms and measures the exact marginal memory reclaimed when a `FileWorker` closes.
fn read_pid_pss_bytes(pid: i32) -> u64 {
    let Ok(status) = fs::read_to_string(format!("/proc/{pid}/status")) else {
        return 0;
    };
    let mut rss_anon_kb: Option<u64> = None;
    let mut rss_shmem_kb: u64 = 0;
    let mut vm_rss_kb: u64 = 0;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("RssAnon:") {
            if let Some(kb) = rest
                .split_whitespace()
                .next()
                .and_then(|v| v.parse::<u64>().ok())
            {
                rss_anon_kb = Some(kb);
            }
        } else if let Some(rest) = line.strip_prefix("RssShmem:") {
            if let Some(kb) = rest
                .split_whitespace()
                .next()
                .and_then(|v| v.parse::<u64>().ok())
            {
                rss_shmem_kb = kb;
            }
        } else if let Some(rest) = line.strip_prefix("VmRSS:")
            && let Some(kb) = rest
                .split_whitespace()
                .next()
                .and_then(|v| v.parse::<u64>().ok())
        {
            vm_rss_kb = kb;
        }
    }
    let kb = match rss_anon_kb {
        Some(anon) => anon.saturating_add(rss_shmem_kb),
        None => vm_rss_kb,
    };
    kb.saturating_mul(1024)
}

/// Sum Proportional Set Size (bytes) across `root_pid` and all descendant processes.
pub fn read_process_tree_pss_bytes(root_pid: u32) -> u64 {
    ProcTreeSnapshot::capture().process_tree_pss_bytes(root_pid)
}

fn extract_worker_file_uri(cmdline: &[String]) -> Option<String> {
    if !cmdline.iter().any(|arg| arg == "--worker") {
        return None;
    }
    for arg in cmdline {
        if arg.starts_with("file://") {
            return Some(arg.clone());
        }
        if let Some((_, rhs)) = arg.split_once('=')
            && rhs.starts_with("file://")
        {
            return Some(rhs.to_owned());
        }
    }
    None
}

/// Scan direct and descendant `lean --worker` children of `watchdog_pid`, returning a map from
/// each worker's `file://...` URI command-line argument to its `/proc/<pid>/smaps_rollup` `Pss`
/// in bytes.
pub fn read_file_worker_pss_by_uri(watchdog_pid: u32) -> BTreeMap<String, u64> {
    ProcTreeSnapshot::capture().file_worker_pss_by_uri(watchdog_pid)
}

/// Read `/proc/<pid>/smaps_rollup` `Pss` (bytes) for every descendant `lean --worker` child
/// of `watchdog_pid` (regardless of whether the URI appears in argv).
pub fn read_lean_worker_children_pss(watchdog_pid: u32) -> Vec<u64> {
    ProcTreeSnapshot::capture().lean_worker_children_pss(watchdog_pid)
}

/// Read Linux `/proc/sys/vm/max_map_count` if readable on this host.
pub fn read_vm_max_map_count() -> Option<u64> {
    read_u64_file(Path::new("/proc/sys/vm/max_map_count"))
}

/// Return max `/proc/<pid>/maps` VMA count across `root_pid` and descendants.
pub fn read_process_tree_max_vmas(root_pid: u32) -> usize {
    ProcTreeSnapshot::capture().process_tree_max_vmas(root_pid)
}

/// Return count of open file descriptors for the current process.
pub fn read_open_fd_count() -> usize {
    Process::myself().and_then(|p| p.fd_count()).unwrap_or(0)
}

/// Exclusive file lock protecting a `work_root` against concurrent daemons.
///
/// Never unlinks `.server.lock` during acquisition or drop to guarantee zero flock unlink races (`P0-4`).
/// Explicitly calls `File::unlock()` on drop so release is immediate even if a concurrently forked
/// child process has not yet completed `exec()` (`O_CLOEXEC`).
pub struct ServerLock {
    file: File,
    path: PathBuf,
}

impl Drop for ServerLock {
    fn drop(&mut self) {
        let _ = self.file.unlock();
    }
}

impl ServerLock {
    pub fn acquire(work_root: &Path) -> Result<Self, ApiError> {
        fs::create_dir_all(work_root).map_err(|e| {
            ApiError::server_error(
                500,
                "work_root_create_failed",
                false,
                format!("failed to create work_root {}: {e}", work_root.display()),
            )
        })?;
        let lock_path = work_root.join(".server.lock");
        let mut file = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(&lock_path)
            .map_err(|e| {
                ApiError::server_error(
                    500,
                    "server_lock_open_failed",
                    false,
                    format!("failed to open {}: {e}", lock_path.display()),
                )
            })?;

        if file.try_lock().is_err() {
            let existing = fs::read_to_string(&lock_path).unwrap_or_default();
            return Err(ApiError::new(
                409,
                "server_lock_held",
                Blame::HostFault,
                false,
                format!(
                    "another lean-server instance holds {} ({})",
                    lock_path.display(),
                    existing.trim()
                ),
            ));
        }

        // Write owner metadata only AFTER holding the exclusive lock!
        let meta = serde_json::json!({
            "pid": std::process::id(),
            "started_at": utc_now_iso8601(),
        });
        let _ = file.set_len(0);
        let _ = writeln!(file, "{meta}");
        let _ = file.sync_data();

        Ok(Self {
            file,
            path: lock_path,
        })
    }

    pub fn path(&self) -> &Path {
        &self.path
    }
}

/// Sweep stale `.staging-*` and `.tmp-*` directories/files left by crashed runs.
///
/// MUST be called ONLY after [`ServerLock::acquire`] succeeds.
pub fn sweep_stale_staging_dirs(work_root: &Path) -> usize {
    let mut swept = 0usize;
    for parent in [
        work_root.to_path_buf(),
        work_root.join("promoted-layers"),
        work_root.join("workspaces"),
        work_root.join("ephemeral"),
        work_root.join("blobs"),
    ] {
        let Ok(entries) = fs::read_dir(&parent) else {
            continue;
        };
        for entry in entries.flatten() {
            let name = entry.file_name();
            let Some(name_str) = name.to_str() else {
                continue;
            };
            if name_str.starts_with(".staging-") || name_str.starts_with(".tmp-") {
                let p = entry.path();
                let removed = if p.is_dir() && !p.is_symlink() {
                    fs::remove_dir_all(&p).is_ok()
                } else {
                    fs::remove_file(&p).is_ok()
                };
                if removed {
                    swept += 1;
                }
            }
        }
    }
    swept
}

/// Rotating JSONL metrics heartbeat writer stopped cleanly on shutdown.
pub struct MetricsHeartbeatWriter {
    stop_tx: watch::Sender<bool>,
    task: tokio::task::JoinHandle<()>,
}

impl MetricsHeartbeatWriter {
    pub fn start(
        path: PathBuf,
        interval: Duration,
        max_bytes: u64,
        snapshot_fn: Arc<dyn Fn() -> serde_json::Value + Send + Sync>,
    ) -> Self {
        let (stop_tx, mut stop_rx) = watch::channel(false);
        let task = tokio::spawn(async move {
            let mut ticker = tokio::time::interval(interval.max(Duration::from_millis(250)));
            ticker.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Skip);
            loop {
                tokio::select! {
                    _ = ticker.tick() => {
                        let snap = snapshot_fn();
                        let _ = write_rotating_jsonl(&path, max_bytes, &snap);
                    }
                    _ = stop_rx.changed() => {
                        if *stop_rx.borrow() {
                            break;
                        }
                    }
                }
            }
        });
        Self { stop_tx, task }
    }

    pub async fn stop(self) {
        let _ = self.stop_tx.send(true);
        let _ = self.task.await;
    }
}

fn write_rotating_jsonl(
    path: &Path,
    max_bytes: u64,
    value: &serde_json::Value,
) -> std::io::Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    if max_bytes > 0
        && let Ok(meta) = fs::metadata(path)
        && meta.len() >= max_bytes
    {
        let _ = fs::rename(path, path.with_extension("jsonl.1"));
    }
    let mut file = OpenOptions::new().create(true).append(true).open(path)?;
    writeln!(file, "{value}")?;
    Ok(())
}
