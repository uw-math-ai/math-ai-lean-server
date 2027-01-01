//! Linux host/cgroup probes, server lock, `MountPlan`, and `Direct`/`Bwrap` process sandbox.

use crate::SandboxMode;
use crate::lean::{ApiError, Blame, Sha256Hex, sha256_hex};
use nix::sched::sched_getaffinity;
use nix::sys::signal::{Signal, killpg};
use nix::unistd::{Pid, gethostname, setsid};
use procfs::process::{Process, all_processes};
use procfs::{Current, Meminfo};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, OnceLock, mpsc};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use tokio::io::{AsyncReadExt, AsyncWriteExt};

pub type MemoryReader = Arc<dyn Fn() -> (u64, u64) + Send + Sync>;

static MONO_EPOCH: OnceLock<Instant> = OnceLock::new();

pub fn monotonic_ms() -> u64 {
    MONO_EPOCH
        .get_or_init(Instant::now)
        .elapsed()
        .as_millis()
        .min(u64::MAX as u128) as u64
}

pub fn utc_now_iso8601() -> String {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs();
    let days = (secs / 86_400) as i64;
    let rem = secs % 86_400;
    let (h, m, s) = (rem / 3600, (rem % 3600) / 60, rem % 60);
    // Howard Hinnant civil-from-days algorithm
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe as i64 + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let mo = if mp < 10 { mp + 3 } else { mp - 9 };
    let yr = if mo <= 2 { y + 1 } else { y };
    format!("{yr:04}-{mo:02}-{d:02}T{h:02}:{m:02}:{s:02}Z")
}

pub fn read_hostname() -> String {
    gethostname()
        .ok()
        .and_then(|s| s.into_string().ok())
        .unwrap_or_else(|| "localhost".to_owned())
}

pub fn read_effective_cpu_count() -> usize {
    if let Ok(set) = sched_getaffinity(Pid::from_raw(0)) {
        let n = (0..nix::sched::CpuSet::count())
            .filter(|&cpu| set.is_set(cpu).unwrap_or(false))
            .count();
        if n > 0 {
            return n;
        }
    }
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
}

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
    let t = raw.trim();
    (t != "max").then(|| t.parse::<u64>().ok()).flatten()
}

fn read_stat_key(path: &Path, key: &str) -> u64 {
    fs::read_to_string(path)
        .ok()
        .and_then(|raw| {
            raw.lines().find_map(|line| {
                let mut parts = line.split_whitespace();
                (parts.next() == Some(key))
                    .then(|| parts.next()?.parse::<u64>().ok())
                    .flatten()
            })
        })
        .unwrap_or(0)
}

fn detect_cgroup_v2() -> Option<PathBuf> {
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

fn detect_cgroup_v1() -> Option<PathBuf> {
    let raw = fs::read_to_string("/proc/self/cgroup").ok()?;
    for line in raw.lines() {
        let mut parts = line.splitn(3, ':');
        let (_id, ctrls, rel) = (parts.next()?, parts.next()?, parts.next()?);
        if ctrls.split(',').any(|c| c == "memory") {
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
        detect_fn: detect_cgroup_v2,
        mount_root: "/sys/fs/cgroup",
    },
    CgroupSpec {
        limit_file: "memory.limit_in_bytes",
        usage_file: "memory.usage_in_bytes",
        stat_key: "total_inactive_file",
        cap_max: 1u64 << 60,
        detect_fn: detect_cgroup_v1,
        mount_root: "/sys/fs/cgroup/memory",
    },
];

/// Read effective `(total_bytes, available_bytes)` respecting hierarchical cgroup v2/v1 limits.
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
        let Some((leaf, stop_root)) = probe else {
            continue;
        };
        let (mut best_limit, mut best_avail) = (None::<u64>, None::<u64>);
        let mut cur = Some(leaf.as_path());
        while let Some(dir) = cur {
            if !dir.starts_with(&stop_root) || !dir.join(spec.limit_file).is_file() {
                break;
            }
            if let Some(limit) = read_u64_file(&dir.join(spec.limit_file))
                && limit > 0
                && limit < spec.cap_max
                && (host_total == 0 || limit < host_total)
            {
                let usage = read_u64_file(&dir.join(spec.usage_file)).unwrap_or(0);
                let reclaim = read_stat_key(&dir.join("memory.stat"), spec.stat_key);
                let avail = limit.saturating_sub(usage.saturating_sub(reclaim));
                best_limit = Some(best_limit.map_or(limit, |b| b.min(limit)));
                best_avail = Some(best_avail.map_or(avail, |b| b.min(avail)));
            }
            if dir == stop_root {
                break;
            }
            cur = dir.parent();
        }
        if let Some(limit) = best_limit {
            let eff_total = if host_total > 0 {
                limit.min(host_total)
            } else {
                limit
            };
            let cg_avail = best_avail.unwrap_or(limit).min(limit);
            let eff_avail = if host_avail > 0 {
                cg_avail.min(host_avail)
            } else {
                cg_avail
            };
            return (eff_total, eff_avail.min(eff_total));
        }
    }
    (host_total, host_avail)
}

/// Single-sweep `/proc` `ppid -> children` snapshot avoiding repeated scans per watchdog tick.
#[derive(Debug, Default)]
pub struct ProcTreeSnapshot {
    children: HashMap<i32, Vec<i32>>,
}

impl ProcTreeSnapshot {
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

    pub fn process_tree_pids(&self, root_pid: u32) -> Vec<i32> {
        let Ok(root_i32) = i32::try_from(root_pid) else {
            return Vec::new();
        };
        if root_i32 <= 0 || Process::new(root_i32).is_err() {
            return Vec::new();
        }
        let (mut result, mut seen) = (Vec::new(), HashSet::new());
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

    pub fn process_tree_pss_bytes(&self, root_pid: u32) -> u64 {
        self.process_tree_pids(root_pid)
            .into_iter()
            .map(read_pid_mem_bytes)
            .fold(0u64, u64::saturating_add)
    }

    pub fn file_worker_pss_by_uri(&self, watchdog_pid: u32) -> BTreeMap<String, u64> {
        let mut out = BTreeMap::new();
        let Ok(root_i32) = i32::try_from(watchdog_pid) else {
            return out;
        };
        for pid in self.process_tree_pids(watchdog_pid) {
            if pid == root_i32 {
                continue;
            }
            let Ok(cmdline) = Process::new(pid).and_then(|p| p.cmdline()) else {
                continue;
            };
            if !cmdline.iter().any(|a| a == "--worker") {
                continue;
            }
            let uri = cmdline.iter().find_map(|a| {
                if a.starts_with("file://") {
                    Some(a.clone())
                } else {
                    a.split_once('=')
                        .filter(|(_, rhs)| rhs.starts_with("file://"))
                        .map(|(_, rhs)| rhs.to_owned())
                }
            });
            if let Some(uri) = uri {
                let pss = read_pid_mem_bytes(pid);
                *out.entry(uri).or_insert(0) =
                    out.get(&uri).copied().unwrap_or(0).saturating_add(pss);
            }
        }
        out
    }

    pub fn lean_worker_children_pss(&self, watchdog_pid: u32) -> Vec<u64> {
        let Ok(root_i32) = i32::try_from(watchdog_pid) else {
            return Vec::new();
        };
        self.process_tree_pids(watchdog_pid)
            .into_iter()
            .filter(|&pid| pid != root_i32)
            .filter(|&pid| {
                Process::new(pid)
                    .and_then(|p| p.cmdline())
                    .is_ok_and(|c| c.iter().any(|a| a == "--worker"))
            })
            .map(read_pid_mem_bytes)
            .collect()
    }

    pub fn process_tree_max_vmas(&self, root_pid: u32) -> usize {
        let pids = self.process_tree_pids(root_pid);
        let root_i32 = i32::try_from(root_pid).unwrap_or(-1);
        let sample = pids
            .into_iter()
            .filter(|&pid| pid != root_i32)
            .max_by_key(|&pid| read_pid_mem_bytes(pid))
            .or((root_i32 > 0).then_some(root_i32));
        sample
            .and_then(|pid| fs::read(format!("/proc/{pid}/maps")).ok())
            .map(|b| b.iter().filter(|&&c| c == b'\n').count())
            .unwrap_or(0)
    }
}

// Note [O(1) memory accounting without mmap_lock]
//
// Reading `/proc/<pid>/smaps_rollup` walks every VMA while holding the target's
// kernel `mmap_lock`, which stalls Lean FileWorkers that `mmap` hundreds of `.olean`
// files. Reading `RssAnon + RssShmem` from `/proc/<pid>/status` instead reads O(1)
// kernel counters with no `mmap_lock` contention, and excludes file-backed `RssFile`
// pages so shared Mathlib `.olean` mappings aren't double-counted per worker.
fn read_pid_mem_bytes(pid: i32) -> u64 {
    let Ok(status) = fs::read_to_string(format!("/proc/{pid}/status")) else {
        return 0;
    };
    let mut rss_anon_kb = None;
    let mut rss_shmem_kb = 0u64;
    let mut vm_rss_kb = 0u64;
    let parse_kb = |rest: &str| {
        rest.split_whitespace()
            .next()
            .and_then(|val| val.parse::<u64>().ok())
    };
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("RssAnon:") {
            rss_anon_kb = parse_kb(rest);
        } else if let Some(rest) = line.strip_prefix("RssShmem:") {
            rss_shmem_kb = parse_kb(rest).unwrap_or(0);
        } else if let Some(rest) = line.strip_prefix("VmRSS:") {
            vm_rss_kb = parse_kb(rest).unwrap_or(0);
        }
    }
    rss_anon_kb
        .map_or(vm_rss_kb, |anon| anon.saturating_add(rss_shmem_kb))
        .saturating_mul(1024)
}

pub fn read_vm_max_map_count() -> Option<u64> {
    read_u64_file(Path::new("/proc/sys/vm/max_map_count"))
}

pub fn read_open_fd_count() -> usize {
    Process::myself().and_then(|p| p.fd_count()).unwrap_or(0)
}

/// Exclusive file lock protecting `work_root` against concurrent daemons.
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

pub fn sweep_stale_staging_dirs(work_root: &Path) -> usize {
    let mut swept = 0usize;
    for parent in [
        work_root.to_path_buf(),
        work_root.join("promoted-layers"),
        work_root.join("workspaces"),
        work_root.join("ephemeral"),
    ] {
        let Ok(entries) = fs::read_dir(&parent) else {
            continue;
        };
        for entry in entries.flatten() {
            let name = entry.file_name();
            if name
                .to_str()
                .is_some_and(|s| s.starts_with(".staging-") || s.starts_with(".tmp-"))
            {
                let p = entry.path();
                let ok = if p.is_dir() && !p.is_symlink() {
                    fs::remove_dir_all(&p).is_ok()
                } else {
                    fs::remove_file(&p).is_ok()
                };
                if ok {
                    swept += 1;
                }
            }
        }
    }
    swept
}

// ── MountPlan & Sandbox ─────────────────────────────────────────────────────

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Access {
    ReadOnly,
    ReadWrite,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DirRole {
    ReadOnlyEphemeralSlot,
    WritableWorkspace,
    ReadOnlyAxiomsProbe,
}

impl DirRole {
    pub const fn cwd_access(self) -> Access {
        match self {
            Self::ReadOnlyEphemeralSlot | Self::ReadOnlyAxiomsProbe => Access::ReadOnly,
            Self::WritableWorkspace => Access::ReadWrite,
        }
    }

    const fn tag(self) -> &'static str {
        match self {
            Self::ReadOnlyEphemeralSlot => "read_only_ephemeral_slot",
            Self::WritableWorkspace => "writable_workspace",
            Self::ReadOnlyAxiomsProbe => "read_only_axioms_probe",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct MountEntry {
    pub host_path: String,
    pub mount_path: String,
    pub access: Access,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MountPlanSpec {
    pub role: DirRole,
    pub cwd: String,
    pub toolchain_dir: String,
    pub project_root: Option<String>,
    pub promoted_layers_root: Option<String>,
    pub lake_packages_resolved: Option<String>,
    pub extra_ro_binds: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MountPlan {
    pub role: DirRole,
    pub cwd: String,
    pub cwd_access: Access,
    pub mounts: Vec<MountEntry>,
}

fn normalize_abs_path(raw: &str, label: &str) -> Result<String, ApiError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || !trimmed.starts_with('/') || trimmed.chars().any(char::is_control) {
        return Err(ApiError::bad_request(
            "invalid_mount_path",
            format!("{label} must be a non-empty absolute path"),
        ));
    }
    let mut parts = Vec::new();
    for seg in trimmed.split('/') {
        if seg.is_empty() {
            continue;
        }
        if seg == "." || seg == ".." {
            return Err(ApiError::bad_request(
                "invalid_mount_path",
                format!("{label} must not contain '.' or '..': {raw:?}"),
            ));
        }
        parts.push(seg);
    }
    Ok(format!("/{}", parts.join("/")))
}

fn is_same_or_nested(path: &str, ancestor: &str) -> bool {
    path == ancestor
        || (ancestor == "/" && path.starts_with('/'))
        || (path.starts_with(ancestor) && path.as_bytes().get(ancestor.len()) == Some(&b'/'))
}

impl MountPlan {
    pub fn build(spec: MountPlanSpec) -> Result<Self, ApiError> {
        let cwd = normalize_abs_path(&spec.cwd, "cwd")?;
        let tc = normalize_abs_path(&spec.toolchain_dir, "toolchain_dir")?;
        let cwd_access = spec.role.cwd_access();
        let (mut ro_paths, mut rw_paths) = (BTreeSet::new(), BTreeSet::new());
        let mut protected_ro = vec![tc.clone()];
        ro_paths.insert(tc);

        let promoted_root = if let Some(root) = spec.promoted_layers_root {
            let p = normalize_abs_path(&root, "promoted_layers_root")?;
            protected_ro.push(p.clone());
            ro_paths.insert(p.clone());
            Some(p)
        } else {
            None
        };
        if let Some(proj) = spec.project_root {
            let p = normalize_abs_path(&proj, "project_root")?;
            protected_ro.push(p.clone());
            if !promoted_root
                .as_deref()
                .is_some_and(|r| is_same_or_nested(&p, r))
            {
                ro_paths.insert(p);
            }
        }
        if let Some(pkgs) = spec.lake_packages_resolved {
            let p = normalize_abs_path(&pkgs, "lake_packages_resolved")?;
            protected_ro.push(p.clone());
            ro_paths.insert(p);
        }
        for raw in spec.extra_ro_binds {
            let p = normalize_abs_path(&raw, "extra_ro_bind")?;
            protected_ro.push(p.clone());
            ro_paths.insert(p);
        }

        if cwd_access == Access::ReadOnly {
            protected_ro.push(cwd.clone());
            ro_paths.insert(cwd.clone());
        } else {
            rw_paths.insert(cwd.clone());
        }

        for rw in &rw_paths {
            for prot in &protected_ro {
                if is_same_or_nested(rw, prot) || is_same_or_nested(prot, rw) {
                    return Err(ApiError::bad_request(
                        "mount_access_violation",
                        format!("read-write mount {rw:?} conflicts with read-only path {prot:?}"),
                    ));
                }
            }
        }

        let mut collapsed_ro: Vec<String> = Vec::with_capacity(ro_paths.len());
        for p in ro_paths {
            if !collapsed_ro.iter().any(|anc| is_same_or_nested(&p, anc)) {
                collapsed_ro.push(p);
            }
        }
        let mut mounts = Vec::with_capacity(collapsed_ro.len() + rw_paths.len());
        for p in collapsed_ro {
            mounts.push(MountEntry {
                host_path: p.clone(),
                mount_path: p,
                access: Access::ReadOnly,
            });
        }
        for p in rw_paths {
            mounts.push(MountEntry {
                host_path: p.clone(),
                mount_path: p,
                access: Access::ReadWrite,
            });
        }
        Ok(Self {
            role: spec.role,
            cwd,
            cwd_access,
            mounts,
        })
    }

    pub fn mount_fingerprint(&self) -> Sha256Hex {
        let mut buf = format!(
            "role={}\ncwd={}\ncwd_access={}\n",
            self.role.tag(),
            self.cwd,
            if self.cwd_access == Access::ReadOnly {
                "ro"
            } else {
                "rw"
            }
        );
        let mut sorted = self.mounts.clone();
        sorted.sort();
        for m in sorted {
            let mode = if m.access == Access::ReadOnly {
                "ro"
            } else {
                "rw"
            };
            buf.push_str(&format!(
                "mount:{mode}:{}:{}:{}:{}\n",
                m.host_path.len(),
                m.host_path,
                m.mount_path.len(),
                m.mount_path
            ));
        }
        sha256_hex(buf.as_bytes())
    }

    pub fn to_bwrap_args(
        &self,
        bwrap_bin: &str,
        standard_ro_binds: &[&str],
        env: &BTreeMap<String, String>,
        argv: &[String],
    ) -> Vec<String> {
        let mut cmd: Vec<String> = [
            bwrap_bin,
            "--die-with-parent",
            "--unshare-net",
            "--unshare-pid",
            "--unshare-ipc",
            "--unshare-uts",
            "--proc",
            "/proc",
            "--dev",
            "/dev",
            "--tmpfs",
            "/tmp",
            "--clearenv",
        ]
        .into_iter()
        .map(ToOwned::to_owned)
        .collect();

        let mut seen_ro = BTreeSet::new();
        for &raw in standard_ro_binds {
            if seen_ro.insert((raw, raw)) {
                cmd.extend(["--ro-bind".into(), raw.into(), raw.into()]);
            }
        }
        for m in &self.mounts {
            if m.access == Access::ReadOnly
                && seen_ro.insert((m.host_path.as_str(), m.mount_path.as_str()))
            {
                cmd.extend([
                    "--ro-bind".into(),
                    m.host_path.clone(),
                    m.mount_path.clone(),
                ]);
            }
        }
        let mut seen_rw = BTreeSet::new();
        for m in &self.mounts {
            if m.access == Access::ReadWrite
                && seen_rw.insert((m.host_path.as_str(), m.mount_path.as_str()))
            {
                cmd.extend(["--bind".into(), m.host_path.clone(), m.mount_path.clone()]);
            }
        }
        for (k, v) in env {
            cmd.extend(["--setenv".into(), k.clone(), v.clone()]);
        }
        cmd.extend(["--chdir".into(), self.cwd.clone(), "--".into()]);
        cmd.extend(argv.iter().cloned());
        cmd
    }
}

const STANDARD_RO_BINDS: &[&str] = &[
    "/usr",
    "/lib",
    "/lib64",
    "/bin",
    "/sbin",
    "/etc/alternatives",
    "/etc/ssl",
    "/etc/ld.so.cache",
    "/nix/store",
    "/run/current-system/sw",
];

type SpawnJob = (
    Box<dyn FnOnce() -> io::Result<tokio::process::Child> + Send>,
    mpsc::SyncSender<io::Result<tokio::process::Child>>,
);

// Note [Persistent spawner thread for PR_SET_PDEATHSIG]
//
// Linux binds `PR_SET_PDEATHSIG` (used by `bwrap --die-with-parent` and our direct
// `pre_exec` hook) to the spawning *OS thread*, not the parent process. If we spawned
// `lake serve` from a Tokio worker/blocking thread that later exits when idle, the
// kernel would immediately SIGKILL the live Lean server. Routing all spawns through
// one process-lifetime OS thread keeps parent-death signals tied to daemon exit.
fn spawn_on_persistent_thread(
    spawn_fn: impl FnOnce() -> io::Result<tokio::process::Child> + Send + 'static,
) -> io::Result<tokio::process::Child> {
    static SPAWNER_TX: OnceLock<mpsc::Sender<SpawnJob>> = OnceLock::new();
    let tx = SPAWNER_TX.get_or_init(|| {
        let (tx, rx) = mpsc::channel::<SpawnJob>();
        std::thread::Builder::new()
            .name("lean-server-spawner".to_owned())
            .spawn(move || {
                while let Ok((job, reply)) = rx.recv() {
                    let _ = reply.send(job());
                }
            })
            .expect("failed to spawn persistent process spawner thread");
        tx
    });
    let (reply_tx, reply_rx) = mpsc::sync_channel(1);
    tx.send((Box::new(spawn_fn), reply_tx))
        .map_err(|_| io::Error::other("spawner thread died"))?;
    reply_rx
        .recv()
        .map_err(|_| io::Error::other("spawner reply dropped"))?
}

fn safe_pgid(pid: u32) -> Option<Pid> {
    (pid > 1 && pid <= i32::MAX as u32).then(|| Pid::from_raw(pid as i32))
}

pub async fn terminate_tokio_child(child: &mut tokio::process::Child, grace: Duration) {
    if let Ok(Some(_)) = child.try_wait() {
        return;
    }
    if let Some(pgid) = child.id().and_then(safe_pgid) {
        if !grace.is_zero() {
            let _ = killpg(pgid, Signal::SIGTERM);
            if tokio::time::timeout(grace, child.wait()).await.is_ok() {
                return;
            }
        }
        let _ = killpg(pgid, Signal::SIGKILL);
    } else {
        let _ = child.start_kill();
    }
    let _ = tokio::time::timeout(Duration::from_secs(2), child.wait()).await;
}

pub struct ProcessGroupGuard {
    pid: Option<u32>,
}

impl ProcessGroupGuard {
    pub fn new(pid: Option<u32>) -> Self {
        Self { pid }
    }

    pub fn disarm(&mut self) {
        self.pid = None;
    }
}

impl Drop for ProcessGroupGuard {
    fn drop(&mut self) {
        if let Some(pgid) = self.pid.take().and_then(safe_pgid) {
            let _ = killpg(pgid, Signal::SIGKILL);
        }
    }
}

pub fn build_scrubbed_env(
    toolchain_dir: &Path,
    home_dir: &str,
    extra_env: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    let mut path_parts = vec![
        toolchain_dir.join("bin").to_string_lossy().into_owned(),
        "/usr/local/bin".to_owned(),
        "/usr/bin".to_owned(),
        "/bin".to_owned(),
    ];
    if Path::new("/run/current-system/sw/bin").is_dir() {
        path_parts.push("/run/current-system/sw/bin".to_owned());
    }
    let mut env = BTreeMap::from([
        ("PATH".into(), path_parts.join(":")),
        (
            "LEAN_HOME".into(),
            toolchain_dir.to_string_lossy().into_owned(),
        ),
        ("LAKE_NO_CACHE".into(), "1".into()),
        ("LAKE_ARTIFACT_CACHE".into(), "false".into()),
        ("TZ".into(), "UTC".into()),
        ("LANG".into(), "C.UTF-8".into()),
        ("HOME".into(), home_dir.to_owned()),
        ("TMPDIR".into(), "/tmp".into()),
    ]);
    env.extend(extra_env.iter().map(|(k, v)| (k.clone(), v.clone())));
    env
}

pub fn probe_bwrap() -> Option<String> {
    let exe = which::which("bwrap").ok()?.to_string_lossy().into_owned();
    let shell_cmd: &[&str] = if Path::new("/bin/sh").exists() {
        &["/bin/sh", "-c", "exit 0"]
    } else {
        &["/usr/bin/env", "true"]
    };
    Command::new(&exe)
        .args([
            "--ro-bind",
            "/",
            "/",
            "--unshare-net",
            "--unshare-pid",
            "--proc",
            "/proc",
            "--",
        ])
        .args(shell_cmd)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .ok()?
        .success()
        .then_some(exe)
}

#[derive(Debug, Clone)]
pub enum Sandbox {
    Direct,
    Bwrap { bwrap_bin: String },
}

impl Sandbox {
    pub fn detect(mode: SandboxMode) -> Result<Self, ApiError> {
        match mode {
            SandboxMode::Direct => Ok(Self::Direct),
            SandboxMode::Bwrap => probe_bwrap()
                .map(|bwrap_bin| Self::Bwrap { bwrap_bin })
                .ok_or_else(|| {
                    ApiError::server_error(
                        500,
                        "sandbox_unavailable",
                        false,
                        "bwrap sandbox requested, but bubblewrap is unavailable or user namespaces are blocked",
                    )
                }),
            SandboxMode::Auto => Ok(probe_bwrap()
                .map(|bwrap_bin| Self::Bwrap { bwrap_bin })
                .unwrap_or(Self::Direct)),
        }
    }

    pub const fn mode_str(&self) -> &'static str {
        match self {
            Self::Direct => "direct",
            Self::Bwrap { .. } => "bwrap",
        }
    }

    pub const fn is_isolated(&self) -> bool {
        matches!(self, Self::Bwrap { .. })
    }

    pub fn wrap_command(
        &self,
        plan: &MountPlan,
        toolchain_dir: &Path,
        argv: &[String],
        extra_env: &BTreeMap<String, String>,
    ) -> (Vec<String>, BTreeMap<String, String>) {
        match self {
            Self::Direct => (
                argv.to_vec(),
                build_scrubbed_env(toolchain_dir, &plan.cwd, extra_env),
            ),
            Self::Bwrap { bwrap_bin } => {
                let inner_env = build_scrubbed_env(toolchain_dir, "/tmp", extra_env);
                let std_binds: Vec<&str> = STANDARD_RO_BINDS
                    .iter()
                    .copied()
                    .filter(|p| Path::new(p).exists())
                    .collect();
                let cmd = plan.to_bwrap_args(bwrap_bin, &std_binds, &inner_env, argv);
                let mut host_env = BTreeMap::new();
                host_env.insert(
                    "PATH".to_owned(),
                    std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_owned()),
                );
                (cmd, host_env)
            }
        }
    }

    pub fn spawn(
        &self,
        plan: &MountPlan,
        toolchain_dir: &Path,
        argv: &[String],
        extra_env: &BTreeMap<String, String>,
        pipe_stdin: bool,
    ) -> io::Result<tokio::process::Child> {
        let (cmd_argv, proc_env) = self.wrap_command(plan, toolchain_dir, argv, extra_env);
        let Some((prog, args)) = cmd_argv.split_first() else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "empty command argv",
            ));
        };
        let (prog_owned, args_owned, cwd_owned) = (prog.clone(), args.to_vec(), plan.cwd.clone());
        let rt_handle = tokio::runtime::Handle::current();
        spawn_on_persistent_thread(move || {
            let _enter = rt_handle.enter();
            let mut cmd = tokio::process::Command::new(&prog_owned);
            cmd.args(&args_owned)
                .current_dir(&cwd_owned)
                .env_clear()
                .envs(&proc_env)
                .stdin(if pipe_stdin {
                    Stdio::piped()
                } else {
                    Stdio::null()
                })
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            unsafe {
                cmd.pre_exec(|| {
                    setsid().map_err(io::Error::from)?;
                    libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL);
                    Ok(())
                });
            }
            cmd.spawn()
        })
    }

    pub async fn run_capture(
        &self,
        plan: &MountPlan,
        toolchain_dir: &Path,
        argv: &[String],
        extra_env: &BTreeMap<String, String>,
        stdin_bytes: Option<&[u8]>,
        timeout: Duration,
    ) -> Result<(i32, Vec<u8>, Vec<u8>), ApiError> {
        let mut child = self
            .spawn(plan, toolchain_dir, argv, extra_env, stdin_bytes.is_some())
            .map_err(|e| {
                ApiError::server_error(
                    500,
                    "subprocess_spawn_failed",
                    false,
                    format!("failed to spawn subprocess: {e}"),
                )
            })?;
        let mut guard = ProcessGroupGuard::new(child.id());
        let (mut stdin, mut stdout, mut stderr) =
            (child.stdin.take(), child.stdout.take(), child.stderr.take());

        let io_fut = async {
            let write_fut = async {
                if let (Some(mut s), Some(bytes)) = (stdin.take(), stdin_bytes) {
                    let _ = s.write_all(bytes).await;
                    let _ = s.shutdown().await;
                }
            };
            let out_fut = async {
                let mut buf = Vec::new();
                if let Some(mut r) = stdout.take() {
                    let _ = r.read_to_end(&mut buf).await;
                }
                buf
            };
            let err_fut = async {
                let mut buf = Vec::new();
                if let Some(mut r) = stderr.take() {
                    let _ = r.read_to_end(&mut buf).await;
                }
                buf
            };
            let ((), out_buf, err_buf) = tokio::join!(write_fut, out_fut, err_fut);
            (child.wait().await, out_buf, err_buf)
        };

        match tokio::time::timeout(timeout, io_fut).await {
            Ok((status_res, out_buf, err_buf)) => {
                guard.disarm();
                Ok((
                    status_res.map(|s| s.code().unwrap_or(-1)).unwrap_or(-1),
                    out_buf,
                    err_buf,
                ))
            }
            Err(_) => {
                terminate_tokio_child(&mut child, Duration::from_millis(500)).await;
                guard.disarm();
                Err(ApiError::timeout(
                    "subprocess_timeout",
                    format!("subprocess timed out after {:.1}s", timeout.as_secs_f64()),
                ))
            }
        }
    }
}
