//! Process sandboxing (`Direct`, `Bwrap`, `KloneInbox`) executing `lean_kernel::mount::MountPlan`,
//! process-group-safe spawning & cleanup, and hardlink-free CoW/copy filesystem helpers.

use crate::config::SandboxMode;
use lean_kernel::imports::{extract_lean_imports, relpath_to_module};
use lean_kernel::mount::{Access, DirRole, MountPlan};
use lean_kernel::overlay_trie::{FsOp, OverlayTrie};
use lean_kernel::types::{ApiError, RelPath, Sha256Hex, sha256_hex};
use nix::sys::signal::{Signal, killpg};
use nix::unistd::{Pid, setsid};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{OnceLock, mpsc};
use std::time::Duration;
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use walkdir::WalkDir;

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

const SCRUBBED_CONTAINER_PREFIXES: &[&str] = &[
    "APPTAINER_",
    "APPTAINERENV_",
    "SINGULARITY_",
    "SINGULARITYENV_",
];

type SpawnJob = (
    Box<dyn FnOnce() -> io::Result<tokio::process::Child> + Send>,
    mpsc::SyncSender<io::Result<tokio::process::Child>>,
);

/// Spawn a `tokio::process::Command` on a process-lifetime OS thread so `PR_SET_PDEATHSIG`
/// (and `bwrap --die-with-parent`) binds to a persistent thread that never exits early.
fn spawn_on_persistent_thread(
    f: impl FnOnce() -> io::Result<tokio::process::Child> + Send + 'static,
) -> io::Result<tokio::process::Child> {
    static SPAWNER_TX: OnceLock<mpsc::Sender<SpawnJob>> = OnceLock::new();
    let tx = SPAWNER_TX.get_or_init(|| {
        let (tx, rx) = mpsc::channel::<SpawnJob>();
        std::thread::Builder::new()
            .name("lean-daemon-spawner".to_owned())
            .spawn(move || {
                while let Ok((job, reply)) = rx.recv() {
                    let _ = reply.send(job());
                }
            })
            .expect("failed to spawn persistent process spawner thread");
        tx
    });
    let (reply_tx, reply_rx) = mpsc::sync_channel(1);
    tx.send((Box::new(f), reply_tx))
        .map_err(|_| io::Error::other("persistent spawner thread died"))?;
    reply_rx
        .recv()
        .map_err(|_| io::Error::other("persistent spawner reply dropped"))?
}

fn safe_pgid(pid: u32) -> Option<Pid> {
    (pid > 1 && pid <= i32::MAX as u32).then(|| Pid::from_raw(pid as i32))
}

/// Kill an entire process group (`-pid`), escalating from `SIGTERM` to `SIGKILL`.
pub fn kill_process_group(pid: u32, grace: Duration) {
    let Some(pgid) = safe_pgid(pid) else {
        return;
    };
    if !grace.is_zero() {
        let _ = killpg(pgid, Signal::SIGTERM);
        std::thread::sleep(grace.min(Duration::from_millis(250)));
    }
    let _ = killpg(pgid, Signal::SIGKILL);
}

/// Async variant of process-group termination that never blocks a Tokio worker thread.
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

/// RAII guard that kills a child's process group if the owning future is dropped/cancelled.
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

/// Build scrubbed child environment variables for Lean/Lake subprocesses.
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
    let mut env = BTreeMap::new();
    env.insert("PATH".to_owned(), path_parts.join(":"));
    env.insert(
        "LEAN_HOME".to_owned(),
        toolchain_dir.to_string_lossy().into_owned(),
    );
    env.insert("LAKE_NO_CACHE".to_owned(), "1".to_owned());
    env.insert("LAKE_ARTIFACT_CACHE".to_owned(), "false".to_owned());
    env.insert("TZ".to_owned(), "UTC".to_owned());
    env.insert("LANG".to_owned(), "C.UTF-8".to_owned());
    env.insert("HOME".to_owned(), home_dir.to_owned());
    env.insert("TMPDIR".to_owned(), "/tmp".to_owned());
    for (k, v) in extra_env {
        env.insert(k.clone(), v.clone());
    }
    env
}

/// Find an executable in `PATH` via the `which` crate.
pub fn which_bin(name: &str) -> Option<PathBuf> {
    which::which(name).ok()
}

/// Probe whether `bwrap` exists and user+PID namespaces + `/proc` mount work on this host.
pub fn probe_bwrap(bwrap_bin: Option<&str>) -> Option<String> {
    let exe = bwrap_bin
        .map(ToOwned::to_owned)
        .or_else(|| which_bin("bwrap").map(|p| p.to_string_lossy().into_owned()))?;
    let shell_cmd: &[&str] = if Path::new("/bin/sh").exists() {
        &["/bin/sh", "-c", "exit 0"]
    } else {
        &["/usr/bin/env", "true"]
    };
    let status = Command::new(&exe)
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
        .ok()?;
    status.success().then_some(exe)
}

/// Process sandbox backend executing a validated `lean_kernel::mount::MountPlan`.
#[derive(Debug, Clone)]
pub enum Sandbox {
    Direct {
        extra_ro_binds: Vec<PathBuf>,
    },
    Bwrap {
        bwrap_bin: String,
        extra_ro_binds: Vec<PathBuf>,
    },
    KloneInbox {
        inbox_bin: PathBuf,
        extra_ro_binds: Vec<PathBuf>,
    },
}

impl Sandbox {
    pub fn detect(
        mode: SandboxMode,
        inbox_bin: Option<&Path>,
        extra_ro_binds: Vec<PathBuf>,
    ) -> Result<Self, ApiError> {
        match mode {
            SandboxMode::Direct => Ok(Self::Direct { extra_ro_binds }),
            SandboxMode::Bwrap => {
                let bwrap_bin = probe_bwrap(None).ok_or_else(|| {
                    ApiError::server_error(
                        500,
                        "sandbox_unavailable",
                        false,
                        "bwrap sandbox requested, but bubblewrap is unavailable or user namespaces are blocked",
                    )
                })?;
                Ok(Self::Bwrap {
                    bwrap_bin,
                    extra_ro_binds,
                })
            }
            SandboxMode::Inbox => {
                let bin = inbox_bin
                    .map(Path::to_path_buf)
                    .or_else(|| which_bin("inbox"))
                    .ok_or_else(|| {
                        ApiError::bad_request(
                            "missing_inbox_binary",
                            "inbox sandbox requested, but --inbox PATH not provided and 'inbox' not found in PATH",
                        )
                    })?;
                if !bin.is_file() {
                    return Err(ApiError::bad_request(
                        "missing_inbox_binary",
                        format!("inbox binary does not exist: {}", bin.display()),
                    ));
                }
                Ok(Self::KloneInbox {
                    inbox_bin: bin,
                    extra_ro_binds,
                })
            }
            SandboxMode::Auto => {
                if let Some(bin) = inbox_bin
                    && bin.is_file()
                {
                    return Ok(Self::KloneInbox {
                        inbox_bin: bin.to_path_buf(),
                        extra_ro_binds,
                    });
                }
                if let Some(bwrap_bin) = probe_bwrap(None) {
                    Ok(Self::Bwrap {
                        bwrap_bin,
                        extra_ro_binds,
                    })
                } else {
                    Ok(Self::Direct { extra_ro_binds })
                }
            }
        }
    }

    pub const fn mode_str(&self) -> &'static str {
        match self {
            Self::Direct { .. } => "direct",
            Self::Bwrap { .. } => "bwrap",
            Self::KloneInbox { .. } => "inbox",
        }
    }

    /// Returns `true` if mount-namespace isolation is active (so mount-fingerprint changes require restart).
    pub const fn is_isolated(&self) -> bool {
        matches!(self, Self::Bwrap { .. } | Self::KloneInbox { .. })
    }

    pub fn extra_ro_binds(&self) -> &[PathBuf] {
        match self {
            Self::Direct { extra_ro_binds }
            | Self::Bwrap { extra_ro_binds, .. }
            | Self::KloneInbox { extra_ro_binds, .. } => extra_ro_binds,
        }
    }

    /// Build the concrete `(command_argv, host_env)` executing `plan`.
    pub fn wrap_command(
        &self,
        plan: &MountPlan,
        toolchain_dir: &Path,
        argv: &[String],
        extra_env: &BTreeMap<String, String>,
    ) -> (Vec<String>, BTreeMap<String, String>) {
        match self {
            Self::Direct { .. } => {
                let env = build_scrubbed_env(toolchain_dir, &plan.cwd, extra_env);
                (argv.to_vec(), env)
            }
            Self::Bwrap { bwrap_bin, .. } => {
                let inner_env = build_scrubbed_env(toolchain_dir, "/tmp", extra_env);
                let existing_std: Vec<&str> = STANDARD_RO_BINDS
                    .iter()
                    .copied()
                    .filter(|p| Path::new(p).exists())
                    .collect();
                let cmd = plan.to_bwrap_args(bwrap_bin, &existing_std, &inner_env, argv);
                let mut host_env = BTreeMap::new();
                host_env.insert(
                    "PATH".to_owned(),
                    std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_owned()),
                );
                (cmd, host_env)
            }
            Self::KloneInbox { inbox_bin, .. } => {
                let mut env: BTreeMap<String, String> = std::env::vars()
                    .filter(|(k, _)| {
                        !SCRUBBED_CONTAINER_PREFIXES
                            .iter()
                            .any(|pfx| k.starts_with(pfx))
                            && k != "INBOX_RO"
                            && k != "INBOX_BIND"
                            && k != "INBOX_RW_LAKE"
                            && k != "LAKE_CACHE_DIR"
                    })
                    .collect();
                env.insert("LAKE_NO_CACHE".to_owned(), "1".to_owned());
                env.insert("LAKE_ARTIFACT_CACHE".to_owned(), "false".to_owned());
                env.insert(
                    "LEAN_HOME".to_owned(),
                    toolchain_dir.to_string_lossy().into_owned(),
                );
                for (k, v) in extra_env {
                    env.insert(k.clone(), v.clone());
                }
                let rw_lake = plan.role == DirRole::WritableWorkspace;
                env.insert(
                    "INBOX_RW_LAKE".to_owned(),
                    if rw_lake { "1" } else { "0" }.to_owned(),
                );
                let ro_lines = dedup_inbox_ro_paths(plan, toolchain_dir);
                if !ro_lines.is_empty() {
                    env.insert("INBOX_RO".to_owned(), ro_lines.join("\n"));
                }

                let rw_binds: Vec<String> = plan
                    .mounts
                    .iter()
                    .filter(|m| m.access == Access::ReadWrite && m.host_path != plan.cwd)
                    .map(|m| format!("{}:{}:rw", m.host_path, m.mount_path))
                    .collect();
                if !rw_binds.is_empty() {
                    env.insert("INBOX_BIND".to_owned(), rw_binds.join(","));
                }

                let mut cmd = Vec::with_capacity(argv.len() + 3);
                cmd.push(inbox_bin.to_string_lossy().into_owned());
                cmd.push("--isolated".to_owned());
                cmd.push(plan.cwd.clone());
                cmd.extend(argv.iter().cloned());
                (cmd, env)
            }
        }
    }

    /// Spawn a process-group-isolated async child adhering strictly to `plan`.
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
        let prog_owned = prog.clone();
        let args_owned: Vec<String> = args.to_vec();
        let cwd_owned = plan.cwd.clone();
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

    /// Run a command to completion under `timeout`, returning `(exit_code, stdout, stderr)`.
    /// Always kills the entire process group on timeout or future cancellation.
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

        let mut stdin = child.stdin.take();
        let mut stdout = child.stdout.take();
        let mut stderr = child.stderr.take();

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
            let status = child.wait().await;
            (status, out_buf, err_buf)
        };

        match tokio::time::timeout(timeout, io_fut).await {
            Ok((status_res, out_buf, err_buf)) => {
                guard.disarm();
                let code = status_res.map(|s| s.code().unwrap_or(-1)).unwrap_or(-1);
                Ok((code, out_buf, err_buf))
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

/// Copy directory `src` to `dst` using CoW reflinks (`cp -a --reflink=auto`) with recursive copy fallback.
/// NEVER hardlinks files from immutable layers!
pub fn copy_dir_cow(src: &Path, dst: &Path) -> io::Result<()> {
    if let Some(parent) = dst.parent() {
        fs::create_dir_all(parent)?;
    }
    if dst.symlink_metadata().is_ok() {
        if dst.is_dir() && !dst.is_symlink() {
            fs::remove_dir_all(dst)?;
        } else {
            fs::remove_file(dst)?;
        }
    }
    if let Some(cp_bin) = which_bin("cp") {
        let status = Command::new(cp_bin)
            .args(["-a", "--reflink=auto"])
            .arg(src)
            .arg(dst)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
        if status.is_ok_and(|s| s.success()) && dst.is_dir() {
            return Ok(());
        }
        let _ = fs::remove_dir_all(dst);
    }
    copy_dir_preserving_symlinks(src, dst)
}

fn copy_dir_preserving_symlinks(src: &Path, dst: &Path) -> io::Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let ft = entry.file_type()?;
        let src_p = entry.path();
        let dst_p = dst.join(entry.file_name());
        if ft.is_symlink() {
            let link_target = fs::read_link(&src_p)?;
            std::os::unix::fs::symlink(link_target, &dst_p)?;
        } else if ft.is_dir() {
            copy_dir_preserving_symlinks(&src_p, &dst_p)?;
        } else if ft.is_file() {
            fs::copy(&src_p, &dst_p)?;
        }
    }
    Ok(())
}

/// Recursively copy regular files from `src` to `dst` skipping all symlinks and NEVER hardlinking (`P0-1`).
/// Returns relative POSIX paths of skipped symlinks.
pub fn copy_tree_no_hardlink(
    src: &Path,
    dst: &Path,
    skip_root_names: &[&str],
) -> io::Result<Vec<String>> {
    let (skipped, _, _, _) = copy_tree_no_hardlink_impl(src, dst, skip_root_names, false, None)?;
    Ok(skipped)
}

/// Same as [`copy_tree_no_hardlink`], and simultaneously computes the SHA-256 manifest of all
/// copied non-`.lake`, non-`.git`, non-`.tmp-*`/`.staging-*` regular files in a single pass.
pub fn copy_tree_no_hardlink_with_manifest(
    src: &Path,
    dst: &Path,
    skip_root_names: &[&str],
) -> io::Result<(Vec<String>, BTreeMap<String, Sha256Hex>)> {
    let (skipped, manifest, _, _) =
        copy_tree_no_hardlink_impl(src, dst, skip_root_names, true, None)?;
    Ok((skipped, manifest))
}

/// Manifest + cached Lean import graph captured in the same single pass as [`copy_tree_no_hardlink`].
pub type CopiedTreeManifestAndImports = (
    Vec<String>,
    BTreeMap<String, Sha256Hex>,
    BTreeMap<String, Vec<String>>,
    BTreeMap<String, String>,
);

/// Same as [`copy_tree_no_hardlink_with_manifest`], and also extracts `mod_imports` and
/// `mod_to_file` from `.lean` file bytes in the exact same single pass (zero extra file reads).
pub fn copy_tree_no_hardlink_with_manifest_and_imports(
    src: &Path,
    dst: &Path,
    skip_root_names: &[&str],
    src_dirs: &[String],
) -> io::Result<CopiedTreeManifestAndImports> {
    copy_tree_no_hardlink_impl(src, dst, skip_root_names, true, Some(src_dirs))
}

fn is_manifest_eligible(rel_path: &Path) -> bool {
    let mut comps = rel_path.components();
    let Some(first) = comps.next() else {
        return false;
    };
    let Some(first_str) = first.as_os_str().to_str() else {
        return false;
    };
    if matches!(first_str, ".lake" | ".git")
        || first_str.starts_with(".tmp-")
        || first_str.starts_with(".staging-")
    {
        return false;
    }
    for comp in comps {
        let Some(s) = comp.as_os_str().to_str() else {
            return false;
        };
        if s.starts_with(".tmp-") || s.starts_with(".staging-") {
            return false;
        }
    }
    true
}

fn copy_tree_no_hardlink_impl(
    src: &Path,
    dst: &Path,
    skip_root_names: &[&str],
    collect_manifest: bool,
    import_src_dirs: Option<&[String]>,
) -> io::Result<CopiedTreeManifestAndImports> {
    fs::create_dir_all(dst)?;
    let mut skipped = Vec::new();
    let mut manifest = BTreeMap::new();
    let mut mod_imports = BTreeMap::new();
    let mut mod_to_file = BTreeMap::new();
    let mut it = WalkDir::new(src)
        .follow_links(false)
        .sort_by_file_name()
        .into_iter();
    while let Some(entry_res) = it.next() {
        let entry = entry_res.map_err(io::Error::from)?;
        let depth = entry.depth();
        if depth == 0 {
            continue;
        }
        let Some(name) = entry.file_name().to_str() else {
            if entry.file_type().is_dir() {
                it.skip_current_dir();
            }
            continue;
        };
        if (depth == 1 && skip_root_names.contains(&name)) || (depth > 1 && name == ".git") {
            if entry.file_type().is_dir() {
                it.skip_current_dir();
            }
            continue;
        }
        let rel_path = entry.path().strip_prefix(src).map_err(io::Error::other)?;
        let ft = entry.file_type();
        if ft.is_symlink() {
            skipped.push(rel_path.to_string_lossy().into_owned());
            continue;
        }
        let target = dst.join(rel_path);
        if ft.is_dir() {
            fs::create_dir_all(&target)?;
        } else if ft.is_file() {
            if target.symlink_metadata().is_ok() {
                let _ = fs::remove_file(&target);
            }
            if collect_manifest && is_manifest_eligible(rel_path) {
                let bytes = fs::read(entry.path())?;
                let sha = sha256_hex(&bytes);
                fs::write(&target, &bytes)?;
                if let Ok(md) = entry.metadata() {
                    let _ = fs::set_permissions(&target, md.permissions());
                }
                let rel_str = rel_path.to_string_lossy().into_owned();
                if let Some(src_dirs) = import_src_dirs
                    && rel_str.ends_with(".lean")
                    && rel_str != "lakefile.lean"
                    && let Some(m) = relpath_to_module(&rel_str, src_dirs)
                {
                    let text = String::from_utf8_lossy(&bytes);
                    mod_to_file.insert(m.clone(), rel_str.clone());
                    mod_imports.insert(m, extract_lean_imports(&text));
                }
                manifest.insert(rel_str, sha);
            } else {
                fs::copy(entry.path(), &target)?;
            }
        }
    }
    Ok((skipped, manifest, mod_imports, mod_to_file))
}

/// Resolve `rel` strictly inside `root_canon` without traversing ANY symlinks (`P0-1`).
///
/// Walks every path component under `root_canon` using `fs::symlink_metadata`:
/// - Rejects any symlinked intermediate directory (`400 symlink_escape`).
/// - Rejects a symlinked leaf whether reading (`allow_missing_leaf == false`) or before
///   overwriting/unlinking (`allow_missing_leaf == true`).
/// - When `allow_missing_leaf == false`, missing components return `404 file_not_found`.
/// - When `allow_missing_leaf == true`, missing trailing components are permitted once all
///   existing prefixes have been verified symlink-free.
pub fn resolve_within_root_no_symlinks(
    root_canon: &Path,
    rel: &RelPath,
    allow_missing_leaf: bool,
) -> Result<PathBuf, ApiError> {
    let root = fs::canonicalize(root_canon).unwrap_or_else(|_| root_canon.to_path_buf());
    let parts: Vec<&str> = rel.as_str().split('/').collect();
    let mut cur = root.clone();

    for (idx, comp) in parts.iter().enumerate() {
        let is_last = idx + 1 == parts.len();
        cur.push(comp);
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(ApiError::bad_request(
                        "symlink_escape",
                        format!("symlink component rejected in path: {}", rel.as_str()),
                    ));
                }
                if !is_last && !meta.file_type().is_dir() {
                    return Err(ApiError::bad_request(
                        "invalid_relpath",
                        format!(
                            "non-directory intermediate component in path: {}",
                            rel.as_str()
                        ),
                    ));
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                if allow_missing_leaf {
                    for rest in &parts[idx + 1..] {
                        cur.push(rest);
                    }
                    return Ok(cur);
                }
                return Err(ApiError::not_found(
                    "file_not_found",
                    format!("file not found: {}", rel.as_str()),
                ));
            }
            Err(e) => {
                return Err(ApiError::server_error(
                    500,
                    "path_check_failed",
                    false,
                    format!("failed inspecting {}: {e}", rel.as_str()),
                ));
            }
        }
    }

    if let Ok(resolved) = fs::canonicalize(&cur)
        && !resolved.starts_with(&root)
    {
        return Err(ApiError::bad_request(
            "symlink_escape",
            format!("resolved path escapes root: {}", rel.as_str()),
        ));
    }

    Ok(cur)
}

/// Resolve `rel` for read-only access inside `root_canon`, permitting symlinks whose
/// canonical target resolves strictly within `root_canon` OR one of `allowed_ro_roots`
/// (registered immutable base/promoted layers), while STILL rejecting any symlink
/// escaping outside `[root_canon] ∪ allowed_ro_roots` (`400 symlink_escape`).
pub fn resolve_readable_within_roots(
    root_canon: &Path,
    rel: &RelPath,
    allowed_ro_roots: &[PathBuf],
) -> Result<PathBuf, ApiError> {
    let root = fs::canonicalize(root_canon).unwrap_or_else(|_| root_canon.to_path_buf());
    let allowed_canon: Vec<PathBuf> = allowed_ro_roots
        .iter()
        .map(|p| fs::canonicalize(p).unwrap_or_else(|_| p.clone()))
        .collect();
    let is_allowed = |resolved: &Path| {
        resolved.starts_with(&root) || allowed_canon.iter().any(|r| resolved.starts_with(r))
    };

    let parts: Vec<&str> = rel.as_str().split('/').collect();
    let mut cur = root.clone();

    for (idx, comp) in parts.iter().enumerate() {
        let is_last = idx + 1 == parts.len();
        cur.push(comp);
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    // First verify this symlink component itself stays within allowed roots.
                    let comp_resolved = fs::canonicalize(&cur).map_err(|e| {
                        if e.kind() == io::ErrorKind::NotFound {
                            ApiError::not_found(
                                "file_not_found",
                                format!("file not found: {}", rel.as_str()),
                            )
                        } else {
                            ApiError::server_error(
                                500,
                                "path_check_failed",
                                false,
                                format!("failed resolving {}: {e}", rel.as_str()),
                            )
                        }
                    })?;
                    if !is_allowed(&comp_resolved) {
                        return Err(ApiError::bad_request(
                            "symlink_escape",
                            format!("symlink escapes allowed roots: {}", rel.as_str()),
                        ));
                    }
                    // Also verify the full target path resolves inside allowed roots.
                    let full = root.join(rel.as_str());
                    let full_resolved = fs::canonicalize(&full).map_err(|e| {
                        if e.kind() == io::ErrorKind::NotFound {
                            ApiError::not_found(
                                "file_not_found",
                                format!("file not found: {}", rel.as_str()),
                            )
                        } else {
                            ApiError::server_error(
                                500,
                                "path_check_failed",
                                false,
                                format!("failed resolving {}: {e}", rel.as_str()),
                            )
                        }
                    })?;
                    if !is_allowed(&full_resolved) {
                        return Err(ApiError::bad_request(
                            "symlink_escape",
                            format!("resolved path escapes allowed roots: {}", rel.as_str()),
                        ));
                    }
                    return Ok(full_resolved);
                }
                if !is_last && !meta.file_type().is_dir() {
                    return Err(ApiError::bad_request(
                        "invalid_relpath",
                        format!(
                            "non-directory intermediate component in path: {}",
                            rel.as_str()
                        ),
                    ));
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                return Err(ApiError::not_found(
                    "file_not_found",
                    format!("file not found: {}", rel.as_str()),
                ));
            }
            Err(e) => {
                return Err(ApiError::server_error(
                    500,
                    "path_check_failed",
                    false,
                    format!("failed inspecting {}: {e}", rel.as_str()),
                ));
            }
        }
    }

    let resolved = fs::canonicalize(&cur).map_err(|e| {
        if e.kind() == io::ErrorKind::NotFound {
            ApiError::not_found(
                "file_not_found",
                format!("file not found: {}", rel.as_str()),
            )
        } else {
            ApiError::server_error(
                500,
                "path_check_failed",
                false,
                format!("failed resolving {}: {e}", rel.as_str()),
            )
        }
    })?;
    if !is_allowed(&resolved) {
        return Err(ApiError::bad_request(
            "symlink_escape",
            format!("resolved path escapes root: {}", rel.as_str()),
        ));
    }
    Ok(cur)
}

/// Pre-flight P0-1 safety check before `OverlayTrie::split_for_writable_paths`:
/// allows existing symlink components ONLY if they are tracked as `ImmutableSymlink`
/// in `trie` AND their canonical target resides inside `allowed_ro_roots`.
/// Rejects any untracked or escaping symlink with `400 symlink_escape`.
pub fn validate_writable_or_tracked_symlink(
    ws_root: &Path,
    rel: &RelPath,
    trie: &OverlayTrie,
    allowed_ro_roots: &[PathBuf],
) -> Result<(), ApiError> {
    let root = fs::canonicalize(ws_root).unwrap_or_else(|_| ws_root.to_path_buf());
    let allowed_canon: Vec<PathBuf> = allowed_ro_roots
        .iter()
        .map(|p| fs::canonicalize(p).unwrap_or_else(|_| p.clone()))
        .collect();
    let parts: Vec<&str> = rel.as_str().split('/').collect();
    let mut cur = root;
    let mut prefix = String::new();

    for (idx, comp) in parts.iter().enumerate() {
        let is_last = idx + 1 == parts.len();
        cur.push(comp);
        if !prefix.is_empty() {
            prefix.push('/');
        }
        prefix.push_str(comp);

        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    if !trie.is_beneath_symlink(&prefix) {
                        return Err(ApiError::bad_request(
                            "symlink_escape",
                            format!(
                                "untracked symlink component rejected in path: {}",
                                rel.as_str()
                            ),
                        ));
                    }
                    let Ok(resolved) = fs::canonicalize(&cur) else {
                        return Err(ApiError::bad_request(
                            "symlink_escape",
                            format!(
                                "dangling symlink component rejected in path: {}",
                                rel.as_str()
                            ),
                        ));
                    };
                    if !allowed_canon.iter().any(|r| resolved.starts_with(r)) {
                        return Err(ApiError::bad_request(
                            "symlink_escape",
                            format!("symlink escapes immutable layers in path: {}", rel.as_str()),
                        ));
                    }
                    // Tracked immutable layer symlink: safe for OverlayTrie::split_for_writable_paths.
                    return Ok(());
                }
                if !is_last && !meta.file_type().is_dir() {
                    return Err(ApiError::bad_request(
                        "invalid_relpath",
                        format!(
                            "non-directory intermediate component in path: {}",
                            rel.as_str()
                        ),
                    ));
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
            Err(e) => {
                return Err(ApiError::server_error(
                    500,
                    "path_check_failed",
                    false,
                    format!("failed inspecting {}: {e}", rel.as_str()),
                ));
            }
        }
    }
    Ok(())
}

/// List direct child entry names inside `dir` without recursing (returns empty set if not a dir).
pub fn list_dir_entries(dir: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Ok(rd) = fs::read_dir(dir) else {
        return out;
    };
    for entry in rd.flatten() {
        if let Some(name) = entry.file_name().to_str() {
            out.insert(name.to_owned());
        }
    }
    out
}

/// Directory listing callback helper for [`OverlayTrie`] using a `layer_id -> PathBuf` map.
pub fn list_layer_dir_from_map(
    layer_paths: &BTreeMap<String, PathBuf>,
    layer_id: &str,
    dir_rel: &str,
) -> BTreeSet<String> {
    let Some(base) = layer_paths.get(layer_id) else {
        return BTreeSet::new();
    };
    let target = if dir_rel.is_empty() {
        base.clone()
    } else {
        base.join(dir_rel)
    };
    list_dir_entries(&target)
}

/// Execute pure [`FsOp`] instructions emitted by [`OverlayTrie`] against `root`.
///
/// Always run inside `tokio::task::spawn_blocking`. NEVER follows symlinks on delete and
/// NEVER creates hardlinks.
pub fn apply_fs_ops(
    root: &Path,
    ops: &[FsOp],
    layer_paths: &BTreeMap<String, PathBuf>,
) -> io::Result<()> {
    for op in ops {
        match op {
            FsOp::MkdirAll { rel } => {
                fs::create_dir_all(root.join(rel))?;
            }
            FsOp::Remove { rel } => {
                let target = root.join(rel);
                match fs::symlink_metadata(&target) {
                    Ok(meta) => {
                        if meta.file_type().is_dir() {
                            fs::remove_dir_all(&target)?;
                        } else {
                            fs::remove_file(&target)?;
                        }
                    }
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => return Err(e),
                }
            }
            FsOp::SymlinkToLayer {
                rel,
                layer_id,
                layer_rel,
            } => {
                let base = layer_paths.get(layer_id).ok_or_else(|| {
                    io::Error::new(
                        io::ErrorKind::NotFound,
                        format!("unknown layer_id {layer_id:?} in SymlinkToLayer"),
                    )
                })?;
                let raw_src = base.join(layer_rel);
                // Canonicalize to resolve directly to the immutable root target (prevents multi-hop
                // chains and avoids dangling links if intermediate promoted layers are evicted).
                let target_path = fs::canonicalize(&raw_src).unwrap_or(raw_src);
                let dst = root.join(rel);
                if let Some(parent) = dst.parent() {
                    fs::create_dir_all(parent)?;
                }
                match fs::symlink_metadata(&dst) {
                    Ok(meta) => {
                        if meta.file_type().is_dir() {
                            fs::remove_dir_all(&dst)?;
                        } else {
                            fs::remove_file(&dst)?;
                        }
                    }
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => return Err(e),
                }
                std::os::unix::fs::symlink(&target_path, &dst)?;
            }
            FsOp::CopyFromLayer {
                rel,
                layer_id,
                layer_rel,
            } => {
                let base = layer_paths.get(layer_id).ok_or_else(|| {
                    io::Error::new(
                        io::ErrorKind::NotFound,
                        format!("unknown layer_id {layer_id:?} in CopyFromLayer"),
                    )
                })?;
                let bytes = fs::read(base.join(layer_rel))?;
                write_file_atomic(&root.join(rel), &bytes)?;
            }
        }
    }
    Ok(())
}

/// Atomically replace `target` with a fresh inode via `tempfile::NamedTempFile::persist` (breaks any symlink/hardlink).
pub fn write_file_atomic(target: &Path, data: &[u8]) -> io::Result<()> {
    let parent = target
        .parent()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "target has no parent dir"))?;
    fs::create_dir_all(parent)?;
    let mut tmp = tempfile::Builder::new()
        .prefix(".tmp-sync-")
        .tempfile_in(parent)?;
    tmp.write_all(data)?;
    tmp.persist(target).map_err(|e| e.error)?;
    Ok(())
}

/// Remove empty parent directories of `path` up to (but never including) `stop_dir`.
pub fn prune_empty_parents(path: &Path, stop_dir: &Path) {
    let stop = fs::canonicalize(stop_dir).unwrap_or_else(|_| stop_dir.to_path_buf());
    let mut cur = path.parent().map(Path::to_path_buf);
    while let Some(dir) = cur {
        let canon = fs::canonicalize(&dir).unwrap_or_else(|_| dir.clone());
        if canon == stop || !canon.starts_with(&stop) {
            break;
        }
        if fs::remove_dir(&dir).is_err() {
            break;
        }
        cur = dir.parent().map(Path::to_path_buf);
    }
}

/// Deduplicate `INBOX_RO` paths for Klone `inbox --isolated`.
///
/// `shell/env.sh`'s `inbox --isolated` automatically read-only binds `LEAN_HOME`, `plan.cwd`,
/// and the canonical targets of `.lake/packages`, symlinked `.lake/build`, and symlinked
/// `.lake/config`. Skipping those (and deduplicating any remaining paths by raw + canonical form)
/// prevents Apptainer's `destination is already in the mount point list` stderr warnings.
fn dedup_inbox_ro_paths(plan: &MountPlan, toolchain_dir: &Path) -> Vec<String> {
    fn record_path(set: &mut HashSet<String>, p: &Path) {
        set.insert(p.to_string_lossy().into_owned());
        if let Ok(canon) = fs::canonicalize(p) {
            set.insert(canon.to_string_lossy().into_owned());
        }
    }

    let mut already_bound = HashSet::new();
    record_path(&mut already_bound, toolchain_dir);
    let cwd = Path::new(&plan.cwd);
    record_path(&mut already_bound, cwd);

    let lake_packages = cwd.join(".lake/packages");
    if lake_packages.is_dir() {
        record_path(&mut already_bound, &lake_packages);
    }
    let lake_build = cwd.join(".lake/build");
    if fs::symlink_metadata(&lake_build)
        .map(|m| m.file_type().is_symlink())
        .unwrap_or(false)
        && lake_build.is_dir()
    {
        record_path(&mut already_bound, &lake_build);
    }
    let lake_config = cwd.join(".lake/config");
    if fs::symlink_metadata(&lake_config)
        .map(|m| m.file_type().is_symlink())
        .unwrap_or(false)
        && lake_config.exists()
    {
        record_path(&mut already_bound, &lake_config);
    }

    let mut out = Vec::new();
    for m in plan.mounts.iter().filter(|m| m.access == Access::ReadOnly) {
        let p = Path::new(&m.host_path);
        let canon_str = fs::canonicalize(p)
            .ok()
            .map(|c| c.to_string_lossy().into_owned());
        if already_bound.contains(&m.host_path)
            || canon_str
                .as_ref()
                .is_some_and(|c| already_bound.contains(c))
        {
            continue;
        }
        already_bound.insert(m.host_path.clone());
        if let Some(c) = canon_str {
            already_bound.insert(c);
        }
        out.push(m.host_path.clone());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_kernel::mount::MountEntry;
    use std::os::unix::fs::symlink;

    fn ro_entry(p: &str) -> MountEntry {
        MountEntry {
            host_path: p.to_owned(),
            mount_path: p.to_owned(),
            access: Access::ReadOnly,
        }
    }

    fn rw_entry(p: &str) -> MountEntry {
        MountEntry {
            host_path: p.to_owned(),
            mount_path: p.to_owned(),
            access: Access::ReadWrite,
        }
    }

    #[test]
    fn klone_inbox_dedups_auto_bound_ro_paths() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let tc = tmp.path().join("tc");
        let base_pkgs = tmp.path().join("base/.lake/packages");
        let base_build = tmp.path().join("base/.lake/build");
        let base_cfg = tmp.path().join("base/.lake/config");
        let extra = tmp.path().join("extra-ro");
        let ws = tmp.path().join("ws");
        fs::create_dir_all(&tc).unwrap();
        fs::create_dir_all(&base_pkgs).unwrap();
        fs::create_dir_all(&base_build).unwrap();
        fs::write(&base_cfg, b"cfg").unwrap();
        fs::create_dir_all(&extra).unwrap();
        fs::create_dir_all(ws.join(".lake")).unwrap();
        symlink(&base_pkgs, ws.join(".lake/packages")).unwrap();
        symlink(&base_build, ws.join(".lake/build")).unwrap();
        symlink(&base_cfg, ws.join(".lake/config")).unwrap();

        let tc_s = fs::canonicalize(&tc)
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let pkgs_s = fs::canonicalize(&base_pkgs)
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let build_s = fs::canonicalize(&base_build)
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let cfg_s = fs::canonicalize(&base_cfg)
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let extra_s = fs::canonicalize(&extra)
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let ws_s = fs::canonicalize(&ws)
            .unwrap()
            .to_string_lossy()
            .into_owned();

        let plan = MountPlan {
            role: DirRole::WritableWorkspace,
            cwd: ws_s.clone(),
            cwd_access: Access::ReadWrite,
            mounts: vec![
                ro_entry(&tc_s),
                ro_entry(&pkgs_s),
                ro_entry(&build_s),
                ro_entry(&cfg_s),
                ro_entry(&extra_s),
                ro_entry(&extra_s),
                rw_entry(&ws_s),
            ],
        };

        let sb = Sandbox::KloneInbox {
            inbox_bin: PathBuf::from("/fake/inbox"),
            extra_ro_binds: vec![],
        };
        let (argv, env) = sb.wrap_command(&plan, &tc, &["lake".to_owned()], &BTreeMap::new());
        assert_eq!(argv[0], "/fake/inbox");
        assert_eq!(argv[1], "--isolated");
        assert_eq!(argv[2], ws_s);
        assert_eq!(env.get("INBOX_RW_LAKE").map(String::as_str), Some("1"));
        assert_eq!(
            env.get("INBOX_RO").map(String::as_str),
            Some(extra_s.as_str()),
            "only non-duplicate extra ro bind should remain in INBOX_RO"
        );
    }

    #[test]
    fn klone_inbox_omits_inbox_ro_when_empty() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let tc = tmp.path().join("tc");
        let slot = tmp.path().join("slot");
        fs::create_dir_all(&tc).unwrap();
        fs::create_dir_all(&slot).unwrap();
        let tc_s = fs::canonicalize(&tc)
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let slot_s = fs::canonicalize(&slot)
            .unwrap()
            .to_string_lossy()
            .into_owned();

        let plan = MountPlan {
            role: DirRole::ReadOnlyEphemeralSlot,
            cwd: slot_s.clone(),
            cwd_access: Access::ReadOnly,
            mounts: vec![ro_entry(&tc_s), ro_entry(&slot_s)],
        };
        let sb = Sandbox::KloneInbox {
            inbox_bin: PathBuf::from("/fake/inbox"),
            extra_ro_binds: vec![],
        };
        let (_argv, env) = sb.wrap_command(&plan, &tc, &["lake".to_owned()], &BTreeMap::new());
        assert_eq!(env.get("INBOX_RW_LAKE").map(String::as_str), Some("0"));
        assert!(!env.contains_key("INBOX_RO"));
    }
}
