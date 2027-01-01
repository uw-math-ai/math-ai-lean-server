//! Declarative sandbox `MountPlan`, directory role policies, deterministic `mount_fingerprint()`,
//! and pure `bwrap` argument generation.

use crate::types::{ApiError, Sha256Hex, sha256_hex};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Mount access mode for a host path exposed inside the sandbox.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Access {
    ReadOnly,
    ReadWrite,
}

/// Strategy for linking immutable dependency trees (e.g., `.lake/packages`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LinkMode {
    ReadOnlySymlink,
}

/// Strategy for copying files from immutable layers into slots or workspaces.
///
/// Hardlinking is intentionally unrepresentable to prevent accidental mutation of
/// immutable promoted layers through writable workspaces.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CopyMode {
    CopyNoHardlink,
    CowCopy,
}

/// Strategy for `.lake/build` and `.lake/config` materialization per directory role.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LakeSubdirStrategy {
    ReadOnlySymlink,
    CowCopy,
    ReadOnlyMount,
}

/// Typed directory role governing mount permissions and materialization invariants.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DirRole {
    ReadOnlyEphemeralSlot,
    WritableWorkspace,
    ReadOnlyAxiomsProbe,
}

/// Materialization invariants derived purely from [`DirRole`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct MaterializationPolicy {
    pub cwd_access: Access,
    pub lake_packages: LinkMode,
    pub lake_build: LakeSubdirStrategy,
    pub lake_config: LakeSubdirStrategy,
    pub seeded_sources: CopyMode,
    pub separate_scratch_rw: bool,
}

impl DirRole {
    pub const fn cwd_access(self) -> Access {
        match self {
            Self::ReadOnlyEphemeralSlot | Self::ReadOnlyAxiomsProbe => Access::ReadOnly,
            Self::WritableWorkspace => Access::ReadWrite,
        }
    }

    pub const fn materialization_policy(self) -> MaterializationPolicy {
        match self {
            Self::ReadOnlyEphemeralSlot => MaterializationPolicy {
                cwd_access: Access::ReadOnly,
                lake_packages: LinkMode::ReadOnlySymlink,
                lake_build: LakeSubdirStrategy::ReadOnlySymlink,
                lake_config: LakeSubdirStrategy::ReadOnlySymlink,
                seeded_sources: CopyMode::CopyNoHardlink,
                separate_scratch_rw: false,
            },
            Self::WritableWorkspace => MaterializationPolicy {
                cwd_access: Access::ReadWrite,
                lake_packages: LinkMode::ReadOnlySymlink,
                lake_build: LakeSubdirStrategy::CowCopy,
                lake_config: LakeSubdirStrategy::CowCopy,
                seeded_sources: CopyMode::CopyNoHardlink,
                separate_scratch_rw: false,
            },
            Self::ReadOnlyAxiomsProbe => MaterializationPolicy {
                cwd_access: Access::ReadOnly,
                lake_packages: LinkMode::ReadOnlySymlink,
                lake_build: LakeSubdirStrategy::ReadOnlyMount,
                lake_config: LakeSubdirStrategy::ReadOnlyMount,
                seeded_sources: CopyMode::CopyNoHardlink,
                separate_scratch_rw: false,
            },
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

/// Single host-to-sandbox bind mount entry.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct MountEntry {
    pub host_path: String,
    pub mount_path: String,
    pub access: Access,
}

/// Input specification for constructing a validated [`MountPlan`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MountPlanSpec {
    pub role: DirRole,
    pub cwd: String,
    pub toolchain_dir: String,
    pub project_root: Option<String>,
    pub promoted_layers_root: Option<String>,
    pub lake_packages_resolved: Option<String>,
    pub scratch_dir: Option<String>,
    pub extra_ro_binds: Vec<String>,
    pub extra_rw_binds: Vec<String>,
}

/// Validated, immutable sandbox mount plan with deterministic fingerprinting.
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
            format!("{label} must be a non-empty absolute path without control chars"),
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
                format!("{label} must not contain '.' or '..' segments: {raw:?}"),
            ));
        }
        parts.push(seg);
    }
    if parts.is_empty() {
        Ok("/".to_owned())
    } else {
        Ok(format!("/{}", parts.join("/")))
    }
}

fn is_same_or_nested(path: &str, ancestor: &str) -> bool {
    if path == ancestor {
        return true;
    }
    if ancestor == "/" {
        return path.starts_with('/');
    }
    path.starts_with(ancestor) && path.as_bytes().get(ancestor.len()) == Some(&b'/')
}

impl MountPlan {
    /// Build a validated [`MountPlan`] enforcing all [`DirRole`] access invariants by construction.
    pub fn build(spec: MountPlanSpec) -> Result<Self, ApiError> {
        let cwd = normalize_abs_path(&spec.cwd, "cwd")?;
        let toolchain_dir = normalize_abs_path(&spec.toolchain_dir, "toolchain_dir")?;
        let cwd_access = spec.role.cwd_access();

        let mut ro_paths: BTreeSet<String> = BTreeSet::new();
        let mut rw_paths: BTreeSet<String> = BTreeSet::new();
        let mut protected_ro: Vec<String> = vec![toolchain_dir.clone()];

        ro_paths.insert(toolchain_dir);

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
            // When `project_root` lives inside `promoted_layers_root`, the parent root is
            // already mounted `:ro` once, keeping `mount_fingerprint()` invariant across rebases.
            let covered_by_promoted = promoted_root
                .as_deref()
                .is_some_and(|root| is_same_or_nested(&p, root));
            if !covered_by_promoted {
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

        match spec.role {
            DirRole::ReadOnlyEphemeralSlot | DirRole::ReadOnlyAxiomsProbe => {
                protected_ro.push(cwd.clone());
                ro_paths.insert(cwd.clone());
                if let Some(scratch) = spec.scratch_dir {
                    rw_paths.insert(normalize_abs_path(&scratch, "scratch_dir")?);
                }
            }
            DirRole::WritableWorkspace => {
                rw_paths.insert(cwd.clone());
                if let Some(scratch) = spec.scratch_dir {
                    rw_paths.insert(normalize_abs_path(&scratch, "scratch_dir")?);
                }
            }
        }

        for raw in spec.extra_rw_binds {
            let p = normalize_abs_path(&raw, "extra_rw_bind")?;
            rw_paths.insert(p);
        }

        // Enforce that no RW mount can write to or wrap a protected immutable RO root.
        for rw in &rw_paths {
            for prot in &protected_ro {
                if is_same_or_nested(rw, prot) || is_same_or_nested(prot, rw) {
                    return Err(ApiError::bad_request(
                        "mount_access_violation",
                        format!(
                            "read-write mount {rw:?} conflicts with protected read-only path {prot:?}"
                        ),
                    ));
                }
            }
        }

        // Collapse any `ro_paths` entry nested under an ancestor already in `ro_paths`
        // (e.g. `/work/promoted-layers/layer1/.lake/build` under `/work/promoted-layers`)
        // so `mount_fingerprint()` is 100% invariant across rebases.
        // Because `BTreeSet<String>` yields shorter path prefixes before descendants,
        // every ancestor is visited before any of its children.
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

    /// Deterministically hash the role, cwd, cwd access mode, and every mount entry.
    pub fn mount_fingerprint(&self) -> Sha256Hex {
        let mut buf = String::new();
        buf.push_str("role=");
        buf.push_str(self.role.tag());
        buf.push('\n');
        buf.push_str("cwd=");
        buf.push_str(&self.cwd);
        buf.push('\n');
        buf.push_str("cwd_access=");
        buf.push_str(match self.cwd_access {
            Access::ReadOnly => "ro",
            Access::ReadWrite => "rw",
        });
        buf.push('\n');

        let mut sorted_mounts = self.mounts.clone();
        sorted_mounts.sort();
        for m in sorted_mounts {
            let mode = match m.access {
                Access::ReadOnly => "ro",
                Access::ReadWrite => "rw",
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

    /// Returns `true` iff any mount target or access mode changed between `before` and `after`,
    /// requiring a warm sandboxed LSP session to be evicted and restarted.
    pub fn requires_sandbox_restart(before: &Self, after: &Self) -> bool {
        before.mount_fingerprint() != after.mount_fingerprint()
    }

    /// Pure `bwrap` command-line argument generator (no filesystem probes or spawning).
    pub fn to_bwrap_args(
        &self,
        bwrap_bin: &str,
        standard_ro_binds: &[&str],
        env: &BTreeMap<String, String>,
        argv: &[String],
    ) -> Vec<String> {
        let mut cmd: Vec<String> = vec![
            bwrap_bin.to_owned(),
            "--die-with-parent".to_owned(),
            "--unshare-net".to_owned(),
            "--unshare-pid".to_owned(),
            "--unshare-ipc".to_owned(),
            "--unshare-uts".to_owned(),
            "--proc".to_owned(),
            "/proc".to_owned(),
            "--dev".to_owned(),
            "/dev".to_owned(),
            "--tmpfs".to_owned(),
            "/tmp".to_owned(),
            "--clearenv".to_owned(),
        ];

        let mut seen_ro: BTreeSet<(&str, &str)> = BTreeSet::new();
        for &raw in standard_ro_binds {
            if seen_ro.insert((raw, raw)) {
                cmd.push("--ro-bind".to_owned());
                cmd.push(raw.to_owned());
                cmd.push(raw.to_owned());
            }
        }

        for m in &self.mounts {
            if m.access == Access::ReadOnly
                && seen_ro.insert((m.host_path.as_str(), m.mount_path.as_str()))
            {
                cmd.push("--ro-bind".to_owned());
                cmd.push(m.host_path.clone());
                cmd.push(m.mount_path.clone());
            }
        }

        let mut seen_rw: BTreeSet<(&str, &str)> = BTreeSet::new();
        for m in &self.mounts {
            if m.access == Access::ReadWrite
                && seen_rw.insert((m.host_path.as_str(), m.mount_path.as_str()))
            {
                cmd.push("--bind".to_owned());
                cmd.push(m.host_path.clone());
                cmd.push(m.mount_path.clone());
            }
        }

        for (k, v) in env {
            cmd.push("--setenv".to_owned());
            cmd.push(k.clone());
            cmd.push(v.clone());
        }

        cmd.push("--chdir".to_owned());
        cmd.push(self.cwd.clone());
        cmd.push("--".to_owned());
        cmd.extend(argv.iter().cloned());
        cmd
    }
}
