//! Sharded content-addressed `BlobStore` (`work_root/blobs/<aa>/<sha256>`) with strict
//! SHA-256 + base64 validation, 64 MiB per-blob guard, atomic temp+rename writes, and pinning.

use base64::Engine as _;
use lean_kernel::types::{ApiError, Sha256Hex, sha256_hex};
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime};

/// Maximum allowed decoded size for a single blob (64 MiB).
pub const MAX_BLOB_BYTES: usize = 64 * 1024 * 1024;

#[derive(Debug, Default)]
struct PinState {
    counts: HashMap<String, usize>,
}

/// RAII guard pinning a set of blob digests against concurrent pruning.
pub struct BlobPinGuard {
    state: Arc<Mutex<PinState>>,
    keys: Vec<String>,
}

impl Drop for BlobPinGuard {
    fn drop(&mut self) {
        if let Ok(mut guard) = self.state.lock() {
            for k in &self.keys {
                if let Some(c) = guard.counts.get_mut(k) {
                    if *c <= 1 {
                        guard.counts.remove(k);
                    } else {
                        *c -= 1;
                    }
                }
            }
        }
    }
}

/// Thread-safe content-addressed on-disk blob store.
#[derive(Debug, Clone)]
pub struct BlobStore {
    root_dir: PathBuf,
    pins: Arc<Mutex<PinState>>,
}

impl BlobStore {
    pub fn new(work_root: &Path) -> Result<Self, ApiError> {
        let root_dir = work_root.join("blobs");
        fs::create_dir_all(&root_dir).map_err(|e| {
            ApiError::server_error(
                500,
                "blob_store_init_failed",
                false,
                format!("failed to create blob store {}: {e}", root_dir.display()),
            )
        })?;
        Ok(Self {
            root_dir,
            pins: Arc::new(Mutex::new(PinState::default())),
        })
    }

    pub fn path_for(&self, sha: &Sha256Hex) -> PathBuf {
        let hex = sha.as_str();
        self.root_dir.join(&hex[..2]).join(hex)
    }

    pub fn has_blob(&self, sha: &Sha256Hex) -> bool {
        self.path_for(sha).is_file()
    }

    pub fn read_blob(&self, sha: &Sha256Hex) -> Option<Vec<u8>> {
        fs::read(self.path_for(sha)).ok()
    }

    pub fn pin_blobs<'a>(&self, shas: impl IntoIterator<Item = &'a Sha256Hex>) -> BlobPinGuard {
        let mut keys: Vec<String> = shas.into_iter().map(|s| s.as_str().to_owned()).collect();
        keys.sort();
        keys.dedup();
        if let Ok(mut guard) = self.pins.lock() {
            for k in &keys {
                *guard.counts.entry(k.clone()).or_insert(0) += 1;
            }
        }
        BlobPinGuard {
            state: Arc::clone(&self.pins),
            keys,
        }
    }

    /// Validate digests & base64 payloads, enforce 64 MiB limit, and atomically write blobs.
    /// Returns `(stored_count, total_bytes)`.
    pub fn store_base64_blobs(
        &self,
        blobs: &BTreeMap<String, String>,
    ) -> Result<(usize, usize), ApiError> {
        let engine = base64::engine::general_purpose::STANDARD;
        let mut stored = 0usize;
        let mut total_bytes = 0usize;

        for (raw_sha, b64_payload) in blobs {
            let sha = Sha256Hex::parse(&raw_sha.to_ascii_lowercase())?;
            // Reject obviously oversized base64 payloads before decoding.
            if b64_payload.len() > (MAX_BLOB_BYTES / 3 + 2) * 4 {
                return Err(ApiError::new(
                    413,
                    "blob_too_large",
                    lean_kernel::types::Blame::Client,
                    false,
                    format!("blob {sha} exceeds maximum size ({MAX_BLOB_BYTES} bytes)"),
                ));
            }
            let raw = engine.decode(b64_payload.as_bytes()).map_err(|e| {
                ApiError::bad_request(
                    "invalid_base64",
                    format!("invalid base64 payload for blob {sha}: {e}"),
                )
            })?;
            if raw.len() > MAX_BLOB_BYTES {
                return Err(ApiError::new(
                    413,
                    "blob_too_large",
                    lean_kernel::types::Blame::Client,
                    false,
                    format!("blob {sha} exceeds maximum size ({MAX_BLOB_BYTES} bytes)"),
                ));
            }
            let actual = sha256_hex(&raw);
            if actual != sha {
                return Err(ApiError::bad_request(
                    "blob_digest_mismatch",
                    format!("blob content digest mismatch: expected {sha}, got {actual}"),
                ));
            }

            let dst = self.path_for(&sha);
            if !dst.is_file() {
                let parent = dst.parent().unwrap_or(&self.root_dir);
                fs::create_dir_all(parent).map_err(|e| {
                    ApiError::server_error(
                        500,
                        "blob_write_failed",
                        false,
                        format!("failed to create blob shard dir: {e}"),
                    )
                })?;
                let mut tmp = tempfile::Builder::new()
                    .prefix(".tmp-blob-")
                    .tempfile_in(parent)
                    .map_err(|e| {
                        ApiError::server_error(
                            500,
                            "blob_write_failed",
                            false,
                            format!("failed to create temp blob for {sha}: {e}"),
                        )
                    })?;
                std::io::Write::write_all(&mut tmp, &raw)
                    .and_then(|()| tmp.persist(&dst).map(|_| ()).map_err(|e| e.error))
                    .map_err(|e| {
                        ApiError::server_error(
                            500,
                            "blob_write_failed",
                            false,
                            format!("failed to write blob {sha}: {e}"),
                        )
                    })?;
            }
            stored += 1;
            total_bytes = total_bytes.saturating_add(raw.len());
        }

        Ok((stored, total_bytes))
    }

    /// Prune unpinned blobs older than `max_age` or oldest-first above `max_bytes`.
    pub fn prune(&self, max_age: Option<Duration>, max_bytes: Option<u64>) -> (usize, u64) {
        if max_age.is_none() && max_bytes.is_none() {
            return (0, 0);
        }
        let now = SystemTime::now();
        let mut entries: Vec<(SystemTime, u64, String, PathBuf)> = Vec::new();
        let Ok(shards) = fs::read_dir(&self.root_dir) else {
            return (0, 0);
        };
        for shard in shards.flatten() {
            let shard_path = shard.path();
            if !shard_path.is_dir()
                || shard
                    .file_name()
                    .to_str()
                    .is_some_and(|n| n.starts_with('.'))
            {
                continue;
            }
            let Ok(files) = fs::read_dir(&shard_path) else {
                continue;
            };
            for f in files.flatten() {
                let name = f.file_name();
                let Some(sha) = name.to_str() else { continue };
                if sha.starts_with('.') {
                    continue;
                }
                let Ok(meta) = f.metadata() else { continue };
                if !meta.is_file() {
                    continue;
                }
                let mtime = meta.modified().unwrap_or(SystemTime::UNIX_EPOCH);
                entries.push((mtime, meta.len(), sha.to_owned(), f.path()));
            }
        }

        let mut removed = 0usize;
        let mut freed = 0u64;
        let mut survivors = Vec::new();

        for (mtime, size, sha, path) in entries {
            let expired =
                max_age.is_some_and(|age| now.duration_since(mtime).unwrap_or_default() >= age);
            if expired {
                let is_pinned = self
                    .pins
                    .lock()
                    .map(|g| g.counts.get(&sha).copied().unwrap_or(0) > 0)
                    .unwrap_or(true);
                if !is_pinned && fs::remove_file(&path).is_ok() {
                    removed += 1;
                    freed = freed.saturating_add(size);
                    continue;
                }
            }
            survivors.push((mtime, size, sha, path));
        }

        if let Some(limit) = max_bytes {
            let mut total: u64 = survivors.iter().map(|e| e.1).sum();
            if total > limit {
                survivors.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.2.cmp(&b.2)));
                for (_mtime, size, sha, path) in survivors {
                    if total <= limit {
                        break;
                    }
                    let is_pinned = self
                        .pins
                        .lock()
                        .map(|g| g.counts.get(&sha).copied().unwrap_or(0) > 0)
                        .unwrap_or(true);
                    if !is_pinned && fs::remove_file(&path).is_ok() {
                        removed += 1;
                        freed = freed.saturating_add(size);
                        total = total.saturating_sub(size);
                    }
                }
            }
        }

        (removed, freed)
    }
}
