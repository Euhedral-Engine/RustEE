//! Probing effective physical host memory limits and availability.
//!
//! Reads the platform snapshot from `euhedral-hardware-utils` (bounded on Linux by `/proc/meminfo`)
//! and reports total and available physical host memory in bytes without applying any reserve or
//! sizing policy.

#[cfg(target_os = "linux")]
use std::fs;

use euhedral_hardware_utils::monitor::{SystemSnapshot, system_snapshot};

/// Effective physical host memory bounds, in bytes.
///
/// `available` is always less than or equal to `total`. On containerized or job-constrained
/// hosts (such as Linux cgroups or Windows job objects), `total` reflects the effective memory
/// hard limit and `available` accounts for reclaimable page cache (`inactive_file_bytes`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HostMemory {
    /// Effective physical host memory limit in bytes (physical RAM, or the active cgroup/job
    /// hard limit when lower).
    pub total: u64,
    /// Physical host memory in bytes currently available to claim without swapping
    /// (`available <= total`).
    pub available: u64,
}

impl HostMemory {
    /// Derives [`HostMemory`] from a [`SystemSnapshot`].
    ///
    /// Computes headroom from the snapshot's own scope (`memory_limit_bytes` and
    /// `memory_usage_bytes - inactive_file_bytes`). On Linux, [`probe_host_memory`] additionally
    /// bounds this scope reading by physical host availability from `/proc/meminfo`.
    ///
    /// Returns `None` when the snapshot reports an unknown or unlimited memory limit
    /// (`memory_limit_bytes == 0` or `memory_limit_bytes == u64::MAX`).
    ///
    /// Reclaimable page cache (`inactive_file_bytes`) is subtracted from `memory_usage_bytes`
    /// with saturation before subtracting the working set from `memory_limit_bytes`, so
    /// `available` saturates cleanly to `[0, total]`.
    pub fn from_snapshot(snapshot: &SystemSnapshot) -> Option<Self> {
        let total = snapshot.memory_limit_bytes;
        if total == 0 || total == u64::MAX {
            return None;
        }
        let working_set = snapshot
            .memory_usage_bytes
            .saturating_sub(snapshot.inactive_file_bytes);
        let available = total.saturating_sub(working_set);
        Some(Self { total, available })
    }

    #[cfg(any(target_os = "linux", test))]
    fn clamp_to(self, bound: Self) -> Self {
        let total = self.total.min(bound.total);
        let available = self.available.min(bound.available).min(total);
        Self { total, available }
    }
}

#[cfg(any(target_os = "linux", test))]
fn parse_meminfo_bytes(rest: &str) -> Option<u64> {
    let mut parts = rest.split_whitespace();
    let value = parts.next()?.parse::<u64>().ok()?;
    let bytes = match parts.next() {
        Some("kB" | "KB") => value.checked_mul(1024)?,
        Some("B") | None => value,
        Some(_) => return None,
    };
    if parts.next().is_some() {
        return None;
    }
    Some(bytes)
}

#[cfg(any(target_os = "linux", test))]
fn parse_linux_meminfo(text: &str) -> Option<HostMemory> {
    let mut total = None;
    let mut available = None;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("MemTotal:") {
            total = Some(parse_meminfo_bytes(rest)?);
        } else if let Some(rest) = line.strip_prefix("MemAvailable:") {
            available = Some(parse_meminfo_bytes(rest)?);
        }
        if total.is_some() && available.is_some() {
            break;
        }
    }
    let total = total?;
    let available = available?;
    if total == 0 || total == u64::MAX {
        return None;
    }
    Some(HostMemory {
        total,
        available: available.min(total),
    })
}

/// Probes the current host's effective physical memory limit and available bytes.
///
/// Delegates to [`euhedral_hardware_utils::monitor::system_snapshot`] and returns `None` if the
/// platform does not provide a snapshot, the snapshot read fails, or the reported memory limit is
/// unknown or unlimited (`0` or `u64::MAX`).
///
/// On Linux, the snapshot reading is additionally clamped against `/proc/meminfo` (`MemTotal` and
/// `MemAvailable`) so an uncapped cgroup scope cannot over-report host-wide available memory; if
/// only one of the two sources succeeds, that reading is returned.
///
/// This function does not apply any reserve fraction or sizing policy; callers decide how to
/// size [`LocationSpec`](crate::LocationSpec) capacities and reserves from the returned bytes.
pub fn probe_host_memory() -> Option<HostMemory> {
    let scope = system_snapshot().and_then(|snapshot| HostMemory::from_snapshot(&snapshot));
    #[cfg(target_os = "linux")]
    {
        let host = fs::read_to_string("/proc/meminfo")
            .ok()
            .and_then(|text| parse_linux_meminfo(&text));
        match (scope, host) {
            (Some(scope), Some(host)) => Some(scope.clamp_to(host)),
            (Some(scope), None) => Some(scope),
            (None, Some(host)) => Some(host),
            (None, None) => None,
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        scope
    }
}

#[cfg(test)]
#[path = "../tests/unit/host.rs"]
mod tests;
