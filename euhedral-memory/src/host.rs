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
mod tests {
    use super::*;
    use euhedral_hardware_utils::util::CpuSet;

    fn snapshot_with_memory(limit: u64, usage: u64, inactive_file: u64) -> SystemSnapshot {
        SystemSnapshot::new(
            0,
            1,
            1.0,
            0,
            0,
            0,
            CpuSet::range(0, 1),
            &[0.0],
            limit,
            usage,
            inactive_file,
            0,
        )
        .expect("valid test snapshot")
    }

    #[test]
    fn from_snapshot_returns_none_for_zero_or_unlimited_limit() {
        let zero = snapshot_with_memory(0, 0, 0);
        assert_eq!(HostMemory::from_snapshot(&zero), None);

        let unlimited = snapshot_with_memory(u64::MAX, 1 << 30, 0);
        assert_eq!(HostMemory::from_snapshot(&unlimited), None);
    }

    #[test]
    fn from_snapshot_computes_bare_host_available_memory() {
        const GIB: u64 = 1 << 30;
        let snap = snapshot_with_memory(64 * GIB, 24 * GIB, 0);
        assert_eq!(
            HostMemory::from_snapshot(&snap),
            Some(HostMemory {
                total: 64 * GIB,
                available: 40 * GIB,
            })
        );
    }

    #[test]
    fn from_snapshot_subtracts_reclaimable_inactive_file_for_cgroup_reading() {
        const GIB: u64 = 1 << 30;
        // Cgroup limit 16 GiB, current usage 10 GiB including 3 GiB reclaimable inactive file:
        // working set is 7 GiB, leaving 9 GiB available.
        let snap = snapshot_with_memory(16 * GIB, 10 * GIB, 3 * GIB);
        assert_eq!(
            HostMemory::from_snapshot(&snap),
            Some(HostMemory {
                total: 16 * GIB,
                available: 9 * GIB,
            })
        );
    }

    #[test]
    fn from_snapshot_clamps_available_to_total_when_inactive_exceeds_usage() {
        const GIB: u64 = 1 << 30;
        // Skew between reading memory.current and memory.stat can report inactive_file > usage.
        let snap = snapshot_with_memory(16 * GIB, 2 * GIB, 5 * GIB);
        assert_eq!(
            HostMemory::from_snapshot(&snap),
            Some(HostMemory {
                total: 16 * GIB,
                available: 16 * GIB,
            })
        );
    }

    #[test]
    fn from_snapshot_saturates_available_to_zero_when_working_set_exceeds_limit() {
        const GIB: u64 = 1 << 30;
        let snap = snapshot_with_memory(8 * GIB, 12 * GIB, 2 * GIB);
        assert_eq!(
            HostMemory::from_snapshot(&snap),
            Some(HostMemory {
                total: 8 * GIB,
                available: 0,
            })
        );

        let exact_full = snapshot_with_memory(8 * GIB, 8 * GIB, 0);
        assert_eq!(
            HostMemory::from_snapshot(&exact_full),
            Some(HostMemory {
                total: 8 * GIB,
                available: 0,
            })
        );
    }

    #[test]
    fn clamp_to_bounds_uncapped_systemd_scope_by_host_available() {
        const GIB: u64 = 1 << 30;
        let scope = HostMemory {
            total: 64 * GIB,
            available: 59 * GIB,
        };
        let host = HostMemory {
            total: 64 * GIB,
            available: 36 * GIB,
        };
        assert_eq!(
            scope.clamp_to(host),
            HostMemory {
                total: 64 * GIB,
                available: 36 * GIB,
            }
        );
    }

    #[test]
    fn clamp_to_preserves_capped_cgroup_container_headroom() {
        const GIB: u64 = 1 << 30;
        let scope = HostMemory {
            total: 8 * GIB,
            available: 6 * GIB,
        };
        let host = HostMemory {
            total: 64 * GIB,
            available: 36 * GIB,
        };
        assert_eq!(
            scope.clamp_to(host),
            HostMemory {
                total: 8 * GIB,
                available: 6 * GIB,
            }
        );
    }

    #[test]
    fn clamp_to_bounds_overcommitted_container_by_host_available_and_total() {
        const GIB: u64 = 1 << 30;
        let scope = HostMemory {
            total: 16 * GIB,
            available: 12 * GIB,
        };
        let host = HostMemory {
            total: 64 * GIB,
            available: 4 * GIB,
        };
        assert_eq!(
            scope.clamp_to(host),
            HostMemory {
                total: 16 * GIB,
                available: 4 * GIB,
            }
        );

        let smaller_host = HostMemory {
            total: 12 * GIB,
            available: 4 * GIB,
        };
        assert_eq!(
            scope.clamp_to(smaller_host),
            HostMemory {
                total: 12 * GIB,
                available: 4 * GIB,
            }
        );
    }

    #[test]
    fn parse_linux_meminfo_parses_kb_and_bytes_and_clamps_available() {
        let meminfo = "\
MemTotal:       67108864 kB
MemFree:        12345678 kB
MemAvailable:   37748736 kB
Buffers:         1048576 kB
";
        assert_eq!(
            parse_linux_meminfo(meminfo),
            Some(HostMemory {
                total: 67_108_864 * 1024,
                available: 37_748_736 * 1024,
            })
        );

        let bytes_and_unitless = "MemTotal: 8589934592 B\nMemAvailable: 4294967296\n";
        assert_eq!(
            parse_linux_meminfo(bytes_and_unitless),
            Some(HostMemory {
                total: 8_589_934_592,
                available: 4_294_967_296,
            })
        );

        let available_over_total = "MemTotal: 1024 kB\nMemAvailable: 2048 kB\n";
        assert_eq!(
            parse_linux_meminfo(available_over_total),
            Some(HostMemory {
                total: 1024 * 1024,
                available: 1024 * 1024,
            })
        );
    }

    #[test]
    fn parse_linux_meminfo_rejects_missing_or_malformed_entries() {
        assert_eq!(parse_linux_meminfo("MemTotal: 67108864 kB\n"), None);
        assert_eq!(parse_linux_meminfo("MemAvailable: 37748736 kB\n"), None);
        assert_eq!(
            parse_linux_meminfo("MemTotal: 0 kB\nMemAvailable: 0 kB\n"),
            None
        );
        assert_eq!(
            parse_linux_meminfo("MemTotal: notanumber kB\nMemAvailable: 1024 kB\n"),
            None
        );
        assert_eq!(
            parse_linux_meminfo("MemTotal: 1024 MiB\nMemAvailable: 512 kB\n"),
            None
        );
        assert_eq!(
            parse_linux_meminfo("MemTotal: 1024 kB extra\nMemAvailable: 512 kB\n"),
            None
        );
        assert_eq!(
            parse_linux_meminfo(&format!(
                "MemTotal: {} kB\nMemAvailable: 512 kB\n",
                u64::MAX
            )),
            None
        );
    }

    #[test]
    fn probe_host_memory_returns_consistent_reading_on_supported_host() {
        let mem = probe_host_memory().expect("supported host should report physical memory");
        assert!(mem.total > 0, "total host memory must be positive");
        assert!(
            mem.available <= mem.total,
            "available ({}) must not exceed total ({})",
            mem.available,
            mem.total
        );
    }
}
