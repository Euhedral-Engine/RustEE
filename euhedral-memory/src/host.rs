//! Probing effective physical host memory limits and availability.
//!
//! Reads the platform snapshot from `euhedral-hardware-utils` and reports total and available
//! physical host memory in bytes without applying any reserve or sizing policy.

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
}

/// Probes the current host's effective physical memory limit and available bytes.
///
/// Delegates to [`euhedral_hardware_utils::monitor::system_snapshot`] and returns `None` if the
/// platform does not provide a snapshot, the snapshot read fails, or the reported memory limit is
/// unknown or unlimited (`0` or `u64::MAX`).
///
/// This function does not apply any reserve fraction or sizing policy; callers decide how to
/// size [`LocationSpec`](crate::LocationSpec) capacities and reserves from the returned bytes.
pub fn probe_host_memory() -> Option<HostMemory> {
    let snapshot = system_snapshot()?;
    HostMemory::from_snapshot(&snapshot)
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
