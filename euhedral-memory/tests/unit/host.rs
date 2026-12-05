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
