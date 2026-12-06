use super::*;

fn set(ids: &[usize]) -> CpuSet {
    ids.iter().copied().collect()
}

#[test]
fn cpu_lists() {
    assert_eq!(cpu_list("0-3,6,8-9"), Some(set(&[0, 1, 2, 3, 6, 8, 9])));
    assert_eq!(cpu_list(" 4\n"), Some(set(&[4])));
    assert_eq!(cpu_list(" 0 - 1 , 5 \n"), Some(set(&[0, 1, 5])));
    assert_eq!(cpu_list("1048575"), Some(set(&[1_048_575])));
    for bad in [
        "",
        "  \n",
        "3-1",
        "a",
        "1-b",
        "1,,2",
        "1,",
        ",1",
        "-1",
        "1-",
        "1-2-3",
        "0x3",
        "+1",
        "99999999999",
        "1048576",
    ] {
        assert_eq!(cpu_list(bad), None, "{bad:?}");
    }
}

#[test]
fn cpu_max_quota_and_period() {
    assert_eq!(
        cpu_max("max 100000\n"),
        Some(CpuMax {
            quota_us: None,
            period_us: 100_000
        })
    );
    assert_eq!(
        cpu_max("50000 100000"),
        Some(CpuMax {
            quota_us: Some(50_000),
            period_us: 100_000
        })
    );
    for bad in [
        "",
        "max",
        "max 0",
        "0 100000",
        "-1 100000",
        "x 100000",
        "1 2 3",
        "50000 abc",
    ] {
        assert_eq!(cpu_max(bad), None, "{bad:?}");
    }
}

#[test]
fn stat_lines() {
    let (id, line) = stat_line("cpu3 10 1 5 100 7 2 3 4 0 0").unwrap();
    assert_eq!(id, Some(3));
    assert_eq!((line.iowait, line.steal, line.busy()), (7, 4, 21));
    let (id, old) = stat_line("cpu 10 1 5 100").unwrap();
    assert_eq!((id, old.steal), (None, 0));
    for bad in [
        "cpu3 1 2 3",
        "cpux 1 2 3 4",
        "cpu3 1 2 x 4",
        "intr 1 2 3 4",
        "cpu-1 1 2 3 4",
    ] {
        assert_eq!(stat_line(bad), None, "{bad:?}");
    }
}

#[test]
fn schedstat_lines() {
    assert_eq!(
        schedstat_line("cpu2 0 0 50 10 20 5 900000 123456 77"),
        Some((2, 123_456))
    );
    assert_eq!(schedstat_line("cpu2 0 0 50"), None);
    assert_eq!(schedstat_line("domain0 3 1 2 3 4 5 6 7 8"), None);
}

#[test]
fn meminfo_and_keyed_values() {
    let meminfo = "MemTotal:       16384 kB\nMemAvailable:    8192 kB\nHugePages_Total:    4\n";
    assert_eq!(meminfo_bytes(meminfo, "MemTotal"), Some(16_384 * 1024));
    assert_eq!(meminfo_bytes(meminfo, "HugePages_Total"), Some(4));
    assert_eq!(meminfo_bytes(meminfo, "Mem"), None);
    let stat = "usage_usec 500\nthrottled_usec 20\nnr_periods 3\n";
    assert_eq!(keyed(stat, "usage_usec"), Some(500));
    assert_eq!(keyed(stat, "throttled"), None);
    assert_eq!(keyed("usage_usec x", "usage_usec"), None);
    assert!(keyed_line(stat, "nr_periods").is_some());
}

#[test]
fn psi_totals() {
    let psi = "some avg10=0.00 avg60=0.00 avg300=0.00 total=1234\nfull avg10=0.00 avg60=0.00 avg300=0.00 total=99\n";
    assert_eq!(psi_some_total_ns(psi), Some(1_234_000));
    assert_eq!(psi_some_total_ns("full total=5"), None);
    assert_eq!(psi_some_total_ns("some avg10=1 total=x"), None);
}

#[test]
fn diskstats_lines() {
    let line = "   8       0 sda 100 0 2000 30 50 0 4000 70 3 90 100 0 0 0 0";
    let disk = diskstats_line(line).unwrap();
    assert_eq!(disk.name, "sda");
    assert_eq!(
        (disk.reads, disk.sectors_read, disk.read_ms),
        (100, 2000, 30)
    );
    assert_eq!(
        (
            disk.writes,
            disk.sectors_written,
            disk.write_ms,
            disk.in_flight
        ),
        (50, 4000, 70, 3)
    );
    assert_eq!(diskstats_line("8 0 sda 1 2 3"), None);
    assert_eq!(
        diskstats_line("8 0 sda 1 0 x 30 50 0 4000 70 3 90 100"),
        None
    );
}

#[test]
fn io_stat_totals() {
    let io = "8:0 rbytes=100 wbytes=50 rios=1 wios=2 dbytes=0 dios=0\n253:0 rbytes=10 wbytes=5\n";
    assert_eq!(io_stat_bytes(io), Some(165));
    assert_eq!(io_stat_bytes(""), Some(0));
    assert_eq!(io_stat_bytes("8:0 rbytes=x"), None);
}

#[test]
fn sizes_and_mount_paths() {
    assert_eq!(size_bytes("32K"), Some(32 << 10));
    assert_eq!(size_bytes("2M\n"), Some(2 << 20));
    assert_eq!(size_bytes("1G"), Some(1 << 30));
    assert_eq!(size_bytes("4096"), Some(4096));
    assert_eq!(size_bytes("K"), None);
    assert_eq!(
        unescape_mount_path("/mnt/with\\040space"),
        "/mnt/with space"
    );
    assert_eq!(unescape_mount_path("/trailing\\04"), "/trailing\\04");
}
