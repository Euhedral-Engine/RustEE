use super::*;

fn utilization(cpus: &[usize], pressure: Vec<f64>) -> HardwareUtilization {
    HardwareUtilization::new(HardwareUtilizationParts {
        timestamp_ns: 17,
        quota_cpus: cpus.len() as f64,
        period_ns: 100,
        global_effective_cpus: cpus.iter().copied().collect(),
        per_quota_cpu_throttle_ratio: vec![0.0; pressure.len()],
        per_cpu_scheduler_stall: vec![0.1; pressure.len()],
        per_quota_cpu_pressure: pressure,
        global_memory_pool: 1_000,
        per_cpu_memory_pool: 100,
        total_memory_utilization: 0.25,
        mem_per_cpu_usage_bytes: 25,
        ..Default::default()
    })
}

#[test]
fn sanitizes_ratios_quota_and_telemetry() {
    let value = HardwareUtilization::new(HardwareUtilizationParts {
        quota_cpus: 9.0,
        quota_cpu_usage: 3.0,
        global_effective_cpus: CpuSet::range(0, 2),
        cpu_throttle_ratio: f64::NAN,
        per_quota_cpu_pressure: vec![-1.0, 2.0, f64::INFINITY],
        total_memory_utilization: -0.0,
        disk_io_bytes_per_second: f64::INFINITY,
        disk_io_pressure: 0.5,
        ..Default::default()
    });
    assert_eq!(value.quota_cpus, 2.0);
    assert_eq!(value.quota_cpu_usage, 1.0);
    assert_eq!(value.cpu_throttle_ratio, 0.0);
    assert_eq!(&*value.per_quota_cpu_pressure, &[0.0, 1.0, 0.0]);
    assert!(value.total_memory_utilization.is_sign_positive());
    assert_eq!(value.disk_io_bytes_per_second, f64::MAX);
    assert_eq!(value.disk_io_pressure, 0.5);
    let fractional = HardwareUtilization::new(HardwareUtilizationParts {
        quota_cpus: 0.5,
        global_effective_cpus: CpuSet::range(0, 4),
        ..Default::default()
    });
    assert_eq!(fractional.quota_cpus, 0.5);
}

#[test]
fn pressure_is_the_effective_maximum() {
    assert_eq!(utilization(&[0, 2], vec![0.3, 0.9, 0.5]).pressure(), 0.5);
    assert_eq!(utilization(&[], vec![0.3]).pressure(), 1.0);
}

#[test]
fn socket_snapshots_split_quota_and_memory_by_membership() {
    let value = utilization(&[0, 1, 3], vec![0.1, 0.2, 0.0, 0.4]);
    let map = vec![
        Some([0, 1].into_iter().collect()),
        None,
        Some([3].into_iter().collect()),
    ];
    let socket = value.socket_snapshot(4, &map, 3.0).unwrap().unwrap();
    assert_eq!(socket.effective_cores, [0, 2].into_iter().collect());
    assert_eq!((socket.memory_limit, socket.global_bytes_used), (300, 250));
    assert!((socket.memory_utilization - 0.25).abs() < 1e-12);
    let core0 = socket.core_snapshots[0].as_ref().unwrap();
    assert_eq!(core0.quota_cpus, 1.5);
    let cpu1 = core0.cpu_snapshots[1].unwrap();
    assert_eq!(
        (cpu1.quota_cpus, cpu1.pressure, cpu1.stall_ratio),
        (0.75, 0.2, 0.1)
    );
    assert!(socket.core_snapshots[1].is_none());
    assert_eq!(socket.core_snapshots[2].as_ref().unwrap().quota_cpus, 1.5);
}

#[test]
fn socket_snapshots_reject_overlap_and_non_effective_members() {
    let value = utilization(&[0, 1], vec![0.0; 2]);
    let overlap = vec![Some(CpuSet::range(0, 2)), Some(CpuSet::range(1, 2))];
    assert_eq!(
        value.socket_snapshot(0, &overlap, 1.0),
        Err(UtilizationError::CpuInTwoCores { cpu: 1 })
    );
    let outside = vec![Some(CpuSet::range(1, 3))];
    assert_eq!(
        value.socket_snapshot(0, &outside, 1.0),
        Err(UtilizationError::CoreHasNonEffectiveCpu { cpu: 2 })
    );
    assert_eq!(value.socket_snapshot(0, &[None], 1.0), Ok(None));
    assert_eq!(value.socket_snapshot(0, &overlap, f64::NAN), Ok(None));
    assert!(value.cpu_snapshot(5, 1.0).is_none());
}

#[test]
fn legacy_snapshots_validate_shape_and_clamp_values() {
    let snapshot = SystemSnapshot::new(
        1,
        4,
        99.0,
        100_000,
        5,
        0,
        CpuSet::range(0, 2),
        &[2.0, -1.0, 0.5, f64::NAN],
        10,
        5,
        1,
        0,
    )
    .unwrap();
    assert_eq!(snapshot.quota_cpus, 2.0);
    assert_eq!(&*snapshot.pressure_per_cpu, &[1.0, 0.0, 0.5, 0.0]);
    assert_eq!(
        SystemSnapshot::new(1, 0, 1.0, 0, 0, 0, CpuSet::new(), &[], 0, 0, 0, 0),
        Err(UtilizationError::ZeroCpus)
    );
    assert!(SystemSnapshot::new(1, 2, 1.0, 0, 0, 0, CpuSet::new(), &[0.0], 0, 0, 0, 0).is_err());
    assert!(
        SystemSnapshot::new(
            1,
            2,
            1.0,
            0,
            0,
            0,
            CpuSet::range(0, 3),
            &[0.0; 2],
            0,
            0,
            0,
            0
        )
        .is_err()
    );
}
