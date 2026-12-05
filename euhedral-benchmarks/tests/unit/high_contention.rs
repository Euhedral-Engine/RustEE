use super::*;

fn cpus(ids: &[usize]) -> CpuSet {
    ids.iter().copied().collect()
}

/// Verifies that a hybrid topology reserves its highest active E-core.
#[test]
fn prefers_the_highest_active_e_core() {
    assert_eq!(
        select_harness_core(&cpus(&[5, 8, 10]), &cpus(&[1, 3, 5, 8])),
        Some(8)
    );
}

/// Verifies homogeneous topologies reserve their highest active core.
#[test]
fn falls_back_to_the_highest_active_core() {
    assert_eq!(
        select_harness_core(&CpuSet::default(), &cpus(&[0, 2, 7])),
        Some(7)
    );
}

/// Verifies a one-core host keeps every CPU available to the lattice.
#[test]
fn declines_isolation_on_one_core() {
    assert_eq!(select_harness_core(&cpus(&[4]), &cpus(&[4])), None);
}

/// Verifies all logical siblings of the reserved core are removed.
#[test]
fn removes_the_whole_harness_core_from_the_worker_set() {
    assert_eq!(
        worker_cpu_set(&cpus(&[0, 1, 2, 3, 4]), &cpus(&[2, 3])),
        Ok(cpus(&[0, 1, 4]))
    );
}

/// Verifies isolation cannot silently leave the lattice without a worker CPU.
#[test]
fn rejects_an_empty_worker_set() {
    assert_eq!(
        worker_cpu_set(&cpus(&[2, 3]), &cpus(&[2, 3])),
        Err(NoWorkerCpus)
    );
}

/// Verifies each invocation advances the absolute target by the fixed operation count.
#[test]
fn advances_the_completion_target_and_refuses_to_wrap() {
    assert_eq!(completion_target(123), Some(32_000_123));
    assert_eq!(completion_target(u64::MAX), None);
}

/// Verifies waits succeed at the target and fail rather than returning partial work.
#[test]
fn the_completion_wait_is_bounded() {
    let counters = Tally::new(1, CpuSet::new());
    counters.add_at(0, 32_000_123);
    assert_eq!(
        await_completions(&counters, 32_000_123, Duration::from_millis(1), 32),
        Ok(())
    );
    let empty = Tally::new(1, CpuSet::new());
    assert_eq!(
        await_completions(&empty, 32_000_000, Duration::ZERO, 32),
        Err(AwaitTimeout {
            target: 32_000_000,
            observed: 0
        })
    );
}

#[test]
fn the_sources_default_to_the_logical_cpus_and_can_be_overridden() {
    assert_eq!(default_sources(32), 32);
    assert_eq!(default_sources(0), 1);
    assert_eq!(sources_from(None, 8), 8);
    assert_eq!(sources_from(Some("3"), 8), 3);
    assert_eq!(sources_from(Some(" 5 "), 8), 5);
    assert_eq!(sources_from(Some("0"), 8), 8);
    assert_eq!(sources_from(Some("many"), 8), 8);
}

#[test]
fn mean_and_sample_deviation() {
    let (mean, deviation) = mean_and_deviation(&[2.0, 4.0, 4.0, 4.0, 5.0, 5.0, 7.0, 9.0]);
    assert!((mean - 5.0).abs() < 1e-12);
    assert!((deviation - 2.138_089_935_299_395).abs() < 1e-9);
    assert_eq!(mean_and_deviation(&[3.0]), (3.0, 0.0));
    assert!(mean_and_deviation(&[]).0.is_nan());
}
