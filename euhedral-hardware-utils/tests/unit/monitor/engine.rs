use super::*;
use crate::monitor::sampling::{CpuSlowSignals, SystemSlowSignals};

const PERIOD: i64 = 100_000_000;

fn fast(
    at: i64,
    effective: &[usize],
    cpu_usage: u64,
    mem_usage: u64,
    io_ops: u64,
    io_latency: u64,
) -> FastHardwareSample {
    let mut sample = FastHardwareSample::unsupported(at, 2, effective.iter().copied().collect());
    sample.quota_capacity_cpus = Signal::valid(4.0, at);
    sample.productive_cpu_ns = Signal::valid(cpu_usage, at);
    sample.memory_signals.usage_bytes = Signal::valid(mem_usage, at);
    sample.io_signals.operation_latency_ns = Signal::valid(io_latency, at);
    sample.io_signals.completed_operations = Signal::valid(io_ops, at);
    sample
}

fn slow(at: i64) -> SlowHardwareSample {
    SlowHardwareSample::unsupported(at, 1)
}

#[test]
fn slow_grid_anchors_and_skips_to_the_first_future_point() {
    let mut cache = SlowSampleCache::default();
    assert!(cache.is_due(1_000));
    cache.anchor_and_store(1_000, slow(1_000));
    assert!(!cache.is_due(1_000 + 4_999_999_999));
    assert!(cache.is_due(1_000 + 5_000_000_000));
    cache.anchor_and_store(1_000 + 6_000_000_000, slow(1_000 + 6_000_000_000));
    assert!(!cache.is_due(1_000 + 9_999_999_999));
    assert!(cache.is_due(1_000 + 10_000_000_000));
}

#[test]
fn slow_samples_expire_after_the_ttl_or_when_dated_in_the_future() {
    let mut cache = SlowSampleCache::default();
    cache.anchor_and_store(1_000, slow(1_000));
    assert!(cache.resolve(1_000 + SLOW_TTL_NS).is_some());
    assert!(cache.resolve(1_000 + SLOW_TTL_NS + 1).is_none());
    cache.anchor_and_store(1_000, slow(1_000));
    assert!(cache.resolve(999).is_none());
    cache.anchor_and_store(1_000, slow(1_000));
    cache.clear();
    assert!(cache.resolve(1_000).is_none());
    assert!(cache.is_due(5_000));
}

#[test]
fn a_grid_anchored_at_zero_stays_anchored() {
    let mut cache = SlowSampleCache::default();
    cache.anchor_and_store(-SLOW_PERIOD_NS, slow(-SLOW_PERIOD_NS));
    assert!(!cache.is_due(-1));
    assert!(cache.is_due(0));
}

#[test]
fn counters_baseline_then_measure_then_rebaseline_on_reset() {
    let mut engine = SampleStateEngine::new(2, PERIOD).unwrap();
    let first = engine
        .process_fast(1_100, Some(&fast(1_000, &[0], 100, 500, 10, 50)))
        .unwrap();
    assert_eq!(
        first.productive_cpu_ns.resolution(),
        SignalResolution::Baseline
    );
    let second = engine
        .process_fast(2_100, Some(&fast(2_000, &[0], 150, 500, 15, 70)))
        .unwrap();
    assert_eq!(
        second.productive_cpu_ns.resolution(),
        SignalResolution::Current
    );
    assert_eq!(
        (
            second.productive_cpu_ns.delta(),
            second.productive_cpu_ns.elapsed_ns()
        ),
        (50, 1_000)
    );
    assert_eq!(
        second.io_signals.operations_latency.mean_latency_ns(),
        Some(4.0)
    );
    let third = engine
        .process_fast(3_100, Some(&fast(3_000, &[0], 120, 500, 18, 80)))
        .unwrap();
    assert_eq!(
        third.productive_cpu_ns.resolution(),
        SignalResolution::Baseline
    );
}

#[test]
fn gauges_refresh_then_expire_after_the_fast_ttl() {
    let mut engine = SampleStateEngine::new(2, PERIOD).unwrap();
    let ttl = engine.fast_ttl_ns();
    assert_eq!(ttl, 1_000_000_000);
    let first = engine
        .process_fast(1_100, Some(&fast(1_000, &[0], 100, 500, 10, 50)))
        .unwrap();
    assert_eq!(
        first.memory_signals.usage_bytes.resolution(),
        SignalResolution::Current
    );
    assert_eq!(first.memory_signals.usage_bytes.value(), 500);
    assert_eq!(first.quota_capacity_cpus.get(), Some(4.0));

    assert!(engine.process_fast(1_000 + ttl + 200, None).is_none());

    let mut failing = fast(1_000 + ttl + 300, &[0], 0, 0, 0, 0);
    failing.memory_signals.usage_bytes = Signal::transient_failure(1_000 + ttl + 300);
    let expired = engine
        .process_fast(1_000 + ttl + 400, Some(&failing))
        .unwrap();
    assert_eq!(
        expired.memory_signals.usage_bytes.resolution(),
        SignalResolution::Unavailable
    );
}

#[test]
fn a_transient_failure_holds_the_gauge_as_cached() {
    let mut engine = SampleStateEngine::new(2, PERIOD).unwrap();
    engine
        .process_fast(1_100, Some(&fast(1_000, &[0], 100, 500, 10, 50)))
        .unwrap();
    let mut failing = fast(2_000, &[0], 150, 0, 15, 70);
    failing.memory_signals.usage_bytes = Signal::transient_failure(2_000);
    let held = engine.process_fast(2_100, Some(&failing)).unwrap();
    assert_eq!(
        held.memory_signals.usage_bytes.resolution(),
        SignalResolution::Cached
    );
    assert_eq!(held.memory_signals.usage_bytes.value(), 500);
}

#[test]
fn a_transient_counter_failure_repeats_the_last_interval() {
    let mut engine = SampleStateEngine::new(2, PERIOD).unwrap();
    engine
        .process_fast(1_100, Some(&fast(1_000, &[0], 100, 0, 0, 0)))
        .unwrap();
    engine
        .process_fast(2_100, Some(&fast(2_000, &[0], 150, 0, 0, 0)))
        .unwrap();
    let mut failing = fast(3_000, &[0], 0, 0, 0, 0);
    failing.productive_cpu_ns = Signal::transient_failure(3_000);
    let held = engine.process_fast(3_100, Some(&failing)).unwrap();
    assert_eq!(
        held.productive_cpu_ns.resolution(),
        SignalResolution::Cached
    );
    assert_eq!(
        (
            held.productive_cpu_ns.delta(),
            held.productive_cpu_ns.elapsed_ns()
        ),
        (50, 1_000)
    );
    // The baseline survived, so recovery measures from the last good reading.
    let recovered = engine
        .process_fast(4_100, Some(&fast(4_000, &[0], 250, 0, 0, 0)))
        .unwrap();
    assert_eq!(
        (
            recovered.productive_cpu_ns.delta(),
            recovered.productive_cpu_ns.elapsed_ns()
        ),
        (100, 2_000)
    );
    let mut unsupported = fast(5_000, &[0], 0, 0, 0, 0);
    unsupported.productive_cpu_ns = Signal::unsupported(5_000);
    let gone = engine.process_fast(5_100, Some(&unsupported)).unwrap();
    assert_eq!(
        gone.productive_cpu_ns.resolution(),
        SignalResolution::Unavailable
    );
}

#[test]
fn leaving_the_membership_clears_per_cpu_state() {
    let mut engine = SampleStateEngine::new(2, PERIOD).unwrap();
    let mut both = fast(1_000, &[0, 1], 100, 500, 10, 50);
    both.cpu_signals[1].scheduler_wait = Signal::valid(5, 1_000);
    engine.process_fast(1_010, Some(&both));
    let mut one = fast(2_000, &[0], 150, 500, 15, 70);
    one.cpu_signals[1].scheduler_wait = Signal::valid(9, 2_000);
    let result = engine.process_fast(2_010, Some(&one)).unwrap();
    assert_eq!(
        result.cpu_signals[1].scheduler_wait.resolution(),
        SignalResolution::Unavailable
    );
    assert_eq!(result.effective_cpus, [0].into_iter().collect());
    // Back in the membership, CPU 1 starts from a fresh baseline.
    let mut again = fast(3_000, &[0, 1], 150, 500, 15, 70);
    again.cpu_signals[1].scheduler_wait = Signal::valid(12, 3_000);
    let result = engine.process_fast(3_010, Some(&again)).unwrap();
    assert_eq!(
        result.cpu_signals[1].scheduler_wait.resolution(),
        SignalResolution::Baseline
    );
}

#[test]
fn stale_samples_do_not_remap_membership() {
    let mut engine = SampleStateEngine::new(2, PERIOD).unwrap();
    engine.process_fast(2_010, Some(&fast(2_000, &[0, 1], 0, 0, 0, 0)));
    let stale = engine
        .process_fast(3_010, Some(&fast(1_000, &[0], 0, 0, 0, 0)))
        .unwrap();
    assert_eq!(stale.effective_cpus, CpuSet::range(0, 2));
}

#[test]
fn regressing_time_and_future_samples_publish_nothing() {
    let mut engine = SampleStateEngine::new(2, PERIOD).unwrap();
    let sample = fast(1_000, &[0], 100, 500, 10, 50);
    assert!(engine.process_fast(1_100, Some(&sample)).is_some());
    assert!(engine.process_fast(1_050, Some(&sample)).is_none());
    let future = fast(5_000, &[0], 100, 500, 10, 50);
    assert!(engine.process_fast(4_000, Some(&future)).is_none());
    let mut malformed = fast(6_000, &[0], 0, 0, 0, 0);
    malformed.cpu_signals.pop();
    assert!(engine.process_fast(6_100, Some(&malformed)).is_none());
    let wider = FastHardwareSample::unsupported(7_000, 3, CpuSet::range(0, 3));
    assert!(engine.process_fast(7_100, Some(&wider)).is_none());
}

#[test]
fn reset_counter_state_rebaselines_but_keeps_the_slow_sample() {
    let mut engine = SampleStateEngine::new(1, PERIOD).unwrap();
    engine.process_slow(
        1_000,
        Some(SlowHardwareSample {
            observed_at_ns: 1_000,
            logical_span: 1,
            cpu_signals: vec![CpuSlowSignals {
                constrained_frequency_hz: Signal::valid(2_000, 1_000),
                nominal_frequency_hz: Signal::valid(4_000, 1_000),
                ..CpuSlowSignals::unsupported(1_000)
            }],
            system_signals: SystemSlowSignals {
                thermal_severity: Signal::valid(ThermalSeverity::Serious, 1_000),
                ..SystemSlowSignals::unsupported(1_000)
            },
        }),
    );
    let mut sample = FastHardwareSample::unsupported(1_000, 1, CpuSet::range(0, 1));
    sample.productive_cpu_ns = Signal::valid(1, 1_000);
    engine.process_fast(1_100, Some(&sample)).unwrap();
    sample.observed_at_ns = 2_000;
    sample.productive_cpu_ns = Signal::valid(5, 2_000);
    assert_eq!(
        engine
            .process_fast(2_100, Some(&sample))
            .unwrap()
            .productive_cpu_ns
            .delta(),
        4
    );

    engine.reset_counter_state();
    sample.observed_at_ns = 3_000;
    sample.productive_cpu_ns = Signal::valid(9, 3_000);
    let after = engine.process_fast(3_100, Some(&sample)).unwrap();
    assert_eq!(
        after.productive_cpu_ns.resolution(),
        SignalResolution::Baseline
    );
    assert_eq!(
        after.cpu_slow_signals[0].nominal_frequency_hz.get(),
        Some(4_000)
    );
    assert_eq!(
        after.system_slow_signals.thermal_severity,
        ThermalSeverity::Serious
    );
    // Time may now restart below the old evaluation clock without being called a regression.
    assert!(engine.process_fast(3_200, Some(&sample)).is_some());

    engine.clear_all();
    assert!(engine.is_slow_due(3_300));
}
