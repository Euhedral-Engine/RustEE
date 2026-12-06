use super::*;

#[test]
fn invalid_signals_carry_the_canonical_zero() {
    let failed = CounterSignal::new(7, 3, SignalValidity::TransientFailure);
    assert_eq!(
        (failed.value(), failed.get(), failed.observed_at_ns()),
        (0, None, 3)
    );
    assert_eq!(CounterSignal::valid(7, 3).get(), Some(7));
    assert!(!BooleanSignal::new(true, 1, SignalValidity::Unsupported).value());
    assert_eq!(
        ThermalSignal::new(ThermalSeverity::Critical, 1, SignalValidity::Unsupported).value(),
        ThermalSeverity::Nominal
    );
}

#[test]
fn invalid_gauge_readings_become_transient_failures() {
    for bad in [-1.0, f64::NAN, f64::INFINITY] {
        let signal = DoubleGaugeSignal::valid(bad, 9);
        assert_eq!(signal.validity(), SignalValidity::TransientFailure, "{bad}");
        assert_eq!(signal.value(), 0.0);
    }
    assert!(DoubleGaugeSignal::valid(-0.0, 0).value().is_sign_positive());
    assert_eq!(
        DoubleGaugeSignal::valid(1.5, 0).ratio().validity(),
        SignalValidity::TransientFailure
    );
    assert_eq!(DoubleGaugeSignal::valid(1.0, 0).ratio().get(), Some(1.0));
}

#[test]
fn counter_deltas_need_a_positive_interval_only_when_usable() {
    assert!(CounterDelta::interval(5, 0, 1, SignalResolution::Current).is_none());
    let delta = CounterDelta::interval(5, 10, 1, SignalResolution::Cached).unwrap();
    assert_eq!(delta.rate(), Some(0.5));
    let baseline = CounterDelta::interval(5, 10, 1, SignalResolution::Baseline).unwrap();
    assert_eq!(
        (baseline.delta(), baseline.elapsed_ns(), baseline.rate()),
        (0, 0, None)
    );
}

#[test]
fn latency_pairs_only_matching_intervals() {
    let latency = CounterDelta::interval(4_000, 100, 1, SignalResolution::Current).unwrap();
    let ops = CounterDelta::interval(2, 100, 1, SignalResolution::Current).unwrap();
    assert_eq!(
        LatencyInterval::new(latency, ops)
            .unwrap()
            .mean_latency_ns(),
        Some(2_000.0)
    );
    let other = CounterDelta::interval(2, 99, 1, SignalResolution::Current).unwrap();
    assert!(LatencyInterval::new(latency, other).is_none());
    assert!(LatencyInterval::new(latency, CounterDelta::baseline(1)).is_none());
}

#[test]
fn shape_checks_catch_malformed_samples() {
    let mut sample = FastHardwareSample::unsupported(0, 2, CpuSet::range(0, 2));
    assert_eq!(sample.check_shape(), Ok(()));
    sample.effective_cpus = CpuSet::range(0, 3);
    assert!(matches!(
        sample.check_shape(),
        Err(SampleShapeError::EffectiveCpuOutOfSpan { cpu: 2, .. })
    ));
    sample.effective_cpus = CpuSet::new();
    sample.cpu_signals.pop();
    assert!(matches!(
        sample.check_shape(),
        Err(SampleShapeError::CpuSignalCount { .. })
    ));
    assert_eq!(
        SlowHardwareSample::unsupported(0, 0).check_shape(),
        Err(SampleShapeError::ZeroSpan)
    );
}
