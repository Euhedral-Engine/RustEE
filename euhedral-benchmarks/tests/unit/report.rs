use super::*;
use euhedral_hardware_utils::util::CpuSet;

fn sample(measured: bool, ops: f64) -> Sample {
    Sample {
        measured,
        index: 2,
        invocations: 7,
        elapsed: Duration::from_millis(5_250),
        ops_per_second: ops,
        ns_per_op: 1e9 / ops,
        latency: None,
    }
}

#[test]
fn a_sample_line_parses_back() {
    let line = sample_line(&sample(true, 40_000_000.0));
    let parsed = parse_sample(&line).expect("a sample");
    assert!(parsed.measured);
    assert_eq!((parsed.index, parsed.invocations), (2, 7));
    assert!((parsed.ops_per_second - 40_000_000.0).abs() < 1.0);
    assert!((parsed.ns_per_op - 25.0).abs() < 1e-3);
    assert!(parse_sample("setup sources=3").is_none());
    assert!(parse_sample("sample phase=other index=1").is_none());
}

#[test]
fn the_summary_counts_the_measured_iterations_only() {
    let samples = [
        sample(false, 1.0),
        sample(true, 10_000_000.0),
        sample(true, 30_000_000.0),
    ];
    let mut latency = Histogram::new();
    for value in 1..=100 {
        latency.record(value);
    }
    let line = summary_line(2, "sources=3", &samples, &latency);
    assert!(
        line.starts_with("summary forks=2 iterations=2 sources=3 "),
        "{line}"
    );
    assert!(
        line.contains("throughput_ops_per_s=20000000 +- 14142136"),
        "{line}"
    );
}

#[test]
fn a_sample_line_carries_its_quantiles_and_a_histogram_line_round_trips() {
    let mut with = sample(true, 1e7);
    let mut histogram = Histogram::new();
    for value in [100, 200, 300, 4_000] {
        histogram.record(value);
    }
    with.latency = histogram.quantiles();
    let line = sample_line(&with);
    assert!(line.contains("latency_samples=4 p0=100 "), "{line}");
    assert!(
        line.ends_with("p100=4000") || line.contains(" p100="),
        "{line}"
    );
    assert_eq!(
        parse_histogram(&histogram_line(&histogram)),
        Some(histogram)
    );
    assert!(parse_histogram("sample x").is_none());
}

#[test]
fn the_setup_line_names_the_sources_the_core_and_the_workers() {
    let isolation = Isolation {
        harness_core: Some(7),
        workers: [0, 1, 2].into_iter().collect::<CpuSet>(),
    };
    let line = setup_line(3, &isolation);
    assert!(
        line.starts_with("setup sources=3 harness_core=7 workers="),
        "{line}"
    );
    let none = Isolation {
        harness_core: None,
        workers: CpuSet::default(),
    };
    assert!(setup_line(1, &none).contains("harness_core=none"));
}
