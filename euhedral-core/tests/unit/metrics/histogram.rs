use super::*;

#[test]
fn buckets_split_each_octave_in_four() {
    assert_eq!(bucket_of(0.0), 0);
    assert_eq!(bucket_of(2f64.powi(-17)), 0);
    assert_eq!(bucket_of(2f64.powi(-16)), 1);
    assert_eq!(bucket_of(1.0), 1 + 16 * 4);
    assert_eq!(bucket_of(1.24), 1 + 16 * 4);
    assert_eq!(bucket_of(1.25), 1 + 16 * 4 + 1);
    assert_eq!(bucket_of(1.99), 1 + 16 * 4 + 3);
    assert_eq!(bucket_of(2.0), 1 + 17 * 4);
    assert_eq!(bucket_of(2f64.powi(48)), BUCKETS - 1);
    assert_eq!(bucket_of(f64::MAX), BUCKETS - 1);
    assert_eq!(bucket_of(f64::INFINITY), BUCKETS - 1);
    for index in 1..BUCKETS {
        let lower = bucket_lower_bound(index);
        assert_eq!(bucket_of(lower), index, "lower bound of {index}");
        if index + 1 < BUCKETS {
            assert_eq!(bucket_of(bucket_upper_bound(index).next_down()), index);
        }
    }
    assert_eq!(bucket_upper_bound(BUCKETS - 1), f64::INFINITY);
}

#[test]
fn recording_counts_sums_and_keeps_the_max() {
    let histogram = Histogram::new();
    for value in [3.0, 0.5, 100.0, 0.0] {
        histogram.record(value);
    }
    histogram.record(-1.0);
    histogram.record(f64::NAN);
    let zeros = Histogram::new();
    zeros.record(-0.0);
    assert_eq!(zeros.snapshot().max.to_bits(), 0.0f64.to_bits());
    assert_eq!(zeros.snapshot().buckets[0], 1);
    let snapshot = histogram.snapshot();
    assert_eq!(snapshot.count, 4);
    assert_eq!(histogram.count(), 4);
    assert_eq!(snapshot.sum, 103.5);
    assert_eq!(snapshot.max, 100.0);
    assert_eq!(snapshot.mean(), 103.5 / 4.0);
    assert_eq!(snapshot.buckets.iter().sum::<u64>(), 4);
    assert_eq!(snapshot.buckets[bucket_of(3.0)], 1);
}

#[test]
fn percentiles_are_within_a_bucket_of_the_exact_value() {
    let histogram = Histogram::new();
    for value in 1..=1000 {
        histogram.record(value as f64);
    }
    let snapshot = histogram.snapshot();
    for (quantile, exact) in [(0.5, 500.0), (0.9, 900.0), (0.99, 990.0)] {
        let estimate = snapshot.percentile(quantile).unwrap();
        assert!(
            (estimate - exact).abs() <= exact * 0.25,
            "p{quantile}: {estimate} vs {exact}"
        );
    }
    assert_eq!(snapshot.percentile(1.0), Some(1000.0));
    assert!(snapshot.percentile(0.0).unwrap() <= 1.25);
    assert_eq!(HistogramSnapshot::empty().percentile(0.5), None);
}

#[test]
fn percentiles_of_one_value_are_that_value() {
    let histogram = Histogram::new();
    for _ in 0..10 {
        histogram.record(0.6);
    }
    let snapshot = histogram.snapshot();
    let p50 = snapshot.percentile(0.5).unwrap();
    assert!((0.5..=0.6).contains(&p50), "{p50}");
    assert_eq!(snapshot.percentile(1.0), Some(0.6));
}

#[test]
fn since_and_merge_combine_snapshots() {
    let histogram = Histogram::new();
    histogram.record(1.0);
    let earlier = histogram.snapshot();
    histogram.record(8.0);
    histogram.record(8.0);
    let delta = histogram.snapshot().since(&earlier);
    assert_eq!(delta.count, 2);
    assert_eq!(delta.sum, 16.0);
    assert_eq!(delta.buckets.iter().sum::<u64>(), 2);
    assert_eq!(delta.buckets[bucket_of(1.0)], 0);

    let mut merged = earlier.clone();
    merged.merge(&delta);
    assert_eq!(merged, histogram.snapshot());
}

#[test]
fn concurrent_writers_lose_no_value() {
    let histogram = Histogram::new();
    std::thread::scope(|scope| {
        for writer in 0..4 {
            let histogram = &histogram;
            scope.spawn(move || {
                for value in 0..10_000u64 {
                    histogram.record((value % 64 + writer) as f64);
                }
            });
        }
        // A reader alongside the writers sees a consistent prefix.
        let snapshot = histogram.snapshot();
        assert!(snapshot.buckets.iter().sum::<u64>() >= snapshot.count);
    });
    let snapshot = histogram.snapshot();
    assert_eq!(snapshot.count, 40_000);
    assert_eq!(snapshot.buckets.iter().sum::<u64>(), 40_000);
    assert_eq!(snapshot.max, 66.0);
    let exact: u64 = (0..4u64)
        .map(|writer| (0..10_000u64).map(|v| v % 64 + writer).sum::<u64>())
        .sum();
    assert_eq!(snapshot.sum, exact as f64);
}

#[test]
fn an_owner_records_what_the_shared_record_does() {
    let shared = Histogram::new();
    let owned = Histogram::new();
    for value in [3.0, 0.5, 100.0, 0.0, 3.0, -0.0] {
        shared.record(value);
        owned.record_owned(value);
    }
    owned.record_owned(-1.0);
    owned.record_owned(f64::NAN);
    assert_eq!(owned.snapshot(), shared.snapshot());
    assert_eq!(owned.count(), 6);
}

#[test]
fn a_reader_alongside_an_owner_sees_a_consistent_prefix() {
    const VALUES: u64 = if cfg!(miri) { 64 } else { 20_000 };
    let histogram = Histogram::new();
    std::thread::scope(|scope| {
        scope.spawn(|| {
            for value in 0..VALUES {
                histogram.record_owned((value % 64) as f64);
            }
        });
        let mut seen = 0;
        while seen < VALUES {
            let snapshot = histogram.snapshot();
            assert!(snapshot.count >= seen, "the count only grows");
            assert!(snapshot.buckets.iter().sum::<u64>() >= snapshot.count);
            seen = snapshot.count;
        }
    });
    assert_eq!(histogram.snapshot().count, VALUES);
}
