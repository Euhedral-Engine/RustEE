use super::*;

#[test]
fn small_values_are_exact_and_buckets_tile_the_range() {
    for value in 0..128 {
        assert_eq!(bucket_low(bucket_of(value)), value);
        assert_eq!(bucket_high(bucket_of(value)), value);
    }
    let mut next = 0;
    for bucket in 0..BUCKETS {
        assert_eq!(bucket_low(bucket), next, "bucket {bucket}");
        next = bucket_high(bucket) + 1;
    }
}

#[test]
fn a_value_is_within_a_percent_of_its_bucket() {
    for value in [
        200_u64,
        1_000,
        12_345,
        1_000_000,
        987_654_321,
        40_000_000_000,
    ] {
        let bucket = bucket_of(value);
        assert!(bucket_low(bucket) <= value && value <= bucket_high(bucket));
        let width = (bucket_high(bucket) - bucket_low(bucket) + 1) as f64;
        assert!(width / value as f64 <= 0.0079, "{value}");
    }
    assert_eq!(bucket_of(u64::MAX), BUCKETS - 1);
}

#[test]
fn quantiles_of_a_known_distribution() {
    let mut histogram = Histogram::new();
    for value in 1..=100 {
        histogram.record(value);
    }
    let q = histogram.quantiles().expect("recorded");
    assert_eq!((q.count, q.p0, q.p100), (100, 1, 100));
    assert_eq!((q.p25, q.p50, q.p90, q.p99), (25, 50, 90, 99));
    assert!(Histogram::new().quantiles().is_none());
}

#[test]
fn quantiles_of_a_wide_distribution_are_close() {
    let mut histogram = Histogram::new();
    for value in 1..=10_000_u64 {
        histogram.record(value * 1_000);
    }
    let q = histogram.quantiles().expect("recorded");
    for (got, want) in [
        (q.p25, 2_500_000.0),
        (q.p50, 5_000_000.0),
        (q.p99, 9_900_000.0),
    ] {
        assert!((got as f64 - want).abs() / want < 0.01, "{got} vs {want}");
    }
}

#[test]
fn merge_and_difference_and_the_sparse_text_round_trip() {
    let mut a = Histogram::new();
    let mut b = Histogram::new();
    a.record(10);
    a.record(5_000);
    b.record(10);
    let mut both = a.clone();
    both.merge(&b);
    assert_eq!(both.count(), 3);
    assert_eq!(both.since(&a), b);
    assert_eq!(Histogram::from_sparse(&both.to_sparse()), Some(both));
    assert!(Histogram::from_sparse("x:1").is_none());
}

#[test]
fn recorders_merge_their_slots_and_snapshots_subtract() {
    let recorders = Recorders::new(3);
    recorders.slot(0).record(100, true);
    let before = recorders.snapshot();
    recorders.slot(1).record(300, true);
    recorders.slot(4).record(300, false);
    let during = recorders.snapshot().since(&before);
    assert_eq!(during.count(), 2);
    assert_eq!(during.quantile(0.5), Some(300));
}
