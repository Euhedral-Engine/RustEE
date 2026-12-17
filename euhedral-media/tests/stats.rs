//! Deterministic unit tests for per-call driver timing statistics.
//!
//! Uses synthetic nanosecond durations exclusively; never reads the wall clock or sleeps.

use std::time::Duration;

use euhedral_media::{
    DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS, DriverCallStat, NvdecDriverStats, NvencDriverStats,
};

#[test]
fn driver_call_stat_tracks_counts_totals_max_slow_threshold_and_reset() {
    assert_eq!(DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS, 1_000_000);

    let mut stat = DriverCallStat::default();
    assert!(stat.is_empty());
    assert_eq!(stat.count, 0);
    assert_eq!(stat.total_ns, 0);
    assert_eq!(stat.slow_count, 0);
    assert_eq!(stat.slow_total_ns, 0);
    assert_eq!(stat.max_ns, 0);

    let threshold = DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS;

    // Below threshold: counted in total/max, not in slow counters.
    stat.record(threshold - 1, threshold);
    assert!(!stat.is_empty());
    assert_eq!(stat.count, 1);
    assert_eq!(stat.total_ns, 999_999);
    assert_eq!(stat.slow_count, 0);
    assert_eq!(stat.slow_total_ns, 0);
    assert_eq!(stat.max_ns, 999_999);

    // Exactly at threshold: counted as slow.
    stat.record(threshold, threshold);
    assert_eq!(stat.count, 2);
    assert_eq!(stat.total_ns, 1_999_999);
    assert_eq!(stat.slow_count, 1);
    assert_eq!(stat.slow_total_ns, 1_000_000);
    assert_eq!(stat.max_ns, 1_000_000);

    // Above threshold via Duration helper.
    stat.record_duration(Duration::from_micros(2_500), threshold);
    assert_eq!(stat.count, 3);
    assert_eq!(stat.total_ns, 4_499_999);
    assert_eq!(stat.slow_count, 2);
    assert_eq!(stat.slow_total_ns, 3_500_000);
    assert_eq!(stat.max_ns, 2_500_000);

    // Smaller subsequent duration preserves existing max_ns.
    stat.record(100, threshold);
    assert_eq!(stat.count, 4);
    assert_eq!(stat.total_ns, 4_500_099);
    assert_eq!(stat.slow_count, 2);
    assert_eq!(stat.slow_total_ns, 3_500_000);
    assert_eq!(stat.max_ns, 2_500_000);

    // Zero threshold disables slow-call counting.
    stat.record(5_000_000, 0);
    assert_eq!(stat.count, 5);
    assert_eq!(stat.total_ns, 9_500_099);
    assert_eq!(stat.slow_count, 2);
    assert_eq!(stat.slow_total_ns, 3_500_000);
    assert_eq!(stat.max_ns, 5_000_000);

    stat.reset();
    assert!(stat.is_empty());
    assert_eq!(stat, DriverCallStat::default());
}

#[test]
fn driver_call_stat_saturates_on_overflow() {
    let mut stat = DriverCallStat {
        count: u64::MAX,
        total_ns: u64::MAX - 5,
        slow_count: u64::MAX,
        slow_total_ns: u64::MAX - 5,
        max_ns: 10,
    };

    stat.record(100, 50);
    assert_eq!(stat.count, u64::MAX);
    assert_eq!(stat.total_ns, u64::MAX);
    assert_eq!(stat.slow_count, u64::MAX);
    assert_eq!(stat.slow_total_ns, u64::MAX);
    assert_eq!(stat.max_ns, 100);

    // Duration::MAX exceeds u64::MAX nanoseconds and saturates cleanly.
    let mut dur_stat = DriverCallStat::default();
    dur_stat.record_duration(Duration::MAX, 1);
    assert_eq!(dur_stat.count, 1);
    assert_eq!(dur_stat.total_ns, u64::MAX);
    assert_eq!(dur_stat.slow_count, 1);
    assert_eq!(dur_stat.slow_total_ns, u64::MAX);
    assert_eq!(dur_stat.max_ns, u64::MAX);
}

#[test]
fn backend_driver_stats_structs_reset_and_are_send_sync_copy() {
    fn assert_send_sync_copy<T: Send + Sync + Copy>() {}
    assert_send_sync_copy::<DriverCallStat>();
    assert_send_sync_copy::<NvdecDriverStats>();
    assert_send_sync_copy::<NvencDriverStats>();

    let mut dec = NvdecDriverStats::default();
    assert!(dec.is_empty());
    dec.parse.record(200, 1_000);
    dec.decode_submit.record(300, 1_000);
    dec.map.record(400, 1_000);
    dec.unmap.record(500, 1_000);
    dec.create.record(2_000, 1_000);
    dec.reconfigure.record(1_500, 1_000);
    dec.query_status.record(50, 1_000);
    assert!(!dec.is_empty());
    assert_eq!(dec.parse.count, 1);
    assert_eq!(dec.create.slow_count, 1);
    assert_eq!(dec.reconfigure.slow_count, 1);
    assert_eq!(dec.query_status.slow_count, 0);
    dec.reset();
    assert!(dec.is_empty());
    assert_eq!(dec, NvdecDriverStats::default());

    let mut enc = NvencDriverStats::default();
    assert!(enc.is_empty());
    enc.encode.record(2_000, 1_000);
    enc.lock_bitstream.record(3_000, 1_000);
    enc.unlock_bitstream.record(100, 1_000);
    enc.map_input.record(150, 1_000);
    enc.unmap_input.record(120, 1_000);
    enc.reconfigure.record(1_000, 1_000);
    assert!(!enc.is_empty());
    assert_eq!(enc.encode.slow_count, 1);
    assert_eq!(enc.lock_bitstream.slow_count, 1);
    assert_eq!(enc.unlock_bitstream.slow_count, 0);
    assert_eq!(enc.reconfigure.slow_count, 1);
    enc.reset();
    assert!(enc.is_empty());
    assert_eq!(enc, NvencDriverStats::default());
}
