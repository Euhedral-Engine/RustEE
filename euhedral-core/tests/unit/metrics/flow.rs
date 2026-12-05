use super::*;
use std::time::{Duration, Instant};

fn stats(value: f64) -> FlowStats {
    FlowStats {
        average: value,
        standard_deviation: value,
        trend: value,
        min: value,
        max: value,
    }
}

#[test]
fn nothing_is_read_before_the_first_publish() {
    let flow = PublishedFlow::new();
    assert_eq!(flow.read(), None);
    flow.publish(&stats(2.0));
    assert_eq!(flow.read(), Some(stats(2.0)));
    flow.publish(&stats(3.0));
    assert_eq!(flow.read(), Some(stats(3.0)));
}

/// Writes the first `done` fields of a publish by hand, with the sequence odd, as a publisher
/// stopped between two of its stores would leave them.
fn stop_mid_publish(flow: &PublishedFlow, value: f64, done: usize) -> u64 {
    let inner = &*flow.inner;
    let sequence = inner.sequence.load(Ordering::Relaxed);
    inner.sequence.store(sequence + 1, Ordering::Relaxed);
    for field in &inner.fields[..done] {
        field.store(value.to_bits(), Ordering::Relaxed);
    }
    sequence
}

#[test]
fn a_read_during_a_publish_returns_nothing_not_a_mix() {
    let flow = PublishedFlow::new();
    flow.publish(&stats(1.0));
    for done in 0..=5 {
        let sequence = stop_mid_publish(&flow, 2.0, done);
        // Old and new fields are mixed now; every attempt must refuse them.
        assert_eq!(flow.read(), None, "{done} fields written");
        for field in &flow.inner.fields[done..] {
            field.store(2.0f64.to_bits(), Ordering::Relaxed);
        }
        flow.inner.sequence.store(sequence + 2, Ordering::Release);
        assert_eq!(flow.read(), Some(stats(2.0)));
        flow.publish(&stats(1.0));
    }
}

#[test]
fn readers_never_see_a_torn_publish() {
    struct Stop<'a>(&'a std::sync::atomic::AtomicBool);
    impl Drop for Stop<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Relaxed);
        }
    }
    let flow = PublishedFlow::new();
    // Published before the publisher thread starts, so no read returns at "nothing published".
    flow.publish(&stats(1.0));
    let stop = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|scope| {
        // Stops the publisher when the scope body ends, also by a failed assertion.
        let _stop = Stop(&stop);
        scope.spawn(|| {
            let mut value = 2.0;
            while !stop.load(Ordering::Relaxed) {
                flow.publish(&stats(value));
                value += 1.0;
            }
        });
        // A read may return nothing when the publisher is stopped mid-write (it is not
        // scheduled), so how many reads succeed says nothing; each one that does must be whole.
        for _ in 0..20_000 {
            if let Some(read) = flow.read() {
                assert_eq!(read, stats(read.average));
            }
        }
    });
    // The publisher has ended, so a publish now reads whole.
    flow.publish(&stats(-9.0));
    assert_eq!(flow.read(), Some(stats(-9.0)));
}

#[test]
fn stats_come_from_the_recorder_once_measured() {
    let mut recorder = FlowRecorder::new();
    let start = Instant::now();
    recorder.record_units_at(start, 10);
    assert_eq!(FlowStats::of_units(&recorder), None);
    assert_eq!(FlowStats::of_rate(&recorder, 1.0), None);
    for step in 1..=3u32 {
        recorder.record_units_at(start + Duration::from_micros(u64::from(step)), 10);
    }
    let units = FlowStats::of_units(&recorder).unwrap();
    assert_eq!((units.average, units.min, units.max), (10.0, 10.0, 10.0));
    assert_eq!(units.standard_deviation, 0.0);
    // Ten units a microsecond: ten million a second.
    let rate = FlowStats::of_rate(&recorder, 1e9).unwrap();
    assert!((rate.average - 1e7).abs() < 1e-3, "{rate:?}");
}
