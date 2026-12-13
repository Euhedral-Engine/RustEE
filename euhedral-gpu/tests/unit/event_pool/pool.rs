use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::AtomicBool;
use std::time::{Duration, Instant};

use euhedral_data_structures::pool::FreeIndexStack;

use super::*;
use crate::GpuError;
use crate::sync::{AtomicU32, Ordering};

fn ok(_: usize) -> Result<(), GpuError> {
    Ok(())
}

fn mark(
    pool: &EventPool,
    scan: impl FnOnce(),
    record: impl FnOnce(usize) -> Result<(), GpuError>,
) -> Result<u64, GpuError> {
    pool.reserve(scan)?.record(record)
}

#[test]
fn markers_are_numbered_in_order_and_complete_in_order() {
    let pool = EventPool::new(4).unwrap();
    assert_eq!(pool.capacity(), 4);
    for expected in 1..=3 {
        assert_eq!(mark(&pool, || {}, ok).unwrap(), expected);
    }
    assert_eq!((pool.issued(), pool.done()), (3, 0));
    assert_eq!(pool.scan(|_| EventQuery::Done), None);
    assert_eq!(pool.done(), 3);
}

#[test]
fn full_pool_calls_scan_once_before_refusing_with_busy() {
    let pool = EventPool::new(2).unwrap();
    let r1 = pool.reserve(|| {}).unwrap();
    let s1 = r1.slot();
    assert_eq!(r1.record(ok).unwrap(), 1);
    let r2 = pool.reserve(|| {}).unwrap();
    let s2 = r2.slot();
    assert_ne!(s1, s2);
    assert_eq!(r2.record(ok).unwrap(), 2);

    let mut scanned = 0;
    let refused = mark(&pool, || scanned += 1, ok);
    assert_eq!(refused, Err(GpuError::Busy));
    assert_eq!(scanned, 1, "reserve scans once before refusing");
    assert_eq!((pool.issued(), pool.done()), (2, 0));

    pool.scan(|slot| {
        if slot == s1 {
            EventQuery::Done
        } else {
            EventQuery::Pending
        }
    });
    assert_eq!(
        pool.done(),
        1,
        "scan stops at the first marker still pending"
    );
    assert_eq!(
        mark(&pool, || {}, ok).unwrap(),
        3,
        "marker 1's slot is available again"
    );
}

#[test]
fn scan_reports_failed_query_and_stops() {
    let pool = EventPool::new(4).unwrap();
    for _ in 0..3 {
        mark(&pool, || {}, ok).unwrap();
    }
    let mut seen = 0;
    let failed = pool.scan(|_| {
        seen += 1;
        if seen == 2 {
            EventQuery::Failed(101)
        } else {
            EventQuery::Done
        }
    });
    assert_eq!((failed, pool.done()), (Some(101), 1));
}

#[test]
fn failed_record_returns_slot_without_skipping_sequence() {
    let pool = EventPool::new(1).unwrap();
    assert_eq!(mark(&pool, || {}, ok).unwrap(), 1);
    pool.scan(|_| EventQuery::Done);

    let refused = mark(&pool, || {}, |_| Err(GpuError::Invalid("refused".into())));
    assert!(matches!(refused, Err(GpuError::Invalid(_))));
    assert_eq!(
        pool.issued(),
        1,
        "failed record does not consume a sequence"
    );

    // Slot was returned immediately with no skipped sequence number.
    assert_eq!(mark(&pool, || {}, ok).unwrap(), 2);
    let mut queried = Vec::new();
    assert_eq!(
        pool.scan(|slot| {
            queried.push(slot);
            EventQuery::Done
        }),
        None
    );
    assert_eq!(queried.len(), 1);
    assert_eq!(pool.done(), 2);
}

#[test]
fn dropped_or_cancelled_reservation_returns_slot_without_skipping_sequence() {
    let pool = EventPool::new(1).unwrap();
    let dropped = pool.reserve(|| {}).unwrap();
    drop(dropped);
    assert_eq!(pool.issued(), 0);

    let cancelled = pool.reserve(|| {}).unwrap();
    cancelled.cancel();
    assert_eq!(pool.issued(), 0);

    assert_eq!(mark(&pool, || {}, ok).unwrap(), 1);
    pool.scan(|_| EventQuery::Done);
    assert_eq!(pool.done(), 1);
}

#[test]
fn panicking_record_returns_slot_without_skipping_sequence() {
    let pool = EventPool::new(1).unwrap();
    let res = pool.reserve(|| {}).unwrap();
    let panicked = catch_unwind(AssertUnwindSafe(|| {
        let _ = res.record(|_| panic!("injected record panic"));
    }));
    assert!(panicked.is_err());
    assert_eq!(pool.issued(), 0);
    assert_eq!(mark(&pool, || {}, ok).unwrap(), 1);
}

#[test]
fn pinned_slot_blocks_only_its_own_reuse_while_done_advances_and_other_slots_progress() {
    // Single-slot pool: done advances immediately, reuse waits for pin drop.
    let single = EventPool::new(1).unwrap();
    assert_eq!(mark(&single, || {}, ok).unwrap(), 1);
    let pin = single.pin(1).expect("marker 1 is live");
    assert_eq!(single.scan(|_| EventQuery::Done), None);
    assert_eq!(single.done(), 1, "scan advances done while slot is pinned");
    assert_eq!(single.reserve(|| {}).unwrap_err(), GpuError::Busy);
    assert_eq!(single.issued(), 1);
    drop(pin);
    assert_eq!(mark(&single, || {}, ok).unwrap(), 2);

    // Multi-slot pool: other free slots continue making progress while one slot is pinned.
    let multi = EventPool::new(2).unwrap();
    let r1 = multi.reserve(|| {}).unwrap();
    let s1 = r1.slot();
    assert_eq!(r1.record(ok).unwrap(), 1);
    let r2 = multi.reserve(|| {}).unwrap();
    let s2 = r2.slot();
    assert_eq!(r2.record(ok).unwrap(), 2);

    let pin1 = multi.pin(1).expect("marker 1 is live");
    assert_eq!(pin1.slot(), s1);
    assert_eq!(multi.scan(|_| EventQuery::Done), None);
    assert_eq!(multi.done(), 2);

    // Slot s2 is free while s1 remains pinned.
    let r3 = multi.reserve(|| {}).unwrap();
    assert_eq!(r3.slot(), s2);
    assert_eq!(r3.record(ok).unwrap(), 3);
    assert_eq!(multi.reserve(|| {}).unwrap_err(), GpuError::Busy);

    drop(pin1);
    // Releasing pin1 returns s1 immediately.
    let r4 = multi.reserve(|| {}).unwrap();
    assert_eq!(r4.slot(), s1);
    assert_eq!(r4.record(ok).unwrap(), 4);
    assert_eq!(multi.scan(|_| EventQuery::Done), None);
    assert_eq!(multi.done(), 4);
}

#[test]
fn out_of_order_record_completion_assigns_monotonic_sequences() {
    let pool = EventPool::new(4).unwrap();
    let first = pool.reserve(|| {}).unwrap();
    let second = pool.reserve(|| {}).unwrap();
    assert_eq!(second.record(ok).unwrap(), 1);
    assert_eq!(pool.scan(|_| EventQuery::Done), None);
    assert_eq!(pool.done(), 1);
    assert_eq!(first.record(ok).unwrap(), 2);
    assert_eq!(pool.scan(|_| EventQuery::Done), None);
    assert_eq!(pool.done(), 2);
}

#[test]
fn scan_stops_at_unpublished_sequence_gap_while_later_published_sequence_is_pinnable() {
    let pool = EventPool::new(4).unwrap();
    // Reserve two slots; simulate thread 1 taking seq=1 and pausing before active_seq publish,
    // while thread 2 completes record() and publishes seq=2.
    let r1 = pool.reserve(|| {}).unwrap();
    let s1 = r1.slot();
    let r2 = pool.reserve(|| {}).unwrap();
    let s2 = r2.slot();

    // Thread 1 allocates seq=1 and pauses before publishing.
    let seq1 = pool.next_seq.fetch_add(1, Ordering::AcqRel) + 1;
    assert_eq!(seq1, 1);

    // Thread 2 runs record() to completion and gets seq=2.
    let seq2 = r2.record(ok).unwrap();
    assert_eq!(seq2, 2);
    assert_eq!(pool.issued(), 2);

    // Scan must not advance past seq=1 or query either slot.
    let mut asked = Vec::new();
    assert_eq!(
        pool.scan(|slot| {
            asked.push(slot);
            EventQuery::Done
        }),
        None
    );
    assert!(asked.is_empty(), "scan must stop before unpublished seq 1");
    assert_eq!(pool.done(), 0);

    // Awaiter for seq=2 can pin s2 immediately; seq=1 is not published yet.
    assert!(pool.pin(1).is_none());
    let pin2 = pool.pin(2).expect("seq 2 is published and live");
    assert_eq!(pin2.slot(), s2);
    drop(pin2);

    // Thread 1 finishes publishing seq=1 (consume r1 without returning s1 to free stack).
    std::mem::forget(r1);
    pool.slots[s1].publish(seq1);
    let idx1 = pool.ring_index(seq1);
    pool.active_slot[idx1].store(s1 as u32, Ordering::Relaxed);
    pool.active_seq[idx1].store(seq1, Ordering::Release);
    pool.issued.fetch_max(seq1, Ordering::Release);

    // Next scan advances cleanly across both 1 and 2.
    assert_eq!(pool.scan(|_| EventQuery::Done), None);
    assert_eq!(pool.done(), 2);

    // All 4 slots are free again.
    let held: Vec<_> = (0..4).map(|_| pool.reserve(|| {}).unwrap()).collect();
    assert_eq!(pool.reserve(|| {}).unwrap_err(), GpuError::Busy);
    drop(held);
}

#[test]
fn refusal_contract_invalid_capacity_and_non_live_pins() {
    let zero = EventPool::new(0).unwrap_err();
    assert!(
        matches!(&zero, GpuError::Invalid(msg) if msg.contains('0')),
        "expected Invalid naming 0, got {zero:?}"
    );
    let too_large = EventPool::new(FreeIndexStack::MAX_CAPACITY as usize + 1).unwrap_err();
    assert!(matches!(too_large, GpuError::Invalid(_)));

    let pool = EventPool::new(2).unwrap();
    assert!(pool.pin(0).is_none());
    assert!(pool.pin(1).is_none());

    assert_eq!(mark(&pool, || {}, ok).unwrap(), 1);
    assert_eq!(mark(&pool, || {}, ok).unwrap(), 2);
    assert!(pool.pin(3).is_none());

    assert_eq!(pool.scan(|_| EventQuery::Done), None);
    assert!(pool.pin(1).is_none());
    assert!(pool.pin(2).is_none());

    // Wrap around and verify stale pin(1) returns None without leaking a ref.
    assert_eq!(mark(&pool, || {}, ok).unwrap(), 3);
    assert!(pool.pin(1).is_none());
    assert_eq!(mark(&pool, || {}, ok).unwrap(), 4);
}

/// Eight threads reserve and record markers on a 16-slot pool while a scanner completes them:
/// every sequence number is handed out once, each slot is recorded by one thread at a time,
/// live pins observe exclusive ownership, and all slots return to the pool when drained.
#[test]
#[allow(
    clippy::disallowed_methods,
    reason = "threads stand in for the workers that submit to one lane"
)]
fn many_threads_make_distinct_markers_and_all_complete() {
    struct StopGuard<'a>(&'a AtomicBool);
    impl Drop for StopGuard<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    const SLOTS: usize = 16;
    const WORKERS: usize = 8;
    const PER_THREAD: u64 = if cfg!(miri) { 20 } else { 5_000 };
    let total = WORKERS as u64 * PER_THREAD;
    let pool = EventPool::new(SLOTS).unwrap();
    let in_slot: Vec<AtomicU32> = (0..SLOTS).map(|_| AtomicU32::new(0)).collect();
    let seen: Vec<AtomicU32> = (0..total as usize + 1).map(|_| AtomicU32::new(0)).collect();
    let stop = AtomicBool::new(false);
    let deadline = Instant::now() + Duration::from_secs(30);

    std::thread::scope(|scope| {
        let _stop_guard = StopGuard(&stop);
        scope.spawn(|| {
            while !stop.load(Ordering::Acquire) {
                assert!(
                    Instant::now() < deadline,
                    "scanner timed out before workers finished"
                );
                pool.scan(|slot| {
                    assert_eq!(
                        in_slot[slot].load(Ordering::Acquire),
                        0,
                        "scanner queried a slot currently being recorded"
                    );
                    EventQuery::Done
                });
            }
        });
        let workers: Vec<_> = (0..WORKERS)
            .map(|_| {
                scope.spawn(|| {
                    for _ in 0..PER_THREAD {
                        let value = loop {
                            assert!(
                                Instant::now() < deadline,
                                "worker timed out waiting for a free event slot"
                            );
                            let made = mark(
                                &pool,
                                || {
                                    pool.scan(|_| EventQuery::Done);
                                },
                                |slot| {
                                    assert_eq!(
                                        in_slot[slot].fetch_add(1, Ordering::AcqRel),
                                        0,
                                        "two threads recorded one slot at once"
                                    );
                                    in_slot[slot].fetch_sub(1, Ordering::AcqRel);
                                    Ok(())
                                },
                            );
                            match made {
                                Ok(value) => break value,
                                Err(GpuError::Busy) => {}
                                Err(other) => panic!("{other}"),
                            }
                        };
                        seen[value as usize].fetch_add(1, Ordering::Relaxed);
                        if let Some(pin) = pool.pin(value.saturating_sub(1)) {
                            assert_eq!(
                                in_slot[pin.slot()].load(Ordering::Acquire),
                                0,
                                "slot re-recorded while EventPin was live"
                            );
                        }
                    }
                })
            })
            .collect();
        for worker in workers {
            worker.join().unwrap();
        }
        stop.store(true, Ordering::Release);
    });

    assert_eq!(pool.scan(|_| EventQuery::Done), None);
    let made = (1..seen.len())
        .filter(|&v| seen[v].load(Ordering::Relaxed) == 1)
        .count() as u64;
    assert!(
        (1..seen.len()).all(|v| seen[v].load(Ordering::Relaxed) <= 1),
        "a sequence number was handed out twice"
    );
    assert_eq!(made, total, "every call produced a unique sequence number");
    assert_eq!(pool.issued(), total);
    assert_eq!(pool.done(), total);

    // Every slot returned to the pool with no leaks.
    let all_slots: Vec<_> = (0..SLOTS).map(|_| pool.reserve(|| {}).unwrap()).collect();
    assert_eq!(pool.reserve(|| {}).unwrap_err(), GpuError::Busy);
    drop(all_slots);
}
