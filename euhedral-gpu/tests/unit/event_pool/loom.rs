use loom::sync::Arc;
use loom::thread;

use super::*;
use crate::GpuError;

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

/// Plain cell storage checked by Loom for unsynchronized concurrent reads and writes.
struct Slots<const N: usize>([loom::cell::UnsafeCell<u64>; N]);

// SAFETY: `EventPool` orders all accesses; Loom checks that every read/write is synchronized.
unsafe impl<const N: usize> Sync for Slots<N> {}

// Two threads reserve and record one marker each on a two-slot pool: they obtain distinct numbers
// {1, 2}, a following scan completes both, and both slots return to the free stack.
#[test]
fn loom_two_markers_get_distinct_numbers_and_both_complete() {
    loom::model(|| {
        let pool = Arc::new(EventPool::new(2).unwrap());
        let other = {
            let pool = pool.clone();
            thread::spawn(move || mark(&pool, || {}, ok).unwrap())
        };
        let mine = mark(&pool, || {}, ok).unwrap();
        let theirs = other.join().unwrap();
        assert_eq!(mine.min(theirs), 1);
        assert_eq!(mine.max(theirs), 2);
        assert_eq!(pool.scan(|_| EventQuery::Done), None);
        assert_eq!(pool.done(), 2);

        let r1 = pool.reserve(|| {}).unwrap();
        let r2 = pool.reserve(|| {}).unwrap();
        assert_ne!(r1.slot(), r2.slot());
    });
}

// A scan racing two concurrent recorders never queries a slot before its record closure finished,
// and every queried slot reflects the write ordered before publication.
#[test]
fn loom_scan_never_queries_slot_before_record_finishes() {
    loom::model(|| {
        let pool = Arc::new(EventPool::new(2).unwrap());
        let slots = Arc::new(Slots([
            loom::cell::UnsafeCell::new(0),
            loom::cell::UnsafeCell::new(0),
        ]));
        let record = |slots: Arc<Slots<2>>| {
            move |slot: usize| {
                slots.0[slot].with_mut(|cell| {
                    // SAFETY: the reservation owns `slot` exclusively until `record` publishes it.
                    unsafe { *cell += 1 }
                });
                Ok(())
            }
        };
        let maker = {
            let (pool, slots) = (pool.clone(), slots.clone());
            thread::spawn(move || {
                let _ = mark(&pool, || {}, record(slots));
            })
        };
        let _ = mark(&pool, || {}, record(slots.clone()));
        let _ = pool.scan(|slot| {
            let written = slots.0[slot].with(|cell| {
                // SAFETY: ordered after `record` by publication and slot ref-count acquisition.
                unsafe { *cell }
            });
            assert!(written > 0, "scan queried a slot before record finished");
            EventQuery::Done
        });
        maker.join().unwrap();
    });
}

// A live `EventPin` prevents its slot from being returned or re-recorded while held, even when a
// concurrent scanner completes the sequence and tries to reserve and re-record the slot. Once the
// pin drops, the slot returns to the pool exactly once.
#[test]
fn loom_pin_prevents_reuse_while_held_and_returns_slot_on_drop() {
    loom::model(|| {
        let pool = Arc::new(EventPool::new(1).unwrap());
        let slots = Arc::new(Slots([loom::cell::UnsafeCell::new(0)]));

        mark(
            &pool,
            || {},
            |slot| {
                slots.0[slot].with_mut(|cell| {
                    // SAFETY: exclusive ownership under reservation.
                    unsafe { *cell = 1 }
                });
                Ok(())
            },
        )
        .unwrap();

        let scanner_and_reuser = {
            let (pool, slots) = (pool.clone(), slots.clone());
            thread::spawn(move || {
                let _ = pool.scan(|slot| {
                    let seen = slots.0[slot].with(|cell| {
                        // SAFETY: `scan` pins the slot while querying.
                        unsafe { *cell }
                    });
                    assert_eq!(seen, 1);
                    EventQuery::Done
                });
                mark(
                    &pool,
                    || {},
                    |slot| {
                        slots.0[slot].with_mut(|cell| {
                            // SAFETY: slot returned to free stack only after `refs == 0`.
                            unsafe { *cell = 2 }
                        });
                        Ok(())
                    },
                )
            })
        };

        if let Some(pin) = pool.pin(1) {
            let seen = slots.0[pin.slot()].with(|cell| {
                // SAFETY: `pin` keeps `refs > 0` so no re-record can touch the slot.
                unsafe { *cell }
            });
            assert_eq!(seen, 1, "slot was re-recorded while EventPin was held");
            drop(pin);
        }

        match scanner_and_reuser.join().unwrap() {
            Ok(seq) => {
                assert_eq!(seq, 2);
                assert_eq!(pool.scan(|_| EventQuery::Done), None);
                assert_eq!(pool.done(), 2);
                let _reclaimed = pool.reserve(|| {}).expect("slot returned after seq 2");
            }
            Err(GpuError::Busy) => {
                assert_eq!(pool.done(), 1);
                // Dropping `pin` returned the slot to the free stack exactly once.
                let seq = mark(&pool, || {}, ok).expect("slot returned when pin dropped");
                assert_eq!(seq, 2);
            }
            Err(other) => panic!("unexpected error: {other}"),
        }
    });
}

// Two threads scanning the same completed sequence concurrently advance `done` monotonically and
// drop the pool's owner reference exactly once.
#[test]
fn loom_concurrent_scans_release_owner_ref_exactly_once() {
    loom::model(|| {
        let pool = Arc::new(EventPool::new(1).unwrap());
        assert_eq!(mark(&pool, || {}, ok).unwrap(), 1);

        let peer = {
            let pool = pool.clone();
            thread::spawn(move || pool.scan(|_| EventQuery::Done))
        };
        assert_eq!(pool.scan(|_| EventQuery::Done), None);
        assert_eq!(peer.join().unwrap(), None);
        assert_eq!(pool.done(), 1);

        // Slot must be available once and only once (double-push trips `FreeSlots::push` assert).
        assert_eq!(mark(&pool, || {}, ok).unwrap(), 2);
        assert_eq!(pool.reserve(|| {}).unwrap_err(), GpuError::Busy);
        assert_eq!(pool.scan(|_| EventQuery::Done), None);
        assert_eq!(pool.done(), 2);
    });
}
