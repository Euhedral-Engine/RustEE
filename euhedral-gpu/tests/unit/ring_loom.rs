use super::*;
use loom::sync::Arc;
use loom::sync::atomic::AtomicU64 as LoomCell;
use loom::thread;

fn ok(_: usize) -> Result<(), GpuError> {
    Ok(())
}

// Two threads make a marker each on a ring of two: they get 1 and 2, whichever records first, and a scan that
// follows both counts both complete.
#[test]
fn loom_two_markers_get_distinct_numbers_and_both_complete() {
    loom::model(|| {
        let ring = Arc::new(MarkerRing::new(2));
        let other = {
            let ring = ring.clone();
            thread::spawn(move || ring.mark(|| {}, ok).unwrap())
        };
        let mine = ring.mark(|| {}, ok).unwrap();
        let theirs = other.join().unwrap();
        assert_eq!(mine.min(theirs), 1);
        assert_eq!(mine.max(theirs), 2);
        ring.scan(|_| Query::Done);
        assert_eq!(ring.done(), 2);
    });
}

/// What the record call writes: plain memory, so that the checker reports a read that is not ordered after the write.
struct Slots([loom::cell::UnsafeCell<u64>; 2]);

// SAFETY: the ring orders every access; the model exists to check that it does.
unsafe impl Sync for Slots {}

// A scan that runs while a marker is being recorded never vouches for a slot whose record call has not returned:
// what it queries it finds recorded, with the write of the record call ordered before the query. (Both threads
// make a marker, so that the checker has a conflicting access to interleave the scan with.)
#[test]
fn loom_a_scan_never_vouches_for_a_marker_still_being_recorded() {
    loom::model(|| {
        let ring = Arc::new(MarkerRing::new(2));
        let slots = Arc::new(Slots([
            loom::cell::UnsafeCell::new(0),
            loom::cell::UnsafeCell::new(0),
        ]));
        let record = |slots: Arc<Slots>| {
            move |slot: usize| {
                slots.0[slot].with_mut(|cell| {
                    // SAFETY: the claimant owns the slot until it stores its entry.
                    unsafe { *cell += 1 }
                });
                Ok(())
            }
        };
        let maker = {
            let (ring, slots) = (ring.clone(), slots.clone());
            thread::spawn(move || {
                let _ = ring.mark(|| {}, record(slots));
            })
        };
        let _ = ring.mark(|| {}, record(slots.clone()));
        ring.scan(|slot| {
            // A query reads the slot the record call wrote: ordered after it, or the checker says so.
            let written = slots.0[slot].with(|cell| {
                // SAFETY: ordered after the write by the entry the scan saw.
                unsafe { *cell }
            });
            assert!(written > 0, "a query of a slot whose record is not stored");
            Query::Done
        });
        maker.join().unwrap();
    });
}

// A pin that is granted holds its slot as its marker left it: a claimant that re-records the slot waits the pin out,
// so what the awaiter reads under the pin is ordered after the write of the marker it pinned, and the claimant's
// write is ordered after the awaiter's read (the slot contents are a model cell: the checker reports any access
// the pin does not order). A pin that is refused is for a marker whose slot was claimed again.
#[test]
fn loom_a_granted_pin_sees_its_own_marker_in_the_slot() {
    loom::model(|| {
        let ring = Arc::new(MarkerRing::new(2));
        let slots = Arc::new(Slots([
            loom::cell::UnsafeCell::new(0),
            loom::cell::UnsafeCell::new(0),
        ]));
        let record = |slots: Arc<Slots>, ring: Arc<MarkerRing>| {
            move |slot: usize| {
                let value = ring.claimed();
                slots.0[slot].with_mut(|cell| {
                    // SAFETY: the claimant owns the slot until it stores its entry.
                    unsafe { *cell = value }
                });
                Ok(())
            }
        };
        for _ in 0..2 {
            ring.mark(|| {}, record(slots.clone(), ring.clone()))
                .unwrap();
        }
        ring.scan(|_| Query::Done);
        // Marker 3 re-records marker 1's slot while an awaiter pins marker 1.
        let claimant = {
            let (ring, slots) = (ring.clone(), slots.clone());
            thread::spawn(move || {
                let record = record(slots, ring.clone());
                // Refused outright when the pin is already up, which leaves the slot alone.
                ring.mark(|| {}, record)
            })
        };
        if let Some(pin) = ring.pin(1) {
            let seen = slots.0[ring.slot(1)].with(|cell| {
                // SAFETY: the pin keeps the claimant from writing the slot.
                unsafe { *cell }
            });
            assert_eq!(seen, 1, "the slot was re-recorded under a pin");
            drop(pin);
        }
        assert!(matches!(
            claimant.join().unwrap(),
            Ok(3) | Err(GpuError::Busy)
        ));
    });
}
