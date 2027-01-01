use super::*;
use std::cell::UnsafeCell;
use std::thread;

/// Plain payload cell checked under Miri for cross-thread happens-before visibility.
struct PayloadSlot(UnsafeCell<usize>);

// SAFETY: each slot is written at most once by its owning thread after admission and before
// `retire()`, and read only after a thread observes drain (`close() == true` or
// `retire() == RetireOutcome::Drained`), which synchronizes-with all prior retires.
unsafe impl Sync for PayloadSlot {}

impl PayloadSlot {
    const fn new(value: usize) -> Self {
        Self(UnsafeCell::new(value))
    }

    fn write(&self, value: usize) {
        // SAFETY: sole writer holds an admitted unit and finishes before `retire()`.
        unsafe { *self.0.get() = value };
    }

    fn read(&self) -> usize {
        // SAFETY: caller observed drain, which happens-after every admitted unit's `retire()`.
        unsafe { *self.0.get() }
    }
}

fn read_all(slots: &[PayloadSlot; 4]) -> [usize; 4] {
    [
        slots[0].read(),
        slots[1].read(),
        slots[2].read(),
        slots[3].read(),
    ]
}

#[test]
fn debug_reports_live_and_closed_state() {
    let count = DrainCount::new();
    assert_eq!(
        format!("{count:?}"),
        "DrainCount { live: 0, closed: false }"
    );
    assert!(count.admit());
    assert!(!count.close());
    assert_eq!(format!("{count:?}"), "DrainCount { live: 1, closed: true }");
}

#[test]
fn concurrent_admit_follow_up_retire_and_close_drains_once_and_publishes_writes() {
    const ROUNDS: usize = if cfg!(miri) { 16 } else { 2_000 };
    const TAGS: [usize; 4] = [101, 202, 303, 404];

    for round in 0..ROUNDS {
        let count = DrainCount::new();
        let slots = [
            PayloadSlot::new(0),
            PayloadSlot::new(0),
            PayloadSlot::new(0),
            PayloadSlot::new(0),
        ];
        let start_with_parent = round % 2 == 1;
        if start_with_parent {
            assert!(count.admit());
        }

        let (admitted, observed) = thread::scope(|scope| {
            let t0 = scope.spawn(|| {
                if start_with_parent {
                    slots[0].write(TAGS[0]);
                    assert!(
                        count.admit_follow_up(),
                        "follow-up must succeed while parent is live"
                    );
                    slots[1].write(TAGS[1]);
                    assert_eq!(
                        count.retire(),
                        RetireOutcome::Live,
                        "parent is still live when follow-up retires"
                    );
                    let drained = matches!(count.retire(), RetireOutcome::Drained);
                    ([true, true], drained.then(|| read_all(&slots)))
                } else if count.admit() {
                    slots[0].write(TAGS[0]);
                    let drained = matches!(count.retire(), RetireOutcome::Drained);
                    ([true, false], drained.then(|| read_all(&slots)))
                } else {
                    ([false, false], None)
                }
            });

            let t1 = scope.spawn(|| {
                if start_with_parent {
                    if count.admit() {
                        slots[2].write(TAGS[2]);
                        let drained = matches!(count.retire(), RetireOutcome::Drained);
                        (true, false, drained.then(|| read_all(&slots)))
                    } else {
                        (false, false, None)
                    }
                } else if count.admit() {
                    slots[1].write(TAGS[1]);
                    assert!(
                        count.admit_follow_up(),
                        "follow-up must succeed while caller is live"
                    );
                    slots[2].write(TAGS[2]);
                    assert_eq!(
                        count.retire(),
                        RetireOutcome::Live,
                        "caller still holds its own live unit"
                    );
                    let drained = matches!(count.retire(), RetireOutcome::Drained);
                    (true, true, drained.then(|| read_all(&slots)))
                } else {
                    (false, false, None)
                }
            });

            let t2 = scope.spawn(|| {
                if count.admit_follow_up() {
                    slots[3].write(TAGS[3]);
                    let drained = matches!(count.retire(), RetireOutcome::Drained);
                    (true, drained.then(|| read_all(&slots)))
                } else {
                    (false, None)
                }
            });

            let t3 = scope.spawn(|| count.close().then(|| read_all(&slots)));

            let (a0, d0) = t0.join().unwrap();
            let (a1_primary, a1_follow, d1) = t1.join().unwrap();
            let (a2, d2) = t2.join().unwrap();
            let d3 = t3.join().unwrap();

            let admitted = if start_with_parent {
                [a0[0], a0[1], a1_primary, a2]
            } else {
                [a0[0], a1_primary, a1_follow, a2]
            };

            let mut drain_snapshots = [d0, d1, d2, d3].into_iter().flatten();
            let observed = drain_snapshots
                .next()
                .expect("exactly one thread must observe drain");
            assert!(
                drain_snapshots.next().is_none(),
                "drain transition must not be observed twice"
            );
            (admitted, observed)
        });

        for i in 0..4 {
            let expected = if admitted[i] { TAGS[i] } else { 0 };
            assert_eq!(
                observed[i], expected,
                "round {round}, slot {i}: drain observer must see exact retired payload"
            );
        }
    }
}
