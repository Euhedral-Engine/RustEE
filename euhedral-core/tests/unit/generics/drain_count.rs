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
fn open_counter_admits_follow_ups_and_retires_to_empty() {
    let count = DrainCount::new();
    assert_eq!(count.live(), 0);
    assert!(!count.is_closed());
    assert!(!count.is_drained());
    assert_eq!(count.retire(), RetireOutcome::Empty);
    assert_eq!(count.live(), 0);

    // Follow-up admission also succeeds while open and empty.
    assert!(count.admit_follow_up());
    assert_eq!(count.live(), 1);
    assert!(count.admit());
    assert_eq!(count.live(), 2);
    assert!(count.admit_follow_up());
    assert_eq!(count.live(), 3);
    assert!(!count.is_closed());
    assert!(!count.is_drained());

    assert_eq!(count.retire(), RetireOutcome::Live);
    assert_eq!(count.retire(), RetireOutcome::Live);
    assert_eq!(count.retire(), RetireOutcome::Live);
    assert_eq!(count.live(), 0);
    assert_eq!(count.retire(), RetireOutcome::Empty);
    assert!(!count.is_closed());
    assert!(!count.is_drained());
}

#[test]
fn closing_empty_counter_drains_once_and_refuses_all_later_admissions() {
    let count = DrainCount::default();
    assert!(count.close());
    assert!(!count.close(), "second close must not report drained again");
    assert!(count.is_closed());
    assert!(count.is_drained());
    assert_eq!(count.live(), 0);

    assert!(!count.admit());
    assert!(!count.admit_follow_up());
    assert_eq!(count.retire(), RetireOutcome::Empty);
    assert!(count.is_closed());
    assert!(count.is_drained());
    assert_eq!(count.live(), 0);
}

#[test]
fn closing_while_live_refuses_top_level_admit_allows_nested_follow_ups_and_drains_on_last_retire() {
    let count = DrainCount::new();
    assert!(count.admit());
    assert_eq!(count.live(), 1);

    assert!(!count.close(), "close while live must not report drained");
    assert!(!count.close(), "second close while live is idempotent");
    assert!(count.is_closed());
    assert!(!count.is_drained());
    assert_eq!(count.live(), 1);

    // Top-level admission is refused immediately once closed.
    assert!(!count.admit());
    assert_eq!(count.live(), 1);

    // Follow-up and nested follow-up admissions succeed while live > 0.
    assert!(count.admit_follow_up());
    assert_eq!(count.live(), 2);
    assert_eq!(count.retire(), RetireOutcome::Live);
    assert_eq!(count.live(), 1);
    assert!(!count.is_drained());

    // Parent retired, child is still live and can admit a nested follow-up.
    assert!(count.admit_follow_up());
    assert_eq!(count.live(), 2);
    assert_eq!(count.retire(), RetireOutcome::Live);
    assert_eq!(count.live(), 1);
    assert!(!count.is_drained());

    // Last retire transitions CLOSED | 1 -> CLOSED | 0 and reports Drained once.
    assert_eq!(count.retire(), RetireOutcome::Drained);
    assert_eq!(count.live(), 0);
    assert!(count.is_closed());
    assert!(count.is_drained());

    // Once drained, no admission, close, or retire changes state or reports drained again.
    assert!(!count.admit());
    assert!(!count.admit_follow_up());
    assert!(!count.close());
    assert_eq!(count.retire(), RetireOutcome::Empty);
    assert_eq!(count.live(), 0);
    assert!(count.is_drained());
}

#[test]
fn capacity_limit_refuses_without_overflowing_closed_bit_or_wrapping() {
    let open_full = DrainCount {
        state: AtomicUsize::new(CLOSED - 1),
    };
    assert_eq!(open_full.live(), CLOSED - 1);
    assert!(!open_full.is_closed());
    assert!(!open_full.admit(), "open counter at capacity must refuse");
    assert!(
        !open_full.admit_follow_up(),
        "open follow-up at capacity must refuse"
    );
    assert_eq!(open_full.live(), CLOSED - 1);
    assert!(!open_full.is_closed(), "CLOSED bit must remain clear");

    // Retiring one frees a slot for both admit and admit_follow_up.
    assert_eq!(open_full.retire(), RetireOutcome::Live);
    assert_eq!(open_full.live(), CLOSED - 2);
    assert!(open_full.admit());
    assert_eq!(open_full.live(), CLOSED - 1);
    assert!(!open_full.is_closed());

    let closed_full = DrainCount {
        state: AtomicUsize::new(CLOSED | (CLOSED - 1)),
    };
    assert_eq!(closed_full.live(), CLOSED - 1);
    assert!(closed_full.is_closed());
    assert!(!closed_full.is_drained());
    assert!(!closed_full.admit());
    assert!(
        !closed_full.admit_follow_up(),
        "closed follow-up at capacity must refuse without wrapping"
    );
    assert_eq!(closed_full.live(), CLOSED - 1);
    assert!(closed_full.is_closed());

    assert_eq!(closed_full.retire(), RetireOutcome::Live);
    assert_eq!(closed_full.live(), CLOSED - 2);
    assert!(closed_full.admit_follow_up());
    assert_eq!(closed_full.live(), CLOSED - 1);
    assert!(closed_full.is_closed());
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

            let t3 = scope.spawn(|| {
                let first = count.close();
                assert!(!count.close(), "second close must not report drained");
                first.then(|| read_all(&slots))
            });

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

        assert!(count.is_closed());
        assert!(count.is_drained());
        assert_eq!(count.live(), 0);
        assert!(!count.admit());
        assert!(!count.admit_follow_up());
        assert!(!count.close());
        assert_eq!(count.retire(), RetireOutcome::Empty);
    }
}
