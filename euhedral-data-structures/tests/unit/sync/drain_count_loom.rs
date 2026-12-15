use super::*;
use loom::cell::UnsafeCell as LoomCell;
use loom::sync::Arc;
use loom::thread;

/// Plain payload cell checked by Loom for cross-thread data races.
struct SharedCell(LoomCell<usize>);

// SAFETY: each cell is written once by its owning unit before `retire()` and read only after a
// thread observes the drain transition (`close() == true` or `retire() == RetireOutcome::Drained`).
unsafe impl Sync for SharedCell {}

impl SharedCell {
    fn new(value: usize) -> Self {
        Self(LoomCell::new(value))
    }

    fn write(&self, value: usize) {
        // SAFETY: sole writer accesses the cell before releasing through `retire()`.
        self.0.with_mut(|slot| unsafe { *slot = value });
    }

    fn read(&self) -> usize {
        // SAFETY: called only after observing drain, which synchronizes-with all prior retires.
        self.0.with(|slot| unsafe { *slot })
    }
}

#[test]
fn loom_close_racing_admit_and_retire_reports_drain_exactly_once() {
    loom::model(|| {
        let count = Arc::new(DrainCount::new());
        let payload = Arc::new(SharedCell::new(0));

        let worker = {
            let count = Arc::clone(&count);
            let payload = Arc::clone(&payload);
            thread::spawn(move || {
                if count.admit() {
                    payload.write(42);
                    let drained = matches!(count.retire(), RetireOutcome::Drained);
                    if drained {
                        assert_eq!(payload.read(), 42);
                    }
                    (true, drained)
                } else {
                    (false, false)
                }
            })
        };
        let closer = {
            let count = Arc::clone(&count);
            let payload = Arc::clone(&payload);
            thread::spawn(move || {
                if count.close() {
                    Some(payload.read())
                } else {
                    None
                }
            })
        };

        let (worker_admitted, worker_drained) = worker.join().unwrap();
        let closer_seen = closer.join().unwrap();
        let closer_drained = closer_seen.is_some();

        assert_eq!(
            usize::from(worker_drained) + usize::from(closer_drained),
            1,
            "drain transition must be reported exactly once"
        );
        if let Some(seen) = closer_seen {
            let expected = if worker_admitted { 42 } else { 0 };
            assert_eq!(seen, expected, "drain must observe prior retired writes");
        }
        assert!(count.is_closed());
        assert!(count.is_drained());
        assert_eq!(count.live(), 0);
        assert!(!count.admit());
        assert!(!count.admit_follow_up());
        assert!(!count.close());
        assert_eq!(count.retire(), RetireOutcome::Empty);
    });
}

#[test]
fn loom_follow_up_racing_close_and_parent_retire_reports_drain_exactly_once() {
    loom::model(|| {
        let count = Arc::new(DrainCount::new());
        let parent_payload = Arc::new(SharedCell::new(0));
        let follow_up_payload = Arc::new(SharedCell::new(0));
        assert!(count.admit());

        let closer = {
            let count = Arc::clone(&count);
            let parent_payload = Arc::clone(&parent_payload);
            let follow_up_payload = Arc::clone(&follow_up_payload);
            thread::spawn(move || {
                if count.close() {
                    assert_eq!((parent_payload.read(), follow_up_payload.read()), (10, 20));
                    true
                } else {
                    false
                }
            })
        };

        // Parent is still live, so follow-up admission must always succeed even if close raced ahead.
        assert!(
            count.admit_follow_up(),
            "follow-up must succeed while parent is live"
        );

        let follow_up = {
            let count = Arc::clone(&count);
            let parent_payload = Arc::clone(&parent_payload);
            let follow_up_payload = Arc::clone(&follow_up_payload);
            thread::spawn(move || {
                follow_up_payload.write(20);
                if matches!(count.retire(), RetireOutcome::Drained) {
                    assert_eq!((parent_payload.read(), follow_up_payload.read()), (10, 20));
                    true
                } else {
                    false
                }
            })
        };

        parent_payload.write(10);
        let parent_drained = if matches!(count.retire(), RetireOutcome::Drained) {
            assert_eq!((parent_payload.read(), follow_up_payload.read()), (10, 20));
            true
        } else {
            false
        };
        let closer_drained = closer.join().unwrap();
        let follow_up_drained = follow_up.join().unwrap();

        assert_eq!(
            usize::from(closer_drained)
                + usize::from(parent_drained)
                + usize::from(follow_up_drained),
            1,
            "drain transition must be reported exactly once across close and both retires"
        );
        assert!(count.is_closed());
        assert!(count.is_drained());
        assert_eq!(count.live(), 0);
    });
}

#[test]
fn loom_follow_up_after_last_retire_never_resurrects_drained_count() {
    loom::model(|| {
        let count = Arc::new(DrainCount::new());
        assert!(count.admit());

        let closer = {
            let count = Arc::clone(&count);
            thread::spawn(move || count.close())
        };
        let parent_retirer = {
            let count = Arc::clone(&count);
            thread::spawn(move || matches!(count.retire(), RetireOutcome::Drained))
        };

        let follow_up_drained = if count.admit_follow_up() {
            matches!(count.retire(), RetireOutcome::Drained)
        } else {
            false
        };

        let closer_drained = closer.join().unwrap();
        let parent_drained = parent_retirer.join().unwrap();

        assert_eq!(
            usize::from(closer_drained)
                + usize::from(parent_drained)
                + usize::from(follow_up_drained),
            1,
            "a drained counter must never resurrect or report drain twice"
        );
        assert!(count.is_closed());
        assert!(count.is_drained());
        assert_eq!(count.live(), 0);
        assert!(!count.admit_follow_up());
    });
}
