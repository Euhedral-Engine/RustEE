use super::*;
use loom::sync::Arc;
use loom::thread;

#[test]
fn loom_close_racing_admit_and_retire_reports_drain_exactly_once() {
    loom::model(|| {
        let count = Arc::new(DrainCount::new());

        let worker = {
            let count = Arc::clone(&count);
            thread::spawn(move || {
                if count.admit() {
                    matches!(count.retire(), RetireOutcome::Drained)
                } else {
                    false
                }
            })
        };
        let closer = {
            let count = Arc::clone(&count);
            thread::spawn(move || count.close())
        };

        let worker_drained = worker.join().unwrap();
        let closer_drained = closer.join().unwrap();

        assert_eq!(
            usize::from(worker_drained) + usize::from(closer_drained),
            1,
            "drain transition must be reported exactly once"
        );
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
        assert!(count.admit());

        let closer = {
            let count = Arc::clone(&count);
            thread::spawn(move || count.close())
        };

        // Parent is still live, so follow-up admission must always succeed even if close raced ahead.
        assert!(
            count.admit_follow_up(),
            "follow-up must succeed while parent is live"
        );

        let follow_up = {
            let count = Arc::clone(&count);
            thread::spawn(move || matches!(count.retire(), RetireOutcome::Drained))
        };

        let parent_drained = matches!(count.retire(), RetireOutcome::Drained);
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
