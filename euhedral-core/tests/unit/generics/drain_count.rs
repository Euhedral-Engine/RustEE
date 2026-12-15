use super::*;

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
