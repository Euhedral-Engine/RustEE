use std::sync::Arc;
use std::time::{Duration, Instant};

use super::Timeouts;

#[test]
fn an_event_comes_out_at_its_deadline_and_not_before() {
    let start = Instant::now();
    let mut timeouts = Timeouts::new();
    timeouts.arm(start + Duration::from_secs(5), |_| "late");

    assert_eq!(timeouts.pop_due(start + Duration::from_millis(4999)), None);
    assert_eq!(
        timeouts.pop_due(start + Duration::from_secs(5)),
        Some("late")
    );
    assert_eq!(timeouts.pop_due(start + Duration::from_secs(9)), None);
}

#[test]
fn events_come_out_by_deadline_then_by_arming_order() {
    let start = Instant::now();
    let mut timeouts = Timeouts::new();
    timeouts.arm(start + Duration::from_secs(3), |_| "c");
    timeouts.arm(start + Duration::from_secs(1), |_| "a");
    timeouts.arm(start + Duration::from_secs(3), |_| "d");
    timeouts.arm(start + Duration::from_secs(2), |_| "b");

    let now = start + Duration::from_secs(10);
    let order: Vec<_> = std::iter::from_fn(|| timeouts.pop_due(now)).collect();
    assert_eq!(order, ["a", "b", "c", "d"]);
    assert_eq!(timeouts.next_deadline(), None);
}

#[test]
fn each_arm_hands_the_event_a_generation_of_its_own() {
    let start = Instant::now();
    let mut timeouts = Timeouts::new();
    let first = timeouts.arm(start, |generation| generation).generation;
    let second = timeouts.arm(start, |generation| generation).generation;

    assert_ne!(first, second);
    assert_eq!(timeouts.pop_due(start), Some(first));
    assert_eq!(timeouts.pop_due(start), Some(second));
}

#[test]
fn a_cancelled_event_never_comes_out_and_its_deadline_goes() {
    let start = Instant::now();
    let mut timeouts = Timeouts::new();
    let early = timeouts.arm(start + Duration::from_secs(1), |_| "early");
    timeouts.arm(start + Duration::from_secs(2), |_| "late");

    assert!(timeouts.cancel(early));
    assert_eq!(
        timeouts.next_deadline(),
        Some(start + Duration::from_secs(2))
    );
    let now = start + Duration::from_secs(9);
    assert_eq!(timeouts.pop_due(now), Some("late"));
    assert_eq!(timeouts.pop_due(now), None);
}

#[test]
fn cancelling_a_timer_that_came_out_or_was_cancelled_touches_nothing() {
    let start = Instant::now();
    let mut timeouts = Timeouts::new();
    let fired = timeouts.arm(start, |_| "fired");
    assert_eq!(timeouts.pop_due(start), Some("fired"));
    // The slot of the fired timer is free again: the new timer takes it.
    let reused = timeouts.arm(start + Duration::from_secs(1), |_| "reused");

    assert!(!timeouts.cancel(fired), "a fired timer cancelled another");
    assert!(timeouts.cancel(reused));
    assert!(!timeouts.cancel(reused));
    assert_eq!(timeouts.pop_due(start + Duration::from_secs(9)), None);
}

#[test]
fn a_cancelled_event_is_dropped_at_once() {
    let start = Instant::now();
    let mut timeouts = Timeouts::new();
    let held = Arc::new(());
    let timer = timeouts.arm(start + Duration::from_secs(30), {
        let held = Arc::clone(&held);
        move |_| held
    });
    assert_eq!(Arc::strong_count(&held), 2);

    timeouts.cancel(timer);

    assert_eq!(
        Arc::strong_count(&held),
        1,
        "the heap still holds the event"
    );
}
