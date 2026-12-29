use std::sync::Arc;
use std::time::{Duration, Instant};

use super::Timeouts;

#[test]
fn full_timeout_heap_returns_the_uncalled_factory_until_a_slot_is_free() {
    let now = Instant::now();
    let mut timeouts = Timeouts::with_capacity(1).unwrap();
    let original = timeouts.arm(now, |_| 7).ok().unwrap();
    let calls = std::cell::Cell::new(0);
    let factory = timeouts
        .arm(now, |_| {
            calls.set(calls.get() + 1);
            19
        })
        .err()
        .unwrap();
    assert_eq!(calls.get(), 0);
    assert!(timeouts.cancel(original));
    assert!(timeouts.arm(now, factory).is_ok());
    assert_eq!(calls.get(), 1);
    assert_eq!(timeouts.pop_due(now), Some(19));
}

#[test]
fn impossible_timeout_reservation_preserves_armed_events() {
    let now = Instant::now();
    let mut timeouts = Timeouts::new();
    assert!(timeouts.arm(now, |_| 7).is_ok());
    assert!(timeouts.reserve_slots(usize::MAX).is_err());
    assert!(Timeouts::<u8>::with_capacity(usize::MAX).is_err());
    assert!(timeouts.arm(now, |_| 19).is_ok());
    assert_eq!(timeouts.pop_due(now), Some(7));
    assert_eq!(timeouts.pop_due(now), Some(19));
}

#[test]
fn an_event_comes_out_at_its_deadline_and_not_before() {
    let start = Instant::now();
    let mut timeouts = Timeouts::new();
    timeouts
        .arm(start + Duration::from_secs(5), |_| "late")
        .ok()
        .unwrap();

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
    timeouts
        .arm(start + Duration::from_secs(3), |_| "c")
        .ok()
        .unwrap();
    timeouts
        .arm(start + Duration::from_secs(1), |_| "a")
        .ok()
        .unwrap();
    timeouts
        .arm(start + Duration::from_secs(3), |_| "d")
        .ok()
        .unwrap();
    timeouts
        .arm(start + Duration::from_secs(2), |_| "b")
        .ok()
        .unwrap();

    let now = start + Duration::from_secs(10);
    let order: Vec<_> = std::iter::from_fn(|| timeouts.pop_due(now)).collect();
    assert_eq!(order, ["a", "b", "c", "d"]);
    assert_eq!(timeouts.next_deadline(), None);
}

#[test]
fn each_arm_hands_the_event_a_generation_of_its_own() {
    let start = Instant::now();
    let mut timeouts = Timeouts::new();
    let first = timeouts
        .arm(start, |generation| generation)
        .ok()
        .unwrap()
        .generation;
    let second = timeouts
        .arm(start, |generation| generation)
        .ok()
        .unwrap()
        .generation;

    assert_ne!(first, second);
    assert_eq!(timeouts.pop_due(start), Some(first));
    assert_eq!(timeouts.pop_due(start), Some(second));
}

#[test]
fn a_cancelled_event_never_comes_out_and_its_deadline_goes() {
    let start = Instant::now();
    let mut timeouts = Timeouts::new();
    let early = timeouts
        .arm(start + Duration::from_secs(1), |_| "early")
        .ok()
        .unwrap();
    timeouts
        .arm(start + Duration::from_secs(2), |_| "late")
        .ok()
        .unwrap();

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
    let fired = timeouts.arm(start, |_| "fired").ok().unwrap();
    assert_eq!(timeouts.pop_due(start), Some("fired"));
    // The slot of the fired timer is free again: the new timer takes it.
    let reused = timeouts
        .arm(start + Duration::from_secs(1), |_| "reused")
        .ok()
        .unwrap();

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
    let timer = timeouts
        .arm(start + Duration::from_secs(30), {
            let held = Arc::clone(&held);
            move |_| held
        })
        .ok()
        .unwrap();
    assert_eq!(Arc::strong_count(&held), 2);

    timeouts.cancel(timer);

    assert_eq!(
        Arc::strong_count(&held),
        1,
        "the heap still holds the event"
    );
}

#[test]
fn a_foreign_timer_cannot_cancel_a_local_event() {
    let deadline = Instant::now();
    let mut first = Timeouts::new();
    let mut second = Timeouts::new();
    let first_timer = first.arm(deadline, |_| "first").ok().unwrap();
    let second_timer = second.arm(deadline, |_| "second").ok().unwrap();

    assert!(!second.cancel(first_timer));
    assert!(!first.cancel(second_timer));
    assert_eq!(first.pop_due(deadline), Some("first"));
    assert_eq!(second.pop_due(deadline), Some("second"));
}

#[test]
fn exhausted_generations_refuse_arming_and_preserve_deadline_order() {
    let deadline = Instant::now();
    let mut timeouts = Timeouts::new();
    let stale = timeouts.arm(deadline, |_| "stale").ok().unwrap();
    assert!(timeouts.cancel(stale));
    timeouts.next_generation = Some(u64::MAX - 1);
    assert!(timeouts.arm(deadline, |_| "first").is_ok());
    assert!(timeouts.arm(deadline, |_| "last").is_ok());

    let factory = || panic!("an exhausted queue must not call the factory");
    assert!(timeouts.arm(deadline, |_| factory()).is_err());
    assert!(!timeouts.cancel(stale));
    assert_eq!(timeouts.pop_due(deadline), Some("first"));
    assert_eq!(timeouts.pop_due(deadline), Some("last"));
    assert!(timeouts.arm_reserved(deadline, |_| factory()).is_err());
}
