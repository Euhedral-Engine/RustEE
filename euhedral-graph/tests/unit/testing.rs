
use super::*;

#[test]
fn work_runs_in_order_each_after_its_cost() {
    let (pool, timelines) = FakeTimeline::pool(&["compute"]);
    let first = timelines[0].submit(Duration::from_millis(50), &[]);
    let second = timelines[0].submit(Duration::from_millis(50), &[]);
    assert_eq!((first.value, second.value), (1, 2));
    assert!(!pool.reached(first), "nothing is done at once");
    let (a, b) = (
        timelines[0].done_at_ns(first).unwrap(),
        timelines[0].done_at_ns(second).unwrap(),
    );
    assert!(b >= a + 50_000_000, "in order, each after its cost");
}

#[test]
fn a_wait_on_another_lane_orders_behind_its_marker() {
    let (_pool, timelines) = FakeTimeline::pool(&["transfer", "compute"]);
    let transferred = timelines[0].submit(Duration::from_millis(40), &[]);
    let computed = timelines[1].submit(Duration::from_millis(1), &[transferred]);
    assert!(
        timelines[1].done_at_ns(computed).unwrap()
            >= timelines[0].done_at_ns(transferred).unwrap() + 1_000_000
    );
}

#[test]
fn zero_cost_work_with_no_waits_is_reached_at_once() {
    let (pool, timelines) = FakeTimeline::pool(&["copy"]);
    let marker = timelines[0].submit(Duration::ZERO, &[]);
    assert!(pool.reached(marker));
}

#[test]
fn a_stepped_pool_completes_work_only_when_its_clock_reaches_it() {
    let clock = StepClock::new();
    let (pool, timelines) = FakeTimeline::pool_stepped(&["a", "b"], &clock);
    let first = timelines[0].submit(Duration::from_millis(5), &[]);
    let behind = timelines[0].submit(Duration::from_millis(5), &[]);
    let other = timelines[1].submit(Duration::from_millis(2), &[first]);
    assert_eq!(timelines[0].done_at_ns(first), Some(5_000_000));
    assert_eq!(timelines[0].done_at_ns(behind), Some(10_000_000));
    assert_eq!(timelines[1].done_at_ns(other), Some(7_000_000));
    assert!(!pool.reached(first), "real time does not complete it");
    assert_eq!(timelines[0].until_done(first), Duration::from_millis(5));
    clock.advance_to(5_000_000);
    assert!(pool.reached(first) && !pool.reached(behind) && !pool.reached(other));
    assert_eq!(timelines[0].until_done(first), Duration::ZERO);
    clock.advance_to(10_000_000);
    assert!(pool.reached(behind) && pool.reached(other));
    // A submission now starts at the clock's time.
    let late = timelines[1].submit(Duration::from_millis(1), &[]);
    assert_eq!(timelines[1].done_at_ns(late), Some(11_000_000));
}

#[test]
fn a_step_clock_never_goes_back() {
    let clock = StepClock::new();
    clock.advance_to(9);
    clock.advance_to(4);
    assert_eq!(clock.now_ns(), 9);
}

#[test]
fn step_clock_advance_by_adds_and_saturates() {
    let clock = StepClock::new();
    clock.advance_by(Duration::from_millis(5));
    assert_eq!(clock.now_ns(), 5_000_000);
    clock.advance_by(Duration::from_nanos(250));
    assert_eq!(clock.now_ns(), 5_000_250);
    clock.advance_by(Duration::MAX);
    assert_eq!(clock.now_ns(), u64::MAX);
}

#[test]
fn the_next_completion_is_the_earliest_one_after_a_time_on_any_lane() {
    let clock = StepClock::new();
    let (_pool, timelines) = FakeTimeline::pool_stepped(&["a", "b"], &clock);
    assert_eq!(timelines[0].next_done_after_ns(0), None);
    timelines[0].submit(Duration::from_nanos(30), &[]);
    timelines[0].submit(Duration::from_nanos(30), &[]);
    timelines[1].submit(Duration::from_nanos(45), &[]);
    let next = |after| timelines[1].next_done_after_ns(after);
    assert_eq!(next(0), Some(30));
    assert_eq!(next(29), Some(30));
    assert_eq!(next(30), Some(45), "completing at the time is not after it");
    assert_eq!(next(45), Some(60));
    assert_eq!(next(60), None);
}
