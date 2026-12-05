use super::*;
use std::thread;

fn every(interval: u64) -> StopWatch {
    StopWatch::with_interval(NonZeroU64::new(interval).unwrap())
}

#[test]
fn stop_without_start_measures_nothing() {
    assert_eq!(every(1).stop(), None);
}

#[test]
fn an_interval_of_one_times_every_pair() {
    let mut watch = every(1);
    for _ in 0..3 {
        watch.start();
        assert!(watch.stop().is_some());
    }
}

#[test]
fn only_the_first_of_each_interval_is_timed() {
    let mut watch = every(4);
    let timed: Vec<bool> = (0..9)
        .map(|_| {
            watch.start();
            watch.stop().is_some()
        })
        .collect();
    assert_eq!(
        timed,
        [true, false, false, false, true, false, false, false, true]
    );
}

#[test]
fn intervals_need_not_be_powers_of_two() {
    let mut watch = every(3);
    let timed: Vec<bool> = (0..7)
        .map(|_| {
            watch.start();
            watch.stop().is_some()
        })
        .collect();
    assert_eq!(timed, [true, false, false, true, false, false, true]);
}

#[test]
fn a_second_start_does_not_restart_the_clock() {
    let mut watch = every(1);
    watch.start();
    thread::sleep(Duration::from_millis(5));
    watch.start();
    assert!(watch.stop().unwrap() >= Duration::from_millis(5));
    assert_eq!(watch.stop(), None);
}

#[test]
fn a_stop_watch_times_one_call_in_256() {
    let mut watch = StopWatch::new();
    let timed = (0..1024)
        .filter(|_| {
            watch.start();
            watch.stop().is_some()
        })
        .count();
    assert_eq!(timed, 4);
}

#[test]
fn a_clone_keeps_the_count_and_the_running_clock() {
    let mut watch = every(2);
    watch.start();
    let mut copy = watch.clone();
    assert!(copy.stop().is_some());
    assert!(watch.stop().is_some());
    watch.start();
    assert_eq!(watch.stop(), None);
}

#[test]
fn the_default_interval_is_256() {
    assert_eq!(StopWatch::new().interval().get(), 256);
    assert_eq!(StopWatch::default().interval(), StopWatch::DEFAULT_INTERVAL);
}

#[test]
fn try_skip_matches_start_stop_sampling_cadence() {
    let mut via_skip = every(4);
    let mut via_start = every(4);
    let skipped_pattern: Vec<bool> = (0..10)
        .map(|_| {
            if via_skip.try_skip() {
                false
            } else {
                via_skip.start();
                via_skip.stop().is_some()
            }
        })
        .collect();
    let start_pattern: Vec<bool> = (0..10)
        .map(|_| {
            via_start.start();
            via_start.stop().is_some()
        })
        .collect();
    assert_eq!(skipped_pattern, start_pattern);
    assert_eq!(
        skipped_pattern,
        [
            true, false, false, false, true, false, false, false, true, false
        ]
    );
}

#[test]
fn try_skip_returns_false_while_clock_is_running() {
    let mut watch = every(4);
    assert!(!watch.try_skip());
    watch.start();
    assert!(!watch.try_skip());
    assert!(watch.stop().is_some());
    assert!(watch.try_skip());
}
