use super::*;

fn every(interval: u64) -> StopWatch {
    StopWatch::with_interval(NonZeroU64::new(interval).unwrap())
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
