use super::*;

fn counted() -> (Arc<AtomicUsize>, Done) {
    let calls = Arc::new(AtomicUsize::new(0));
    let counter = calls.clone();
    (
        calls,
        Box::new(move || {
            counter.fetch_add(1, Ordering::SeqCst);
        }),
    )
}

#[test]
fn calls_its_action_on_the_last_tick() {
    let (calls, done) = counted();
    let countdown = Countdown::new(2, done);
    countdown.tick();
    assert_eq!(calls.load(Ordering::SeqCst), 0);
    countdown.tick();
    assert_eq!(calls.load(Ordering::SeqCst), 1);
}

#[test]
fn a_count_of_zero_calls_its_action_at_once() {
    let (calls, done) = counted();
    let _countdown = Countdown::new(0, done);
    assert_eq!(calls.load(Ordering::SeqCst), 1);
}
