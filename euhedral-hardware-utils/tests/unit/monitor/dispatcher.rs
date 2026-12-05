use super::*;
use euhedral_data_structures::sync::HotScope;
#[allow(clippy::disallowed_types, reason = "test fixture")]
use std::sync::Mutex;
use std::sync::atomic::AtomicUsize;
use std::sync::mpsc;
use std::time::{Duration, Instant};

fn wait_until(condition: impl Fn() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(5);
    while !condition() {
        assert!(Instant::now() < deadline, "timed out");
        thread::sleep(Duration::from_millis(1));
    }
}

#[test]
fn delivers_to_every_listener_and_isolates_panics() {
    let dispatcher = LatestValueDispatcher::new("test-dispatcher").unwrap();
    let (sender, receiver) = mpsc::channel();
    dispatcher.add_listener(|_: &u32| panic!("listener failure"));
    let sender = Mutex::new(sender);
    dispatcher.add_listener(move |value: &u32| sender.lock().unwrap().send(*value).unwrap());
    dispatcher.offer(7);
    assert_eq!(receiver.recv_timeout(Duration::from_secs(5)).unwrap(), 7);
    dispatcher.offer(8);
    assert_eq!(receiver.recv_timeout(Duration::from_secs(5)).unwrap(), 8);
}

#[test]
fn coalesces_to_the_latest_value_while_a_listener_is_busy() {
    let dispatcher = LatestValueDispatcher::new("test-dispatcher").unwrap();
    let (entered, entered_rx) = mpsc::channel();
    let (release, release_rx) = mpsc::channel::<()>();
    let seen = Arc::new(Mutex::new(Vec::new()));
    let recorded = Arc::clone(&seen);
    let (entered, release_rx) = (Mutex::new(entered), Mutex::new(release_rx));
    dispatcher.add_listener(move |value: &u32| {
        recorded.lock().unwrap().push(*value);
        if *value == 1 {
            entered.lock().unwrap().send(()).unwrap();
            release_rx.lock().unwrap().recv().unwrap();
        }
    });
    dispatcher.offer(1);
    entered_rx.recv_timeout(Duration::from_secs(5)).unwrap();
    for value in 2..=5 {
        dispatcher.offer(value);
    }
    release.send(()).unwrap();
    wait_until(|| seen.lock().unwrap().len() == 2);
    thread::sleep(Duration::from_millis(20));
    assert_eq!(*seen.lock().unwrap(), [1, 5]);
}

#[test]
fn removed_listeners_stop_receiving() {
    let dispatcher = LatestValueDispatcher::new("test-dispatcher").unwrap();
    let count = Arc::new(AtomicUsize::new(0));
    let counted = Arc::clone(&count);
    let id = dispatcher.add_listener(move |_: &u32| {
        counted.fetch_add(1, Ordering::SeqCst);
    });
    dispatcher.offer(1);
    wait_until(|| count.load(Ordering::SeqCst) == 1);
    assert!(dispatcher.remove_listener(id));
    assert!(!dispatcher.remove_listener(id));
    dispatcher.offer(2);
    thread::sleep(Duration::from_millis(20));
    assert_eq!(count.load(Ordering::SeqCst), 1);
}

#[test]
fn close_runs_the_hook_once_after_the_thread_is_done() {
    let dispatcher = Arc::new(LatestValueDispatcher::<u32>::new("test-dispatcher").unwrap());
    let ran = Arc::new(AtomicUsize::new(0));
    let closed_when_run = Arc::new(AtomicBool::new(false));
    let (hook_ran, hook_closed, observed) = (
        Arc::clone(&ran),
        Arc::clone(&closed_when_run),
        Arc::clone(&dispatcher),
    );
    dispatcher.begin_close(Some(Box::new(move || {
        hook_closed.store(observed.is_closed(), Ordering::SeqCst);
        hook_ran.fetch_add(1, Ordering::SeqCst);
    })));
    dispatcher.begin_close(Some(Box::new(|| panic!("second hook must not run"))));
    wait_until(|| ran.load(Ordering::SeqCst) == 1);
    assert!(dispatcher.is_closed());
    assert!(closed_when_run.load(Ordering::SeqCst));
    dispatcher.offer(1);
    assert!(!dispatcher.is_dispatch_thread());
}

#[test]
fn listeners_can_tell_they_run_on_the_dispatch_thread() {
    let dispatcher = Arc::new(LatestValueDispatcher::new("test-dispatcher").unwrap());
    let inside = Arc::new(AtomicBool::new(false));
    let (seen, observed) = (Arc::clone(&inside), Arc::downgrade(&dispatcher));
    dispatcher.add_listener(move |_: &u32| {
        if let Some(dispatcher) = observed.upgrade() {
            seen.store(dispatcher.is_dispatch_thread(), Ordering::SeqCst);
        }
    });
    dispatcher.offer(1);
    wait_until(|| inside.load(Ordering::SeqCst));
}

/// A value that counts its drops.
struct Counted {
    id: u32,
    drops: Arc<AtomicUsize>,
}

impl Drop for Counted {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::SeqCst);
    }
}

/// A listener that blocks inside its first delivery until released.
fn gated_recorder(
    dispatcher: &LatestValueDispatcher<u32>,
) -> (Arc<Mutex<Vec<u32>>>, mpsc::Receiver<()>, mpsc::Sender<()>) {
    let (entered, entered_rx) = mpsc::channel();
    let (release, release_rx) = mpsc::channel::<()>();
    let seen = Arc::new(Mutex::new(Vec::new()));
    let recorded = Arc::clone(&seen);
    let (entered, release_rx) = (Mutex::new(entered), Mutex::new(release_rx));
    dispatcher.add_listener(move |value: &u32| {
        recorded.lock().unwrap().push(*value);
        if *value == 1 {
            entered.lock().unwrap().send(()).unwrap();
            release_rx.lock().unwrap().recv().unwrap();
        }
    });
    (seen, entered_rx, release)
}

#[test]
fn offers_racing_close_deliver_the_latest_or_nothing_after_close() {
    let drops = Arc::new(AtomicUsize::new(0));
    let dispatcher = LatestValueDispatcher::new("test-dispatcher").unwrap();
    let (entered, entered_rx) = mpsc::channel();
    let (release, release_rx) = mpsc::channel::<()>();
    let seen = Arc::new(Mutex::new(Vec::new()));
    let recorded = Arc::clone(&seen);
    let (entered, release_rx) = (Mutex::new(entered), Mutex::new(release_rx));
    dispatcher.add_listener(move |value: &Counted| {
        recorded.lock().unwrap().push(value.id);
        if value.id == 1 {
            entered.lock().unwrap().send(()).unwrap();
            release_rx.lock().unwrap().recv().unwrap();
        }
    });
    let value = |id| Counted {
        id,
        drops: Arc::clone(&drops),
    };
    dispatcher.offer(value(1));
    entered_rx.recv_timeout(Duration::from_secs(5)).unwrap();
    dispatcher.offer(value(2));
    dispatcher.offer(value(3));
    dispatcher.begin_close(None);
    // Offered after the close: dropped by the offer itself.
    dispatcher.offer(value(4));
    assert_eq!(
        drops.load(Ordering::SeqCst),
        2,
        "values 2 and 4 are dropped"
    );
    release.send(()).unwrap();
    wait_until(|| dispatcher.is_closed());
    assert_eq!(*seen.lock().unwrap(), [1]);
    dispatcher.offer(value(5));
    assert_eq!(
        drops.load(Ordering::SeqCst),
        5,
        "every value is dropped once"
    );
}

#[test]
fn a_burst_of_offers_delivers_the_last() {
    let drops = Arc::new(AtomicUsize::new(0));
    let dispatcher = LatestValueDispatcher::new("test-dispatcher").unwrap();
    let (entered, entered_rx) = mpsc::channel();
    let (release, release_rx) = mpsc::channel::<()>();
    let (seen_tx, seen_rx) = mpsc::channel();
    let (entered, release_rx, seen_tx) = (
        Mutex::new(entered),
        Mutex::new(release_rx),
        Mutex::new(seen_tx),
    );
    dispatcher.add_listener(move |value: &Counted| {
        seen_tx.lock().unwrap().send(value.id).unwrap();
        if value.id == 1 {
            entered.lock().unwrap().send(()).unwrap();
            release_rx.lock().unwrap().recv().unwrap();
        }
    });
    let value = |id| Counted {
        id,
        drops: Arc::clone(&drops),
    };
    dispatcher.offer(value(1));
    entered_rx.recv_timeout(Duration::from_secs(5)).unwrap();
    for id in 2..=50 {
        dispatcher.offer(value(id));
    }
    assert_eq!(
        drops.load(Ordering::SeqCst),
        48,
        "each replaced value drops once"
    );
    release.send(()).unwrap();
    let wait = Duration::from_secs(5);
    assert_eq!(seen_rx.recv_timeout(wait).unwrap(), 1);
    assert_eq!(seen_rx.recv_timeout(wait).unwrap(), 50);
    wait_until(|| drops.load(Ordering::SeqCst) == 50);
    assert!(seen_rx.try_recv().is_err(), "nothing else is delivered");
}

#[test]
fn listeners_added_during_dispatch_see_the_next_value() {
    let dispatcher = Arc::new(LatestValueDispatcher::new("test-dispatcher").unwrap());
    let (late_tx, late_rx) = mpsc::channel();
    let late_tx = Arc::new(Mutex::new(late_tx));
    let weak = Arc::downgrade(&dispatcher);
    let (done, done_rx) = mpsc::channel();
    let done = Mutex::new(done);
    dispatcher.add_listener(move |value: &u32| {
        if *value == 1 {
            let sender = Arc::clone(&late_tx);
            weak.upgrade().unwrap().add_listener(move |value: &u32| {
                sender.lock().unwrap().send(*value).unwrap();
            });
        }
        done.lock().unwrap().send(*value).unwrap();
    });
    dispatcher.offer(1);
    assert_eq!(done_rx.recv_timeout(Duration::from_secs(5)).unwrap(), 1);
    assert!(
        late_rx.try_recv().is_err(),
        "the new listener missed value 1"
    );
    dispatcher.offer(2);
    assert_eq!(late_rx.recv_timeout(Duration::from_secs(5)).unwrap(), 2);
}

#[test]
fn a_removed_listener_is_gone_for_the_next_value_and_the_list_is_freed() {
    let dispatcher = LatestValueDispatcher::<u32>::new("test-dispatcher").unwrap();
    let (seen, entered_rx, release) = gated_recorder(&dispatcher);
    let token = Arc::new(());
    let held = Arc::clone(&token);
    let id = dispatcher.add_listener(move |_: &u32| {
        let _ = &held;
    });
    dispatcher.offer(1);
    entered_rx.recv_timeout(Duration::from_secs(5)).unwrap();
    assert!(dispatcher.remove_listener(id));
    release.send(()).unwrap();
    dispatcher.offer(2);
    wait_until(|| seen.lock().unwrap().len() == 2);
    assert_eq!(
        Arc::strong_count(&token),
        1,
        "the removed listener is dropped"
    );
}

#[test]
fn an_offer_takes_no_lock() {
    let dispatcher = LatestValueDispatcher::<u32>::new("test-dispatcher").unwrap();
    let _hot = HotScope::enter();
    dispatcher.offer(1);
    dispatcher.offer(2);
}

/// Counts the clones of a token that are alive.
fn live(token: &Arc<()>) -> usize {
    Arc::strong_count(token)
}

fn wait_for_release(token: &Arc<()>) {
    wait_until(|| live(token) == 1);
}

#[test]
fn a_listener_removed_while_idle_is_freed_at_once() {
    let dispatcher = LatestValueDispatcher::<u32>::new("test-dispatcher").unwrap();
    let token = Arc::new(());
    let held = Arc::clone(&token);
    let (done, done_rx) = mpsc::channel();
    let done = Mutex::new(done);
    let id = dispatcher.add_listener(move |_: &u32| {
        let _ = &held;
        done.lock().unwrap().send(()).unwrap();
    });
    dispatcher.offer(1);
    done_rx.recv_timeout(Duration::from_secs(5)).unwrap();
    assert!(dispatcher.remove_listener(id));
    wait_for_release(&token);
}

#[test]
fn a_listener_destructor_that_eats_the_park_token_does_not_stall_the_thread() {
    struct Gated {
        entered: Mutex<mpsc::Sender<()>>,
        release: Mutex<mpsc::Receiver<()>>,
    }
    impl Drop for Gated {
        fn drop(&mut self) {
            self.entered.lock().unwrap().send(()).unwrap();
            self.release.lock().unwrap().recv().unwrap();
        }
    }
    let dispatcher = LatestValueDispatcher::<u32>::new("test-dispatcher").unwrap();
    let (entered, entered_rx) = mpsc::channel();
    let (release, release_rx) = mpsc::channel();
    let gated = Gated {
        entered: Mutex::new(entered),
        release: Mutex::new(release_rx),
    };
    let (done, done_rx) = mpsc::channel();
    let done = Mutex::new(done);
    let a = dispatcher.add_listener(move |_: &u32| {
        let _ = &gated;
        done.lock().unwrap().send(()).unwrap();
    });
    let b = dispatcher.add_listener(|_: &u32| {});
    let token = Arc::new(());
    let held = Arc::clone(&token);
    dispatcher.add_listener(move |_: &u32| {
        let _ = &held;
    });
    dispatcher.offer(1);
    done_rx.recv_timeout(Duration::from_secs(5)).unwrap();
    assert!(dispatcher.remove_listener(a));
    // The thread frees A's closure now and blocks in its drop.
    entered_rx.recv_timeout(Duration::from_secs(5)).unwrap();
    dispatcher.begin_close(None);
    assert!(dispatcher.remove_listener(b));
    release.send(()).unwrap();
    wait_until(|| dispatcher.is_closed());
    assert_eq!(live(&token), 1);
}

#[test]
fn a_superseded_list_is_freed() {
    let dispatcher = LatestValueDispatcher::<u32>::new("test-dispatcher").unwrap();
    let first = Arc::new(());
    let held = Arc::clone(&first);
    let a = dispatcher.add_listener(move |_: &u32| {
        let _ = &held;
    });
    let second = Arc::new(());
    let held = Arc::clone(&second);
    let b = dispatcher.add_listener(move |_: &u32| {
        let _ = &held;
    });
    assert!(dispatcher.remove_listener(a));
    assert!(dispatcher.remove_listener(b));
    wait_for_release(&first);
    wait_for_release(&second);
}

#[test]
fn a_remove_racing_the_close_tail_leaves_nothing_behind() {
    struct Gated {
        entered: Mutex<mpsc::Sender<()>>,
        release: Mutex<mpsc::Receiver<()>>,
    }
    impl Drop for Gated {
        fn drop(&mut self) {
            self.entered.lock().unwrap().send(()).unwrap();
            let _ = self
                .release
                .lock()
                .unwrap()
                .recv_timeout(Duration::from_secs(5));
        }
    }
    let dispatcher = LatestValueDispatcher::<u32>::new("test-dispatcher").unwrap();
    let (seen, entered_rx, release_recorder) = gated_recorder(&dispatcher);
    let (dropping, dropping_rx) = mpsc::channel();
    let (release, release_rx) = mpsc::channel();
    let gated = Gated {
        entered: Mutex::new(dropping),
        release: Mutex::new(release_rx),
    };
    let a = dispatcher.add_listener(move |_: &u32| {
        let _ = &gated;
    });
    let b = dispatcher.add_listener(|_: &u32| {});
    let token = Arc::new(());
    let held = Arc::clone(&token);
    dispatcher.add_listener(move |_: &u32| {
        let _ = &held;
    });
    dispatcher.offer(1);
    entered_rx.recv_timeout(Duration::from_secs(5)).unwrap();
    // The thread's own list keeps A alive until the close tail drops it.
    assert!(dispatcher.remove_listener(a));
    dispatcher.begin_close(None);
    release_recorder.send(()).unwrap();
    dropping_rx.recv_timeout(Duration::from_secs(5)).unwrap();
    // The tail is dropping A: this removal publishes after the thread has begun to close.
    assert!(dispatcher.remove_listener(b));
    release.send(()).unwrap();
    wait_until(|| dispatcher.is_closed());
    assert_eq!(*seen.lock().unwrap(), [1]);
    assert_eq!(live(&token), 1, "the close released every listener");
}
