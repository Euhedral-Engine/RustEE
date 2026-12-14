use std::sync::Mutex;
use std::sync::atomic::AtomicUsize;

use euhedral_core::generics::{AbstractExecutor, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_graph::{QueueId, Timeline};

use super::*;

/// Test points between a producer's count and its offer, and after a call is counted made.
#[derive(Default)]
pub(super) struct Hooks {
    pub(super) after_count: Mutex<Option<Arc<dyn Fn() + Send + Sync>>>,
    pub(super) after_made: Mutex<Option<Arc<dyn Fn() + Send + Sync>>>,
}

impl Hooks {
    pub(super) fn run(slot: &Mutex<Option<Arc<dyn Fn() + Send + Sync>>>) {
        let hook = slot.lock().unwrap().clone();
        if let Some(hook) = hook {
            hook();
        }
    }
}

fn calls() -> Arc<DeferredCalls> {
    DeferredCalls::new(Bounds::default())
}

type Log = Arc<Mutex<Vec<u32>>>;
type Boxed = Box<dyn FnOnce() + Send>;

fn recorder() -> (Log, impl Fn(u32) -> Boxed) {
    let log = Arc::new(Mutex::new(Vec::new()));
    let l = log.clone();
    (log, move |n| {
        let l = l.clone();
        Box::new(move || l.lock().unwrap().push(n))
    })
}

fn wait_for(mut done: impl FnMut() -> bool) {
    let end = Instant::now() + Duration::from_secs(10);
    while !done() {
        assert!(Instant::now() < end, "timed out");
        std::thread::yield_now();
    }
}

#[test]
fn calls_are_made_in_the_order_they_were_queued_each_once() {
    let calls = calls();
    let d = calls.handle();
    let (log, call) = recorder();
    let tickets: Vec<Ticket> = (0..6)
        .map(|i| d.defer(Place::Device, 10, call(i)))
        .collect();
    assert_eq!(tickets.windows(2).filter(|w| w[0] < w[1]).count(), 5);
    assert_eq!(
        (calls.pending(), calls.pending_bytes(Place::Device)),
        (6, 60)
    );
    assert_eq!(calls.drain(), 6);
    assert_eq!(*log.lock().unwrap(), vec![0, 1, 2, 3, 4, 5]);
    assert_eq!(
        (calls.pending(), calls.pending_bytes(Place::Device)),
        (0, 0)
    );
    assert_eq!(calls.drain(), 0, "nothing is made twice");
}

#[test]
fn a_drain_in_progress_is_busy_not_empty_and_the_wait_ends_in_order() {
    let calls = calls();
    let d = calls.handle();
    let (log, call) = recorder();
    let started = Arc::new(AtomicBool::new(false));
    let release = Arc::new(AtomicBool::new(false));
    let (s, r, l) = (started.clone(), release.clone(), log.clone());
    d.defer(Place::Device, 0, move || {
        s.store(true, Ordering::Release);
        wait_for(|| r.load(Ordering::Acquire));
        l.lock().unwrap().push(0);
    });
    let b = d.defer(Place::Device, 0, call(1));
    std::thread::scope(|scope| {
        let first = scope.spawn({
            let calls = calls.clone();
            move || calls.drain()
        });
        wait_for(|| started.load(Ordering::Acquire));
        // The first call is running, the second waits behind it, and a third arrives meanwhile.
        let c = d.defer(Place::Device, 0, call(2));
        assert_eq!(calls.pending(), 3);
        assert_eq!(calls.drain(), 0, "busy: this thread made none");
        assert_eq!(calls.pending(), 3, "and says so");
        let waiter = scope.spawn({
            let calls = calls.clone();
            move || calls.run_through(c)
        });
        std::thread::yield_now();
        assert!(
            log.lock().unwrap().is_empty(),
            "nothing ran out of order meanwhile"
        );
        release.store(true, Ordering::Release);
        assert!(waiter.join().unwrap());
        assert_eq!(
            first.join().unwrap(),
            3,
            "the drain that held the calls made them all"
        );
        assert!(calls.run_through(b), "an earlier ticket is already reached");
    });
    assert_eq!(*log.lock().unwrap(), vec![0, 1, 2]);
    assert_eq!(calls.pending(), 0);
}

#[test]
fn a_panicking_call_loses_nothing_behind_it() {
    let calls = calls();
    let d = calls.handle();
    let (log, call) = recorder();
    d.defer(Place::Device, 0, call(0));
    d.defer(Place::Device, 0, || panic!("a call that fails"));
    d.defer(Place::Device, 0, call(1));
    assert_eq!(calls.drain(), 3);
    assert_eq!(*log.lock().unwrap(), vec![0, 1]);
    assert_eq!((calls.panicked(), calls.pending()), (1, 0));
}

#[test]
fn dropping_the_source_makes_the_calls_still_queued() {
    let calls = calls();
    let d = calls.handle();
    let (log, call) = recorder();
    d.defer(Place::Device, 0, call(0));
    d.defer(Place::Device, 0, call(1));
    drop(d);
    drop(calls);
    assert_eq!(*log.lock().unwrap(), vec![0, 1]);
}

#[test]
fn after_stop_a_deferral_makes_its_call_at_once() {
    let calls = calls();
    let d = calls.handle();
    let (log, call) = recorder();
    d.defer(Place::Device, 0, call(0));
    calls.stop();
    d.defer(Place::Device, 0, call(1));
    assert_eq!(
        *log.lock().unwrap(),
        vec![1],
        "made at once; the earlier one still waits"
    );
    assert_eq!(calls.drain(), 1);
    assert_eq!(*log.lock().unwrap(), vec![1, 0]);
}

#[test]
fn a_call_cannot_wait_for_itself() {
    let calls = calls();
    let d = calls.handle();
    let inner = calls.clone();
    let seen = Arc::new(Mutex::new(None));
    let s = seen.clone();
    let t = d.defer(Place::Device, 0, move || {
        let later = inner.handle().defer(Place::Device, 0, || {});
        *s.lock().unwrap() = Some((inner.run_through(later), inner.drain()));
    });
    assert!(calls.run_through(t));
    assert_eq!(*seen.lock().unwrap(), Some((false, 0)));
    assert_eq!(
        calls.pending(),
        0,
        "the call it queued was made by the same drain"
    );
}

#[test]
fn reclaim_makes_what_waits_and_says_whether_anything_did() {
    let calls = calls();
    let d = calls.handle();
    assert!(!d.reclaim(), "nothing queued");
    let (log, call) = recorder();
    d.defer(Place::Device, 0, call(7));
    assert!(d.reclaim());
    assert_eq!(*log.lock().unwrap(), vec![7]);
    assert!(!d.reclaim(), "and nothing waits now");
}

#[test]
fn many_threads_queue_and_every_call_is_made_once() {
    let calls = calls();
    let made = Arc::new(AtomicUsize::new(0));
    std::thread::scope(|scope| {
        for _ in 0..8 {
            let d = calls.handle();
            let made = made.clone();
            scope.spawn(move || {
                for _ in 0..200 {
                    let made = made.clone();
                    d.defer(Place::Device, 1, move || {
                        made.fetch_add(1, Ordering::Relaxed);
                    });
                }
            });
        }
    });
    assert_eq!(calls.pending(), 1600);
    calls.drain();
    assert_eq!(made.load(Ordering::Relaxed), 1600);
}

/// A receiver that keeps the frames pushed to it.
#[derive(Default)]
struct Frames(Mutex<Vec<FrameBox>>);

impl LatticeTerminal for Frames {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Frames {
    fn push(&self, frame: FrameBox) {
        self.0.lock().unwrap().push(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: euhedral_core::frames::Failure) {}
}

/// A queue whose issued and completed values the test sets.
#[derive(Debug)]
struct Lane {
    id: QueueId,
    issued: AtomicU64,
    completed: AtomicU64,
}

impl Timeline for Lane {
    fn id(&self) -> QueueId {
        self.id
    }

    fn completed(&self) -> u64 {
        self.completed.load(Ordering::Acquire)
    }

    fn issued(&self) -> u64 {
        self.issued.load(Ordering::Acquire)
    }

    fn name(&self) -> &str {
        "lane"
    }
}

fn run(frames: &Frames) -> usize {
    let taken: Vec<_> = frames.0.lock().unwrap().drain(..).collect();
    let n = taken.len();
    for frame in taken {
        DefaultExecutor::new().run(frame);
    }
    n
}

#[test]
fn a_frame_leaves_when_the_pool_is_idle_and_not_before_and_it_makes_the_calls() {
    let calls = DeferredCalls::new(Bounds::default());
    let frames = Arc::new(Frames::default());
    calls.clone().add_downstream(frames.clone());
    calls.request(u64::MAX);
    let lane = Arc::new(Lane {
        id: QueueId::next(),
        issued: 5.into(),
        completed: 4.into(),
    });
    let pool = Arc::new(LanePool::new(vec![lane.clone()]).unwrap());
    calls.attach_pool(&pool).unwrap();
    let (log, call) = recorder();
    let d = calls.handle();
    d.defer(Place::Device, 0, call(0));
    calls.request(1);
    assert_eq!(run(&frames), 0, "a lane has marked work in flight");
    lane.completed.store(5, Ordering::Release);
    calls.request(1);
    calls.request(1);
    assert_eq!(frames.0.lock().unwrap().len(), 1, "one frame at a time");
    d.defer(Place::Device, 0, call(1));
    calls.request(1);
    assert_eq!(run(&frames), 1);
    assert_eq!(
        *log.lock().unwrap(),
        vec![0, 1],
        "the frame made everything queued"
    );
    d.defer(Place::Device, 0, call(2));
    calls.request(1);
    assert_eq!(
        run(&frames),
        1,
        "the frame that finished let the next one leave"
    );
    assert_eq!(*log.lock().unwrap(), vec![0, 1, 2]);
}

#[test]
fn defer_and_drain_soon_from_another_thread_push_nothing_until_a_request() {
    let calls = DeferredCalls::new(Bounds::default());
    let frames = Arc::new(Frames::default());
    calls.clone().add_downstream(frames.clone());
    // The lattice asked for frames; the pool has nothing in flight.
    calls.request(u64::MAX);
    let pool = Arc::new(
        LanePool::new(vec![Arc::new(Lane {
            id: QueueId::next(),
            issued: 1.into(),
            completed: 1.into(),
        })])
        .unwrap(),
    );
    calls.attach_pool(&pool).unwrap();
    std::thread::scope(|scope| {
        scope.spawn(|| {
            let d = calls.handle();
            d.defer(Place::Device, 0, || {});
            d.drain_soon();
        });
    });
    assert_eq!(calls.pending(), 1);
    assert_eq!(
        frames.0.lock().unwrap().len(),
        0,
        "a producer's thread pushed the frame"
    );
    calls.request(1);
    assert_eq!(frames.0.lock().unwrap().len(), 1, "the next request pushes");
    assert_eq!(run(&frames), 1);
    assert_eq!(calls.pending(), 0);
}

#[test]
fn a_pull_pushes_nothing_even_when_a_frame_is_due() {
    let calls = DeferredCalls::new(Bounds::default());
    let frames = Arc::new(Frames::default());
    calls.clone().add_downstream(frames.clone());
    let pool = Arc::new(
        LanePool::new(vec![Arc::new(Lane {
            id: QueueId::next(),
            issued: 1.into(),
            completed: 1.into(),
        })])
        .unwrap(),
    );
    calls.attach_pool(&pool).unwrap();
    calls.request(1);
    calls.handle().defer(Place::Device, 0, || {});
    assert_eq!(
        calls.pull(&mut |_| panic!("hands out nothing"), &mut |_| false, 8),
        0
    );
    assert_eq!(frames.0.lock().unwrap().len(), 0, "a pull pushes nothing");
    calls.request(1);
    assert_eq!(frames.0.lock().unwrap().len(), 1, "the next request does");
}

#[test]
fn a_bound_forces_a_frame_while_lanes_are_busy() {
    let calls = DeferredCalls::new(Bounds {
        max_bytes: 100,
        max_age: Duration::from_millis(50),
    });
    let frames = Arc::new(Frames::default());
    calls.clone().add_downstream(frames.clone());
    calls.request(u64::MAX);
    let busy = Arc::new(Lane {
        id: QueueId::next(),
        issued: 2.into(),
        completed: 0.into(),
    });
    let pool = Arc::new(LanePool::new(vec![busy]).unwrap());
    calls.attach_pool(&pool).unwrap();
    let d = calls.handle();
    d.defer(Place::Device, 60, || {});
    calls.request(1);
    assert_eq!(run(&frames), 0, "under both bounds");
    d.defer(Place::Device, 60, || {});
    calls.request(1);
    assert_eq!(run(&frames), 1, "the bytes bound");
    assert_eq!(calls.pending(), 0);
    d.defer(Place::Device, 1, || {});
    wait_for(|| {
        calls.request(1);
        !frames.0.lock().unwrap().is_empty()
    });
    assert_eq!(run(&frames), 1, "the age bound");
}

#[test]
fn no_frame_leaves_without_a_downstream_or_demand_and_a_dropped_frame_lets_the_next_leave() {
    let calls = DeferredCalls::new(Bounds {
        max_bytes: 1,
        ..Bounds::default()
    });
    calls.handle().defer(Place::Device, 5, || {});
    let frames = Arc::new(Frames::default());
    calls.clone().add_downstream(frames.clone());
    assert_eq!(frames.0.lock().unwrap().len(), 0, "no demand yet");
    calls.request(1);
    assert_eq!(frames.0.lock().unwrap().len(), 1);
    // The frame is dropped unrun (a killed frame): the queue still has its call and the demand is spent.
    frames.0.lock().unwrap().clear();
    calls.request(1);
    assert_eq!(
        frames.0.lock().unwrap().len(),
        1,
        "a dropped frame does not hold the slot"
    );
    assert_eq!(run(&frames), 1);
    assert_eq!(calls.pending(), 0);
    assert_eq!(
        calls.pull(&mut |_| {}, &mut |_| false, 10),
        0,
        "nothing leaves by pull"
    );
}

/// Sets a hook (a test point inside the source).
fn hook(slot: &Mutex<Option<Arc<dyn Fn() + Send + Sync>>>, f: impl Fn() + Send + Sync + 'static) {
    *slot.lock().unwrap() = Some(Arc::new(f));
}

/// Producers count their call before they claim a place, so ticket order is not queue order: a producer that has counted and
/// not yet offered lets a later call take ticket 2 and be published first, and a drain then makes it and stops at the
/// empty queue. A thread that waits for ticket 2 must not return then (the count says two calls were due), and `pending`
/// must not say nothing waits while one call is on its way in.
#[test]
fn run_through_never_returns_before_the_tickets_call_was_made() {
    let calls = calls();
    let first_counted = Arc::new(AtomicBool::new(false));
    let release_producer = Arc::new(AtomicBool::new(false));
    // The first producer stops between its count and its offer.
    let me = std::thread::current().id();
    {
        let (counted, release) = (first_counted.clone(), release_producer.clone());
        hook(&calls.hooks.after_count, move || {
            if std::thread::current().id() != me && !counted.swap(true, Ordering::AcqRel) {
                wait_for(|| release.load(Ordering::Acquire));
            }
        });
    }
    let first_ran = Arc::new(AtomicBool::new(false));
    let second_ran = Arc::new(AtomicBool::new(false));
    std::thread::scope(|scope| {
        let producer = {
            let (d, ran) = (calls.handle(), first_ran.clone());
            scope.spawn(move || {
                d.defer(Place::Device, 0, move || ran.store(true, Ordering::Release))
            })
        };
        wait_for(|| first_counted.load(Ordering::Acquire));
        // The second call is published behind nothing: the first is counted and not in the queue.
        let d = calls.handle();
        let ran = second_ran.clone();
        let ticket = d.defer(Place::Device, 0, move || ran.store(true, Ordering::Release));
        assert_eq!(ticket, Ticket(2));
        assert_eq!(calls.pending(), 2, "a call on its way in is waiting");
        // A drain makes the second call and finds the queue empty.
        assert_eq!(calls.drain(), 1);
        assert!(second_ran.load(Ordering::Acquire));
        assert_eq!(calls.pending(), 1, "the first call is still due");
        let started = Arc::new(AtomicBool::new(false));
        let returned = Arc::new(AtomicBool::new(false));
        let waiter = {
            let (d, started, returned) = (calls.handle(), started.clone(), returned.clone());
            scope.spawn(move || {
                started.store(true, Ordering::Release);
                let made = d.run_through(ticket);
                returned.store(true, Ordering::Release);
                made
            })
        };
        wait_for(|| started.load(Ordering::Acquire));
        for _ in 0..1000 {
            std::thread::yield_now();
        }
        assert!(
            !returned.load(Ordering::Acquire),
            "run_through returned while a counted call was not yet in the queue"
        );
        release_producer.store(true, Ordering::Release);
        assert!(waiter.join().unwrap());
        assert!(
            first_ran.load(Ordering::Acquire),
            "run_through returned before the call counted ahead of it was made"
        );
        producer.join().unwrap();
    });
    assert_eq!(calls.pending(), 0);
}

/// The same property under load: four producers each wait for their own call through a ticket while a drainer runs.
#[test]
fn run_through_under_contention_never_returns_early() {
    let calls = DeferredCalls::new(Bounds {
        max_bytes: u64::MAX,
        max_age: Duration::from_secs(3600),
    });
    let stop = Arc::new(AtomicBool::new(false));
    let early = Arc::new(AtomicUsize::new(0));
    let done = Arc::new(AtomicUsize::new(0));
    const EACH: usize = 5_000;
    std::thread::scope(|scope| {
        {
            let (calls, stop) = (calls.clone(), stop.clone());
            scope.spawn(move || {
                while !stop.load(Ordering::Relaxed) {
                    calls.drain();
                    std::hint::spin_loop();
                }
            });
        }
        for _ in 0..4 {
            let (d, early, done) = (calls.handle(), early.clone(), done.clone());
            scope.spawn(move || {
                for _ in 0..EACH {
                    let ran = Arc::new(AtomicBool::new(false));
                    let r = ran.clone();
                    let t = d.defer(Place::Device, 0, move || r.store(true, Ordering::Release));
                    assert!(d.run_through(t));
                    if !ran.load(Ordering::Acquire) {
                        early.fetch_add(1, Ordering::Relaxed);
                    }
                }
                done.fetch_add(1, Ordering::Relaxed);
            });
        }
        wait_for(|| done.load(Ordering::Relaxed) == 4);
        stop.store(true, Ordering::Relaxed);
    });
    assert_eq!(early.load(Ordering::Relaxed), 0);
}

/// A queued call owns what the device owns, and the device holds the deferral: the device holds it weakly, so the owner
/// letting go drops the source, which makes the call.
#[test]
fn a_call_that_owns_the_holder_of_the_deferral_does_not_keep_the_source_alive() {
    struct Dev {
        deferral: OnceLock<WeakDeferral>,
    }
    let ran = Arc::new(AtomicU64::new(0));
    let weak: Weak<DeferredCalls>;
    let device;
    {
        let calls = calls();
        weak = Arc::downgrade(&calls);
        device = Arc::new(Dev {
            deferral: OnceLock::new(),
        });
        let _ = device.deferral.set(calls.handle().downgrade());
        let (d2, r) = (device.clone(), ran.clone());
        device
            .deferral
            .get()
            .unwrap()
            .upgrade()
            .unwrap()
            .defer(Place::Device, 0, move || {
                let _owns = &d2;
                r.fetch_add(1, Ordering::SeqCst);
            });
        assert_eq!(ran.load(Ordering::SeqCst), 0, "queued");
        // The owner lets go of the source (the device is still alive: the call holds it).
    }
    assert_eq!(
        ran.load(Ordering::SeqCst),
        1,
        "the source's drop made the call"
    );
    assert!(weak.upgrade().is_none(), "and the source is gone");
    assert!(
        device.deferral.get().unwrap().upgrade().is_none(),
        "so the device defers nothing more"
    );
}

#[test]
fn a_stopped_or_completed_source_cannot_drain_and_says_so() {
    let calls = calls();
    let frames = Arc::new(Frames::default());
    calls.clone().add_downstream(frames.clone());
    let d = calls.handle();
    assert!(d.can_drain());
    calls.complete();
    assert!(
        !d.can_drain(),
        "the downstream completed: no frame will leave"
    );
    let calls = self::calls();
    assert!(calls.handle().can_drain());
    calls.stop();
    assert!(!calls.handle().can_drain());
}

#[test]
fn a_pool_that_is_gone_is_never_idle() {
    let calls = DeferredCalls::new(Bounds::default());
    let frames = Arc::new(Frames::default());
    calls.clone().add_downstream(frames.clone());
    calls.request(u64::MAX);
    let pool = Arc::new(
        LanePool::new(vec![Arc::new(Lane {
            id: QueueId::next(),
            issued: 0.into(),
            completed: 0.into(),
        })])
        .unwrap(),
    );
    calls.attach_pool(&pool).unwrap();
    assert_eq!(calls.attach_pool(&pool), Err(PoolAttached));
    calls.handle().defer(Place::Device, 0, || {});
    calls.request(1);
    assert_eq!(frames.0.lock().unwrap().len(), 1, "idle: a frame leaves");
    frames.0.lock().unwrap().clear();
    drop(pool);
    calls.request(1);
    assert_eq!(
        frames.0.lock().unwrap().len(),
        0,
        "the pool is gone: not idle"
    );
}

#[test]
fn drain_soon_pushes_a_frame_while_the_lanes_are_busy_and_the_frame_clears_the_request() {
    let calls = DeferredCalls::new(Bounds::default());
    let frames = Arc::new(Frames::default());
    calls.clone().add_downstream(frames.clone());
    calls.request(u64::MAX);
    let pool = Arc::new(
        LanePool::new(vec![Arc::new(Lane {
            id: QueueId::next(),
            issued: 2.into(),
            completed: 0.into(),
        })])
        .unwrap(),
    );
    calls.attach_pool(&pool).unwrap();
    let d = calls.handle();
    d.defer(Place::Device, 5, || {});
    assert_eq!(frames.0.lock().unwrap().len(), 0, "busy, under the bounds");
    d.drain_soon();
    calls.request(1);
    assert_eq!(frames.0.lock().unwrap().len(), 1);
    assert_eq!(run(&frames), 1);
    assert_eq!(calls.pending(), 0);
    d.defer(Place::Device, 5, || {});
    calls.request(1);
    assert_eq!(frames.0.lock().unwrap().len(), 0, "the request was spent");
}

#[test]
fn only_device_bytes_force_a_drain_and_count_toward_the_bound() {
    let calls = DeferredCalls::new(Bounds {
        max_bytes: 100,
        max_age: Duration::from_secs(3600),
    });
    let frames = Arc::new(Frames::default());
    calls.clone().add_downstream(frames.clone());
    calls.request(u64::MAX);
    let pool = Arc::new(
        LanePool::new(vec![Arc::new(Lane {
            id: QueueId::next(),
            issued: 2.into(),
            completed: 0.into(),
        })])
        .unwrap(),
    );
    calls.attach_pool(&pool).unwrap();
    let d = calls.handle();
    d.defer(Place::Host, 1000, || {});
    d.defer(Place::Host, 1000, || {});
    calls.request(1);
    assert_eq!(
        frames.0.lock().unwrap().len(),
        0,
        "host bytes force nothing"
    );
    assert_eq!(
        (d.pending_bytes(Place::Host), d.pending_bytes(Place::Device)),
        (2000, 0)
    );
    d.defer(Place::Device, 100, || {});
    calls.request(1);
    assert_eq!(
        frames.0.lock().unwrap().len(),
        1,
        "device bytes reach the bound"
    );
    assert_eq!(run(&frames), 1);
    assert_eq!(
        (d.pending_bytes(Place::Host), d.pending_bytes(Place::Device)),
        (0, 0)
    );
}

#[test]
fn the_age_of_the_queue_starts_again_after_a_drain() {
    let calls = DeferredCalls::new(Bounds {
        max_bytes: u64::MAX,
        max_age: Duration::from_millis(60),
    });
    let frames = Arc::new(Frames::default());
    calls.clone().add_downstream(frames.clone());
    calls.request(u64::MAX);
    let pool = Arc::new(
        LanePool::new(vec![Arc::new(Lane {
            id: QueueId::next(),
            issued: 2.into(),
            completed: 0.into(),
        })])
        .unwrap(),
    );
    calls.attach_pool(&pool).unwrap();
    let d = calls.handle();
    d.defer(Place::Device, 0, || {});
    wait_for(|| {
        calls.request(1);
        !frames.0.lock().unwrap().is_empty()
    });
    assert_eq!(run(&frames), 1);
    // A new call is young: the old call's age is not charged to it.
    d.defer(Place::Device, 0, || {});
    calls.request(1);
    assert_eq!(frames.0.lock().unwrap().len(), 0);
}
