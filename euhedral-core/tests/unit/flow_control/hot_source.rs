use super::*;
use crate::flow_control::testing::{
    Fate, Fates, LifecycleCounts, LifecycleFrame, TestReceiver, Tracked, frame,
};
use crate::frames::{FrameError, FrameHeader};
use crate::generics::{AbstractExecutor, LatticeTerminal};
use crate::impls::DefaultExecutor;
use std::panic::AssertUnwindSafe;
use std::sync::atomic::{AtomicBool, AtomicUsize};
use std::sync::{Barrier, Mutex, Weak};
use std::thread;
use std::time::{Duration, Instant};

fn attached() -> (Arc<LatticeHotSource>, Arc<TestReceiver>) {
    let source = Arc::new(LatticeHotSource::new());
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());
    (source, receiver)
}

#[test]
fn pushes_accepted_frames_to_the_downstream() {
    let (source, receiver) = attached();
    source.accept(frame(1));
    source.accept(frame(2));
    assert_eq!(receiver.received(), [1, 2]);
}

#[test]
fn attaching_tells_the_downstream_about_the_source() {
    let (source, receiver) = attached();
    let upstream = receiver.upstream.lock().unwrap().clone().unwrap();
    let source: Arc<dyn LatticeSource> = source;
    assert!(Arc::ptr_eq(&upstream, &source));
}

#[test]
fn hooks_run_around_each_push() {
    let log = Arc::new(Mutex::new(Vec::new()));
    let (before, after) = (log.clone(), log.clone());
    let source = Arc::new(
        LatticeHotSource::new()
            .before_each(move |frame| {
                before
                    .lock()
                    .unwrap()
                    .push(format!("before {}", frame.header().id_hash()))
            })
            .after_each(move || after.lock().unwrap().push("after".to_string())),
    );
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());

    source.accept(frame(5));
    assert_eq!(*log.lock().unwrap(), ["before 5", "after"]);
    assert_eq!(receiver.received(), [5]);
}

/// Counts its pushes, and the pushes at which the before-hook led the after-hook by one.
struct Leading {
    before: Arc<AtomicUsize>,
    after: Arc<AtomicUsize>,
    pushes: AtomicUsize,
    led: AtomicUsize,
}

impl LatticeTerminal for Leading {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Leading {
    fn push(&self, _frame: FrameBox) {
        self.pushes.fetch_add(1, Ordering::SeqCst);
        if self.before.load(Ordering::SeqCst) == self.after.load(Ordering::SeqCst) + 1 {
            self.led.fetch_add(1, Ordering::SeqCst);
        }
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

#[test]
fn hooks_run_around_each_push_from_one_pusher() {
    const ROUNDS: usize = if cfg!(miri) { 20 } else { 1000 };
    let before = Arc::new(AtomicUsize::new(0));
    let after = Arc::new(AtomicUsize::new(0));
    let source = Arc::new(
        LatticeHotSource::new()
            .before_each({
                let before = before.clone();
                move |_| {
                    before.fetch_add(1, Ordering::SeqCst);
                }
            })
            .after_each({
                let after = after.clone();
                move || {
                    after.fetch_add(1, Ordering::SeqCst);
                }
            }),
    );
    let receiver = Arc::new(Leading {
        before: before.clone(),
        after: after.clone(),
        pushes: AtomicUsize::new(0),
        led: AtomicUsize::new(0),
    });
    source.clone().add_downstream(receiver.clone());

    for round in 1..=ROUNDS {
        source.accept(frame(round as u64));
        assert_eq!(before.load(Ordering::SeqCst), round);
        assert_eq!(after.load(Ordering::SeqCst), round);
    }
    assert_eq!(receiver.pushes.load(Ordering::SeqCst), ROUNDS);
    assert_eq!(receiver.led.load(Ordering::SeqCst), ROUNDS);
}

#[test]
fn a_frame_without_a_downstream_is_dropped_plainly() {
    let source = LatticeHotSource::new().before_each(|_| panic!("nothing is pushed"));
    let counts = Arc::new(LifecycleCounts::default());
    source.accept(LifecycleFrame::new(3, &counts));
    source.accept(LifecycleFrame::killed(4, &counts));
    counts.assert_plainly_dropped(2);
}

#[test]
fn completing_detaches_and_notifies_the_downstream_once() {
    let (source, receiver) = attached();
    source.complete();
    assert!(source.is_complete());
    assert!(receiver.is_completed());

    receiver
        .completed
        .store(false, std::sync::atomic::Ordering::Release);
    source.complete();
    assert!(!receiver.is_completed());

    let counts = Arc::new(LifecycleCounts::default());
    source.accept(LifecycleFrame::new(4, &counts));
    assert!(receiver.received().is_empty());
    counts.assert_plainly_dropped(1);
}

#[test]
fn completing_without_a_downstream_is_quiet() {
    let source = LatticeHotSource::new();
    source.complete();
    assert!(source.is_complete());
}

#[test]
fn rejects_a_second_downstream() {
    let (source, first) = attached();
    let second = TestReceiver::new();
    source.clone().add_downstream(second.clone());

    assert_eq!(second.errors(), ["the source already has a downstream"]);
    assert!(second.upstream.lock().unwrap().is_none());
    source.accept(frame(1));
    assert_eq!(first.received(), [1]);
    assert!(second.received().is_empty());
}

#[test]
fn a_complete_source_refuses_a_new_downstream_and_stays_complete() {
    let (source, first) = attached();
    let fired = Arc::new(AtomicUsize::new(0));
    let count = fired.clone();
    assert!(
        source
            .on_complete(Box::new(move || {
                count.fetch_add(1, Ordering::SeqCst);
            }))
            .is_ok()
    );
    source.complete();

    let late = TestReceiver::new();
    source.clone().add_downstream(late.clone());
    assert_eq!(late.errors(), ["the source is complete"]);
    assert!(late.upstream.lock().unwrap().is_none(), "left untouched");
    assert!(source.is_complete());
    source.accept(frame(9));
    assert!(late.received().is_empty());
    assert!(first.received().is_empty());
    assert_eq!(fired.load(Ordering::SeqCst), 1, "exactly once");
}

#[test]
fn has_nothing_to_pull_and_ignores_demand() {
    let (source, receiver) = attached();
    source.request(u64::MAX);
    let pulled = source.pull(&mut |_| panic!("nothing to pull"), &mut |_| false, 10);
    assert_eq!(pulled, 0);
    assert!(receiver.received().is_empty());
}

/// How many frames were executed/finished, failed, and dropped.
#[derive(Default)]
struct Outcomes {
    finished: AtomicUsize,
    failed: AtomicUsize,
    dropped: AtomicUsize,
}

impl Outcomes {
    fn dropped(&self) -> usize {
        self.dropped.load(Ordering::SeqCst)
    }

    fn plainly_dropped(&self) -> usize {
        self.dropped.load(Ordering::SeqCst)
            - self.finished.load(Ordering::SeqCst)
            - self.failed.load(Ordering::SeqCst)
    }
}

/// A frame that reports how it was finished or dropped.
struct Counted {
    outcomes: Arc<Outcomes>,
}

impl Counted {
    #[allow(
        clippy::new_ret_no_self,
        reason = "test fixture constructs a type-erased FrameBox directly"
    )]
    fn new(id: u64, outcomes: &Arc<Outcomes>) -> FrameBox {
        FrameBox::new(
            FrameHeader::new(id),
            Self {
                outcomes: outcomes.clone(),
            },
        )
    }
}

impl crate::frames::Frame for Counted {
    fn do_finally(frame: crate::frames::TypedFrame<Self>) {
        frame.outcomes.finished.fetch_add(1, Ordering::SeqCst);
    }

    fn do_finally_with_error(frame: crate::frames::TypedFrame<Self>, _error: FrameError) {
        frame.outcomes.failed.fetch_add(1, Ordering::SeqCst);
    }
}

impl Drop for Counted {
    fn drop(&mut self) {
        self.outcomes.dropped.fetch_add(1, Ordering::SeqCst);
    }
}

/// Counts what it is told, and runs the frames it is pushed through [`DefaultExecutor`]. It holds
/// no reference to its source.
#[derive(Default)]
struct Tally {
    pushes: AtomicUsize,
    completes: AtomicUsize,
    errors: AtomicUsize,
    upstreams: AtomicUsize,
}

impl LatticeTerminal for Tally {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {
        self.upstreams.fetch_add(1, Ordering::SeqCst);
    }
}

impl LatticeReceiver for Tally {
    fn push(&self, frame: FrameBox) {
        self.pushes.fetch_add(1, Ordering::SeqCst);
        DefaultExecutor::new().run(frame);
    }

    fn on_complete(&self) {
        self.completes.fetch_add(1, Ordering::SeqCst);
    }

    fn on_error(&self, _error: Failure) {
        self.errors.fetch_add(1, Ordering::SeqCst);
    }
}

const FRAMES: u64 = if cfg!(miri) { 200 } else { 100_000 };
const CYCLES: usize = if cfg!(miri) { 6 } else { 100 };

/// Frame at which the gated receiver holds its push open until the source has completed.
const HELD_AT: u64 = FRAMES / 4;

/// A tally whose push number `HELD_AT` stays inside the receiver until `completed` is set.
struct Gated {
    tally: Tally,
    held: AtomicBool,
    completed: AtomicBool,
}

impl LatticeTerminal for Gated {
    fn add_upstream(&self, upstream: Arc<dyn LatticeSource>) {
        self.tally.add_upstream(upstream);
    }
}

impl LatticeReceiver for Gated {
    fn push(&self, frame: FrameBox) {
        if self.tally.pushes.load(Ordering::SeqCst) as u64 == HELD_AT {
            self.held.store(true, Ordering::SeqCst);
            let deadline = Instant::now() + Duration::from_secs(30);
            while !self.completed.load(Ordering::SeqCst) {
                assert!(
                    Instant::now() < deadline,
                    "the source never completed while a push held its receiver"
                );
                thread::yield_now();
            }
        }
        self.tally.push(frame);
    }

    fn on_complete(&self) {
        self.tally.on_complete();
    }

    fn on_error(&self, error: Failure) {
        self.tally.on_error(error);
    }
}

#[test]
fn complete_while_accepting_never_frees_the_receiver_in_use() {
    let source = Arc::new(LatticeHotSource::new());
    let outcomes = Arc::new(Outcomes::default());
    let first = Arc::new(Gated {
        tally: Tally::default(),
        held: AtomicBool::new(false),
        completed: AtomicBool::new(false),
    });
    source.clone().add_downstream(first.clone());
    let kept = Arc::downgrade(&first);
    let late = Arc::new(Tally::default());

    thread::scope(|scope| {
        let pusher = scope.spawn(|| {
            for id in 0..FRAMES {
                source.accept(Counted::new(id, &outcomes));
            }
        });
        // The pusher is inside the first receiver's push when the source completes.
        let deadline = Instant::now() + Duration::from_secs(30);
        while !first.held.load(Ordering::SeqCst) {
            assert!(
                !pusher.is_finished(),
                "the pusher ended before it reached the held frame"
            );
            assert!(
                Instant::now() < deadline,
                "the pusher never reached the held frame"
            );
            thread::yield_now();
        }
        source.complete();
        source.clone().add_downstream(late.clone());
        first.completed.store(true, Ordering::SeqCst);
        pusher.join().unwrap();
    });
    drop(first);

    // Frames 0..=HELD_AT reached the receiver; every later one was dropped plainly.
    assert_eq!(outcomes.dropped(), FRAMES as usize);
    assert_eq!(
        outcomes.finished.load(Ordering::SeqCst),
        HELD_AT as usize + 1
    );
    assert_eq!(outcomes.failed.load(Ordering::SeqCst), 0);
    assert_eq!(outcomes.plainly_dropped(), (FRAMES - HELD_AT - 1) as usize);
    let first = kept.upgrade().unwrap();
    let tally = &first.tally;
    assert_eq!(tally.pushes.load(Ordering::SeqCst), HELD_AT as usize + 1);
    assert_eq!(tally.completes.load(Ordering::SeqCst), 1);
    assert_eq!(tally.upstreams.load(Ordering::SeqCst), 1);
    assert_eq!(tally.errors.load(Ordering::SeqCst), 0);
    assert_eq!(late.errors.load(Ordering::SeqCst), 1);
    assert_eq!(late.upstreams.load(Ordering::SeqCst), 0);
}

#[test]
fn complete_tells_the_old_receiver_on_complete_once() {
    const COMPLETERS: usize = if cfg!(miri) { 2 } else { 4 };
    let rounds = if cfg!(miri) { 4 } else { 500 };
    for _ in 0..rounds {
        let source = Arc::new(LatticeHotSource::new());
        let receiver = Arc::new(Tally::default());
        source.clone().add_downstream(receiver.clone());
        let barrier = Barrier::new(COMPLETERS);
        thread::scope(|scope| {
            for _ in 0..COMPLETERS {
                scope.spawn(|| {
                    barrier.wait();
                    source.complete();
                });
            }
        });
        assert_eq!(receiver.completes.load(Ordering::SeqCst), 1);
        assert!(source.is_complete());
    }
}

#[test]
fn racing_attaches_install_one_receiver_and_refuse_the_rest() {
    const ATTACHERS: usize = if cfg!(miri) { 3 } else { 8 };
    let rounds = if cfg!(miri) { 3 } else { 200 };
    for _ in 0..rounds {
        let source = Arc::new(LatticeHotSource::new());
        let receivers: Vec<Arc<Tally>> =
            (0..ATTACHERS).map(|_| Arc::new(Tally::default())).collect();
        let barrier = Barrier::new(ATTACHERS);
        thread::scope(|scope| {
            for receiver in &receivers {
                let (source, barrier) = (&source, &barrier);
                scope.spawn(move || {
                    barrier.wait();
                    source.clone().add_downstream(receiver.clone());
                });
            }
        });
        let attached: Vec<_> = receivers
            .iter()
            .filter(|receiver| receiver.upstreams.load(Ordering::SeqCst) == 1)
            .collect();
        assert_eq!(attached.len(), 1);
        let refused: usize = receivers
            .iter()
            .map(|receiver| receiver.errors.load(Ordering::SeqCst))
            .sum();
        assert_eq!(refused, ATTACHERS - 1);

        let outcomes = Arc::new(Outcomes::default());
        source.accept(Counted::new(1, &outcomes));
        assert_eq!(attached[0].pushes.load(Ordering::SeqCst), 1);
    }
}

#[test]
fn attaching_and_completing_from_many_threads_leaves_every_receiver_told_at_most_once() {
    const LIFECYCLE_THREADS: usize = 3;
    let source = Arc::new(LatticeHotSource::new());
    let outcomes = Arc::new(Outcomes::default());
    let attempts = Mutex::new(Vec::new());
    thread::scope(|scope| {
        let pusher = scope.spawn(|| {
            for id in 0..FRAMES {
                source.accept(Counted::new(id, &outcomes));
            }
        });
        for _ in 0..LIFECYCLE_THREADS {
            scope.spawn(|| {
                let mut mine = Vec::new();
                for step in 0..CYCLES * 2 {
                    if step % 2 == 0 {
                        source.complete();
                    } else {
                        let receiver = Arc::new(Tally::default());
                        mine.push(receiver.clone());
                        source.clone().add_downstream(receiver);
                    }
                }
                attempts.lock().unwrap().extend(mine);
            });
        }
        pusher.join().unwrap();
    });
    assert_eq!(outcomes.dropped(), FRAMES as usize);
    assert_eq!(outcomes.failed.load(Ordering::SeqCst), 0);
    let attempts = attempts.into_inner().unwrap();
    let delivered: usize = attempts
        .iter()
        .map(|tally| tally.pushes.load(Ordering::SeqCst))
        .sum();
    assert_eq!(delivered, outcomes.finished.load(Ordering::SeqCst));
    for tally in &attempts {
        // Told of its attach or of its refusal, never both; told of the end at most once.
        let attached = tally.upstreams.load(Ordering::SeqCst);
        let refused = tally.errors.load(Ordering::SeqCst);
        assert_eq!(attached + refused, 1);
        assert!(tally.completes.load(Ordering::SeqCst) <= 1);
        if refused == 1 {
            assert_eq!(tally.pushes.load(Ordering::SeqCst), 0);
            assert_eq!(tally.completes.load(Ordering::SeqCst), 0);
        }
    }
}

#[test]
fn dropping_the_source_drops_every_receiver_it_kept() {
    // One receiver attached and not completed, one refused.
    let live = Arc::new(LatticeHotSource::new());
    let attached = Arc::new(Tally::default());
    let kept = Arc::downgrade(&attached);
    live.clone().add_downstream(attached);
    let refused = Arc::new(Tally::default());
    live.clone().add_downstream(refused.clone());
    assert_eq!(refused.errors.load(Ordering::SeqCst), 1);
    assert!(kept.upgrade().is_some());
    drop(live);
    assert!(kept.upgrade().is_none());
    assert_eq!(Arc::strong_count(&refused), 1);

    // One completed, one refused.
    let done = Arc::new(LatticeHotSource::new());
    let completed = Arc::new(Tally::default());
    let kept = Arc::downgrade(&completed);
    done.clone().add_downstream(completed);
    done.complete();
    let refused = Arc::new(Tally::default());
    done.clone().add_downstream(refused.clone());
    assert_eq!(refused.errors.load(Ordering::SeqCst), 1);
    assert!(kept.upgrade().is_some());
    drop(done);
    assert!(kept.upgrade().is_none());
    assert_eq!(Arc::strong_count(&refused), 1);
}

#[test]
fn a_source_completed_by_its_before_hook_drops_the_frame_and_runs_the_after_hook() {
    let after = Arc::new(AtomicUsize::new(0));
    let source = Arc::new_cyclic(|this: &Weak<LatticeHotSource>| {
        let this = this.clone();
        LatticeHotSource::new()
            .before_each(move |_| this.upgrade().unwrap().complete())
            .after_each({
                let after = after.clone();
                move || {
                    after.fetch_add(1, Ordering::SeqCst);
                }
            })
    });
    let receiver = Arc::new(Tally::default());
    source.clone().add_downstream(receiver.clone());
    let outcomes = Arc::new(Outcomes::default());
    source.accept(Counted::new(1, &outcomes));
    assert_eq!(outcomes.dropped(), 1);
    assert_eq!(outcomes.finished.load(Ordering::SeqCst), 0);
    assert_eq!(outcomes.failed.load(Ordering::SeqCst), 0);
    assert_eq!(receiver.pushes.load(Ordering::SeqCst), 0);
    assert_eq!(receiver.completes.load(Ordering::SeqCst), 1);
    assert_eq!(after.load(Ordering::SeqCst), 1);
}

#[test]
fn attach_racing_complete_tells_every_receiver_exactly_once() {
    const ATTACHERS: usize = 2;
    let rounds = if cfg!(miri) { 4 } else { 20_000 };
    for round in 0..rounds {
        let source = Arc::new(LatticeHotSource::new());
        // Half of the rounds start with a receiver already attached.
        let first = (round % 2 == 0).then(|| {
            let first = Arc::new(Tally::default());
            source.clone().add_downstream(first.clone());
            first
        });
        let attached: Vec<Arc<Tally>> =
            (0..ATTACHERS).map(|_| Arc::new(Tally::default())).collect();
        let barrier = Barrier::new(ATTACHERS + 1);
        thread::scope(|scope| {
            scope.spawn(|| {
                barrier.wait();
                source.complete();
            });
            for receiver in &attached {
                let (source, barrier) = (&source, &barrier);
                scope.spawn(move || {
                    barrier.wait();
                    source.clone().add_downstream(receiver.clone());
                });
            }
        });

        let all: Vec<&Arc<Tally>> = first.iter().chain(attached.iter()).collect();
        let live = |tally: &&Arc<Tally>| tally.errors.load(Ordering::SeqCst) == 0;
        let told = |tally: &Arc<Tally>| tally.completes.load(Ordering::SeqCst);
        // A refused receiver hears of nothing else.
        for refused in all.iter().filter(|tally| !live(tally)) {
            assert_eq!(refused.upstreams.load(Ordering::SeqCst), 0);
            assert_eq!(told(refused), 0);
        }
        let outcomes = Arc::new(Outcomes::default());
        source.accept(Counted::new(1, &outcomes));
        if source.is_complete() {
            // Every receiver the source held was told; the frame was dropped plainly.
            assert_eq!(outcomes.dropped(), 1);
            assert_eq!(outcomes.finished.load(Ordering::SeqCst), 0);
            assert_eq!(outcomes.failed.load(Ordering::SeqCst), 0);
            for tally in all.iter().filter(|tally| live(tally)) {
                assert_eq!(told(tally), 1, "round {round}: a receiver was never told");
            }
        } else {
            // An open source has one live receiver, and it was not told; the others were.
            assert_eq!(outcomes.finished.load(Ordering::SeqCst), 1);
            let open: Vec<_> = all
                .iter()
                .filter(|tally| live(tally) && told(tally) == 0)
                .collect();
            assert_eq!(open.len(), 1, "round {round}");
            assert_eq!(open[0].pushes.load(Ordering::SeqCst), 1, "round {round}");
            for tally in all.iter().filter(|tally| live(tally)) {
                assert!(told(tally) <= 1);
            }
        }
        source.complete();
        for tally in all.iter().filter(|tally| live(tally)) {
            assert_eq!(told(tally), 1, "round {round}");
        }
    }
}

/// Panics in `push`.
struct PanicsOnPush;

impl LatticeTerminal for PanicsOnPush {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for PanicsOnPush {
    fn push(&self, _frame: FrameBox) {
        panic!("the receiver failed");
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

#[test]
fn the_after_hook_runs_when_the_push_panics() {
    let (before, after) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0)));
    let source = Arc::new(
        LatticeHotSource::new()
            .before_each({
                let before = before.clone();
                move |_| {
                    before.fetch_add(1, Ordering::SeqCst);
                }
            })
            .after_each({
                let after = after.clone();
                move || {
                    after.fetch_add(1, Ordering::SeqCst);
                }
            }),
    );
    source.clone().add_downstream(Arc::new(PanicsOnPush));
    let outcomes = Arc::new(Outcomes::default());
    let result = std::panic::catch_unwind(AssertUnwindSafe(|| {
        source.accept(Counted::new(1, &outcomes));
    }));
    assert!(result.is_err());
    assert_eq!(before.load(Ordering::SeqCst), 1);
    assert_eq!(after.load(Ordering::SeqCst), 1);
}

#[test]
fn a_panicking_before_hook_drops_the_frame_and_the_panic_goes_on() {
    let after = Arc::new(AtomicUsize::new(0));
    let source = Arc::new(
        LatticeHotSource::new()
            .before_each(|_| panic!("the hook failed"))
            .after_each({
                let after = after.clone();
                move || {
                    after.fetch_add(1, Ordering::SeqCst);
                }
            }),
    );
    let receiver = Arc::new(Tally::default());
    source.clone().add_downstream(receiver.clone());
    let outcomes = Arc::new(Outcomes::default());
    let result = std::panic::catch_unwind(AssertUnwindSafe(|| {
        source.accept(Counted::new(1, &outcomes));
    }));
    assert!(result.is_err());
    assert_eq!(outcomes.dropped(), 1);
    assert_eq!(outcomes.finished.load(Ordering::SeqCst), 0);
    assert_eq!(outcomes.failed.load(Ordering::SeqCst), 0);
    assert_eq!(receiver.pushes.load(Ordering::SeqCst), 0);
    // The hooks pair up after a before-hook that returned.
    assert_eq!(after.load(Ordering::SeqCst), 0);
}

#[test]
fn fast_receiver_dispatch_works_for_default_executor_and_interceptor() {
    use crate::flow_control::{LatticeEdge, LatticeVertex, UpstreamHandle, UpstreamRegistry};
    use crate::generics::CloneableObject;
    use crate::impls::DefaultExecutor;
    use euhedral_hardware_utils::util::CpuSet;
    use std::sync::atomic::AtomicBool;

    // Built-in `DefaultExecutor`: `accept` executes and finalizes frames directly.
    let hot = Arc::new(LatticeHotSource::new());
    Arc::new(DefaultExecutor::new()).input(hot.clone());
    let fates = Fates::default();
    hot.accept(Tracked::new(11, &fates));
    hot.accept(Tracked::new(12, &fates));
    assert_eq!(
        *fates.lock().unwrap(),
        [(11, Fate::Finished), (12, Fate::Finished)]
    );
    // Completing detaches and subsequent frames are dropped plainly.
    hot.complete();
    assert!(hot.is_complete());
    let counts = Arc::new(LifecycleCounts::default());
    hot.accept(LifecycleFrame::new(13, &counts));
    counts.assert_plainly_dropped(1);
    assert_eq!(fates.lock().unwrap().len(), 2);

    // A built-in `UpstreamInterceptor` routes frames and propagates completion.
    let registry = UpstreamRegistry::with_topology(4, CpuSet::new());
    let vertex = LatticeVertex::new(&registry, "hot-source-test", 1);
    let edge = LatticeEdge::new(&registry, Arc::new(AtomicBool::new(false)));
    let downstream = TestReceiver::new();
    edge.add_downstream(downstream.clone());
    vertex.set_drain(true);
    assert!(vertex.set_downstream_mapping(&[0], &[Some(edge)]));
    vertex.set_drain(false);

    let hot = Arc::new(LatticeHotSource::new());
    let interceptor = vertex.ingest(hot.clone()).unwrap();
    assert!(!hot.is_complete());
    hot.accept(frame(21));
    hot.accept(frame(22));
    assert_eq!(downstream.received(), [21, 22]);

    hot.complete();
    assert!(hot.is_complete());
    assert!(interceptor.is_complete());
}

#[test]
fn accept_batch_pushes_all_frames_and_drops_without_downstream() {
    use crate::generics::CloneableObject;
    use crate::impls::DefaultExecutor;

    let hot = Arc::new(LatticeHotSource::new());
    Arc::new(DefaultExecutor::new()).input(hot.clone());
    let fates = Fates::default();
    let mut batch = Vec::with_capacity(4);
    batch.push(Tracked::new(1, &fates));
    batch.push(Tracked::new(2, &fates));
    hot.accept_batch(&mut batch);
    assert!(batch.is_empty());
    assert!(batch.capacity() >= 4);
    assert_eq!(
        *fates.lock().unwrap(),
        [(1, Fate::Finished), (2, Fate::Finished)]
    );

    hot.complete();
    let counts = Arc::new(LifecycleCounts::default());
    batch.push(LifecycleFrame::new(3, &counts));
    batch.push(LifecycleFrame::killed(4, &counts));
    hot.accept_batch(&mut batch);
    assert!(batch.is_empty());
    assert!(batch.capacity() >= 4);
    counts.assert_plainly_dropped(2);
    assert_eq!(fates.lock().unwrap().len(), 2);
}

#[test]
fn accept_batch_runs_before_and_after_hooks_in_order_and_preserves_capacity() {
    let log = Arc::new(Mutex::new(Vec::new()));
    let (before, after) = (log.clone(), log.clone());
    let source = Arc::new(
        LatticeHotSource::new()
            .before_each(move |frame| {
                before
                    .lock()
                    .unwrap()
                    .push(format!("before {}", frame.header().id_hash()))
            })
            .after_each(move || after.lock().unwrap().push("after".to_string())),
    );
    let receiver = TestReceiver::new();
    source.clone().add_downstream(receiver.clone());

    let mut batch = Vec::with_capacity(8);
    batch.push(frame(10));
    batch.push(frame(20));
    batch.push(frame(30));
    source.accept_batch(&mut batch);

    assert!(batch.is_empty());
    assert!(batch.capacity() >= 8);
    assert_eq!(receiver.received(), [10, 20, 30]);
    assert_eq!(
        *log.lock().unwrap(),
        [
            "before 10",
            "after",
            "before 20",
            "after",
            "before 30",
            "after"
        ]
    );
}
