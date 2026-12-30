//! The work pool as a black box: frames offered to partitions come out of the right source in the right order, waiting
//! frames are held until their answer, killed frames reach a worker's `do_finally`, and refusals hand the frame back.
//!
//! Most tests drive the sources by hand (a receiver that records what is pushed) with a stepped clock; the tests that
//! need a worker to run a frame start a real lattice (`EUHEDRAL_TEST_CPUS`, default 0,1) and wait on a channel under
//! a hang deadline.

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "test fixtures lock their records and wait on a channel under a hang deadline"
)]

use std::panic::{AssertUnwindSafe, catch_unwind, panic_any};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Mutex, PoisonError, Weak};
use std::time::{Duration, Instant};

use euhedral_core::frames::{
    Failure, Frame, FrameBox, FrameError, FrameHeader, OnceFrame, TypedFrame,
};
use euhedral_core::generics::{
    AbstractExecutor, CloneableObject, FrameSink, LatticeReceiver, LatticeSource, LatticeTerminal,
};
use euhedral_core::impls::{DefaultExecutor, FrameFactory, Recycler};
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, IngestSink, QueueIngestSink};
use euhedral_data_structures::queues::queue_utils::MAX_SIZE;
use euhedral_graph::testing::StepClock;
use euhedral_graph::{
    Clock, Deferrable, FailureDomain, HostCompletion, LanePool, QueueId, RetireSlot, Timeline,
    TrackedWorkPool, Wait, WorkPool, WorkPoolError, WorkPoolSpec, WorkSource, WorkSourceSpec,
};

/// The frame pool is as small as the tests need: a larger one costs a lot to build under Miri.
const FRAMES: usize = 16;

const HANG: Duration = Duration::from_secs(30);

type Gauge = Arc<AtomicU64>;
type Trace = Arc<Mutex<Vec<String>>>;

fn lock<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ev {
    Ran(u64),
    Finally(u64),
    Stranded(u64),
}

/// A frame whose wait the test answers: a timeline wait is over once the gauge reaches the marker, a deadline once
/// the clock reaches it.
struct Job {
    id: u64,
    serial: u64,
    wait: Option<Wait>,
    gauge: Gauge,
    events: Sender<Ev>,
    recycler: Option<Recycler<Job>>,
    never_ready: bool,
    dropped: Gauge,
}

impl Drop for Job {
    fn drop(&mut self) {
        self.dropped.fetch_add(1, Ordering::SeqCst);
    }
}

impl std::fmt::Debug for Job {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Job").field("id", &self.id).finish()
    }
}

impl Frame for Job {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        let _ = self.events.send(Ev::Ran(self.id));
        Ok(())
    }

    fn do_finally(frame: TypedFrame<Self>) {
        let (events, id) = (frame.events.clone(), frame.id);
        Recycler::recycle_owned(frame, |job| job.recycler.as_ref());
        let _ = events.send(Ev::Finally(id));
    }
}

impl Deferrable for Job {
    fn stranded(&mut self) {
        let _ = self.events.send(Ev::Stranded(self.id));
    }

    fn wait(&self) -> Option<Wait> {
        self.wait
    }

    fn is_ready(&self, now: Instant) -> bool {
        match self.wait {
            None => !self.never_ready,
            Some(Wait::Timeline { marker, .. }) => marker <= self.gauge.load(Ordering::Acquire),
            Some(Wait::Until(at)) => now >= at,
        }
    }
}

/// The shared pieces of a test: the timeline gauge, the event channel and the frame serials.
struct Kit {
    gauge: Gauge,
    events: Sender<Ev>,
    seen: Receiver<Ev>,
    serials: Arc<AtomicU64>,
    /// How many frames were dropped, whatever became of them.
    dropped: Gauge,
}

impl Kit {
    fn new() -> Self {
        let (events, seen) = channel();
        Self {
            gauge: Arc::new(AtomicU64::new(0)),
            events,
            seen,
            serials: Arc::new(AtomicU64::new(0)),
            dropped: Arc::new(AtomicU64::new(0)),
        }
    }

    fn job(&self, id: u64, wait: Option<Wait>) -> Job {
        Job {
            id,
            serial: self.serials.fetch_add(1, Ordering::SeqCst),
            wait,
            gauge: self.gauge.clone(),
            events: self.events.clone(),
            recycler: None,
            never_ready: false,
            dropped: self.dropped.clone(),
        }
    }

    /// A frame, and the switch that kills it.
    fn frame_with_switch(&self, id: u64, wait: Option<Wait>) -> (TypedFrame<Job>, Arc<AtomicBool>) {
        let kill = Arc::new(AtomicBool::new(false));
        let header = FrameHeader::with_kill_switch(id, Some(kill.clone()));
        (TypedFrame::new(header, self.job(id, wait)), kill)
    }

    /// A frame with no kill switch.
    fn frame(&self, id: u64, wait: Option<Wait>) -> TypedFrame<Job> {
        TypedFrame::new(FrameHeader::new(id), self.job(id, wait))
    }

    fn spec(&self, partitions: usize, timelines: usize, clock: Clock) -> WorkPoolSpec<u64, Job> {
        let (gauge, events, serials, dropped) = (
            self.gauge.clone(),
            self.events.clone(),
            self.serials.clone(),
            self.dropped.clone(),
        );
        WorkPoolSpec::new(partitions, timelines, clock, move |recycler| {
            let (gauge, events, serials, dropped) = (
                gauge.clone(),
                events.clone(),
                serials.clone(),
                dropped.clone(),
            );
            let make_recycler = recycler;
            FrameFactory::without_origin(
                move |_, id| {
                    let job = Job {
                        id,
                        serial: serials.fetch_add(1, Ordering::SeqCst),
                        wait: None,
                        gauge: gauge.clone(),
                        events: events.clone(),
                        recycler: Some(make_recycler.clone()),
                        never_ready: false,
                        dropped: dropped.clone(),
                    };
                    TypedFrame::new(FrameHeader::new(id), job)
                },
                |id, frame| frame.id = id,
            )
        })
        .with_frame_capacity(FRAMES)
    }

    /// The next event a worker made.
    #[cfg(target_os = "linux")]
    fn next(&self) -> Ev {
        self.seen
            .recv_timeout(HANG)
            .expect("a worker ran the frame within the hang deadline")
    }
}

/// Records what a source pushes: the ids per receiver, and a trace shared by every receiver.
struct Sink {
    ids: Mutex<Vec<u64>>,
    dead: Mutex<Vec<u64>>,
    kept: Mutex<Vec<FrameBox>>,
    trace: Trace,
    completes: AtomicU64,
    /// Panics when told the source completed.
    panics: AtomicBool,
}

impl Sink {
    fn new(trace: &Trace) -> Arc<Self> {
        Arc::new(Self {
            ids: Mutex::new(Vec::new()),
            dead: Mutex::new(Vec::new()),
            kept: Mutex::new(Vec::new()),
            trace: trace.clone(),
            completes: AtomicU64::new(0),
            panics: AtomicBool::new(false),
        })
    }

    fn ids(&self) -> Vec<u64> {
        lock(&self.ids).clone()
    }

    /// The frames that arrived, handed over once.
    fn take_kept(&self) -> Vec<TypedFrame<Job>> {
        std::mem::take(&mut *lock(&self.kept))
            .into_iter()
            .map(|frame| frame.downcast::<Job>().unwrap_or_else(|_| unreachable!()))
            .collect()
    }

    /// The ids that arrived killed.
    fn dead(&self) -> Vec<u64> {
        lock(&self.dead).clone()
    }
}

impl LatticeTerminal for Sink {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Sink {
    fn push(&self, frame: FrameBox) {
        let id = frame.header().id_hash();
        lock(&self.ids).push(id);
        if !frame.is_alive() {
            lock(&self.dead).push(id);
        }
        lock(&self.trace).push(format!("out:{id}"));
        lock(&self.kept).push(frame);
    }

    fn on_complete(&self) {
        self.completes.fetch_add(1, Ordering::SeqCst);
        assert!(!self.panics.load(Ordering::SeqCst), "receiver failed");
    }

    fn on_error(&self, _error: Failure) {}
}

/// An unattached pool whose sources are driven by hand, with a stepped clock.
struct Rig {
    kit: Kit,
    pool: WorkPool<u64, Job>,
    sinks: Vec<Arc<Sink>>,
    trace: Trace,
    step: Arc<StepClock>,
    clock: Clock,
}

impl Rig {
    fn new(partitions: usize, timelines: usize) -> Self {
        Self::build(partitions, timelines, |_, spec| spec)
    }

    fn build(
        partitions: usize,
        timelines: usize,
        tune: impl FnOnce(&Kit, WorkPoolSpec<u64, Job>) -> WorkPoolSpec<u64, Job>,
    ) -> Self {
        let kit = Kit::new();
        let step = StepClock::new();
        let clock = Clock::stepped(step.clone());
        let pool = WorkPool::unattached(tune(&kit, kit.spec(partitions, timelines, clock.clone())))
            .unwrap();
        let trace = Trace::default();
        let sinks: Vec<_> = pool.sources().iter().map(|_| Sink::new(&trace)).collect();
        for (source, sink) in pool.sources().iter().zip(&sinks) {
            source.clone().add_downstream(sink.clone());
        }
        Self {
            kit,
            pool,
            sinks,
            trace,
            step,
            clock,
        }
    }

    fn request(&self, partition: usize) {
        self.pool.sources()[partition].request(u64::MAX);
    }

    fn later(&self, delay: Duration) -> Instant {
        self.clock.now() + delay
    }

    fn trace(&self) -> Vec<String> {
        lock(&self.trace).clone()
    }
}

fn timeline(marker: u64) -> Option<Wait> {
    Some(Wait::Timeline {
        timeline: 0,
        marker,
    })
}

#[test]
fn a_frame_offered_to_a_partition_comes_out_of_that_partitions_source_only() {
    let rig = Rig::new(3, 0);
    rig.pool.offer(2, rig.kit.frame(1, None)).unwrap();
    rig.pool.offer(0, rig.kit.frame(2, None)).unwrap();
    for partition in 0..3 {
        rig.request(partition);
    }
    assert_eq!(rig.sinks[2].ids(), [1]);
    assert_eq!(rig.sinks[0].ids(), [2]);
    assert!(rig.sinks[1].ids().is_empty());
}

#[test]
fn ready_frames_come_out_in_offer_order() {
    let rig = Rig::new(1, 1);
    for id in [4, 1, 3, 2] {
        rig.pool.offer(0, rig.kit.frame(id, timeline(0))).unwrap();
    }
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [4, 1, 3, 2]);
}

#[test]
fn a_frame_on_a_timeline_is_held_until_the_frame_says_its_wait_is_over() {
    let rig = Rig::new(1, 2);
    rig.pool.offer(0, rig.kit.frame(1, timeline(5))).unwrap();
    rig.request(0);
    assert!(rig.sinks[0].ids().is_empty(), "the marker is not reached");
    rig.kit.gauge.store(4, Ordering::Release);
    rig.request(0);
    assert!(
        rig.sinks[0].ids().is_empty(),
        "the marker is still not reached"
    );
    rig.kit.gauge.store(5, Ordering::Release);
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [1]);
}

#[test]
fn a_timeline_heap_releases_by_marker_and_stops_at_the_first_frame_not_ready() {
    let rig = Rig::new(1, 1);
    for (id, marker) in [(30, 3), (10, 1), (20, 2)] {
        rig.pool
            .offer(0, rig.kit.frame(id, timeline(marker)))
            .unwrap();
    }
    rig.kit.gauge.store(2, Ordering::Release);
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [10, 20]);
    rig.kit.gauge.store(3, Ordering::Release);
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [10, 20, 30]);
}

#[test]
fn a_deadline_frame_comes_out_when_the_clock_reaches_it() {
    let rig = Rig::new(1, 0);
    let due = rig.later(Duration::from_secs(10));
    rig.pool
        .offer(0, rig.kit.frame(1, Some(Wait::Until(due))))
        .unwrap();
    rig.request(0);
    rig.step.advance_by(Duration::from_secs(9));
    rig.request(0);
    assert!(rig.sinks[0].ids().is_empty(), "not due yet");
    rig.step.advance_by(Duration::from_secs(1));
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [1]);
}

#[test]
fn a_visit_releases_the_waiting_frames_before_the_queue_front() {
    let rig = Rig::new(1, 1);
    rig.pool.offer(0, rig.kit.frame(1, timeline(1))).unwrap();
    rig.request(0);
    rig.pool.offer(0, rig.kit.frame(2, None)).unwrap();
    rig.kit.gauge.store(1, Ordering::Release);
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [1, 2]);
}

#[test]
fn the_readiness_check_runs_once_per_request_between_the_waiting_frames_and_the_queue() {
    let calls = Arc::new(AtomicU64::new(0));
    let rig = Rig::build(2, 1, |kit, spec| {
        let calls = calls.clone();
        let (gauge, events, serials, dropped) = (
            kit.gauge.clone(),
            kit.events.clone(),
            kit.serials.clone(),
            kit.dropped.clone(),
        );
        spec.with_readiness(move |partition, _limit, emit| {
            calls.fetch_add(1, Ordering::SeqCst);
            if partition == 0 {
                let job = Job {
                    id: 99,
                    serial: serials.fetch_add(1, Ordering::SeqCst),
                    wait: None,
                    gauge: gauge.clone(),
                    events: events.clone(),
                    recycler: None,
                    never_ready: false,
                    dropped: dropped.clone(),
                };
                emit(TypedFrame::new(FrameHeader::new(99), job).into_box());
            }
        })
    });
    rig.pool.offer(0, rig.kit.frame(1, timeline(1))).unwrap();
    rig.request(0);
    assert_eq!(calls.load(Ordering::SeqCst), 1);
    assert_eq!(
        rig.trace(),
        ["out:99"],
        "the check's frame goes out; the waiting frame is held"
    );
    rig.pool.offer(0, rig.kit.frame(2, None)).unwrap();
    rig.kit.gauge.store(1, Ordering::Release);
    rig.request(0);
    assert_eq!(calls.load(Ordering::SeqCst), 2, "once for the visit");
    assert_eq!(rig.trace(), ["out:99", "out:1", "out:99", "out:2"]);
    rig.request(1);
    assert_eq!(
        calls.load(Ordering::SeqCst),
        3,
        "an empty partition is checked too"
    );
}

#[test]
fn a_pull_never_runs_the_readiness_check() {
    let calls = Arc::new(AtomicU64::new(0));
    let rig = Rig::build(1, 0, |_, spec| {
        let calls = calls.clone();
        spec.with_readiness(move |_, _, _| {
            calls.fetch_add(1, Ordering::SeqCst);
        })
    });
    rig.pool.offer(0, rig.kit.frame(1, None)).unwrap();
    let mut pulled = Vec::new();
    let taken = rig.pool.sources()[0].pull(
        &mut |frame| pulled.push(frame.header().id_hash()),
        &mut |_| false,
        10,
    );
    assert_eq!((taken, pulled), (1, vec![1]));
    assert_eq!(calls.load(Ordering::SeqCst), 0);
}

#[test]
fn without_a_readiness_check_the_visit_is_the_same_minus_that_step() {
    let rig = Rig::new(1, 1);
    rig.pool.offer(0, rig.kit.frame(1, timeline(1))).unwrap();
    rig.request(0);
    rig.pool.offer(0, rig.kit.frame(2, None)).unwrap();
    rig.kit.gauge.store(1, Ordering::Release);
    rig.request(0);
    assert_eq!(rig.trace(), ["out:1", "out:2"]);
}

#[test]
fn a_pull_stops_before_the_frame_the_stop_names_and_leaves_it() {
    let rig = Rig::new(1, 0);
    for id in [1, 2, 3] {
        rig.pool.offer(0, rig.kit.frame(id, None)).unwrap();
    }
    let source = &rig.pool.sources()[0];
    let mut pulled = Vec::new();
    let mut take = |frame: FrameBox| pulled.push(frame.header().id_hash());
    assert_eq!(
        source.pull(&mut take, &mut |f| f.header().id_hash() == 2, 10),
        1
    );
    assert_eq!(source.pull(&mut take, &mut |_| false, 10), 2);
    assert_eq!(pulled, [1, 2, 3]);
}

#[test]
fn a_pull_does_not_go_past_a_waiting_frame_the_stop_names() {
    let rig = Rig::new(1, 1);
    rig.pool.offer(0, rig.kit.frame(1, timeline(1))).unwrap();
    rig.request(0);
    rig.kit.gauge.store(1, Ordering::Release);
    rig.pool.offer(0, rig.kit.frame(2, None)).unwrap();
    let source = &rig.pool.sources()[0];
    let mut pulled = Vec::new();
    let mut take = |frame: FrameBox| pulled.push(frame.header().id_hash());
    assert_eq!(
        source.pull(&mut take, &mut |f| f.header().id_hash() == 1, 10),
        0
    );
    assert_eq!(source.pull(&mut take, &mut |_| false, 10), 2);
    assert_eq!(pulled, [1, 2]);
}

#[test]
fn an_unattached_pool_attaches_nothing_and_its_sources_yield_the_same_frames_by_request_then_pull()
{
    let kit = Kit::new();
    let pool = WorkPool::unattached(kit.spec(1, 0, Clock::wall())).unwrap();
    for id in 1..=4 {
        pool.offer(0, kit.frame(id, None)).unwrap();
    }
    let source = &pool.sources()[0];
    source.request(u64::MAX);
    let mut pulled = Vec::new();
    assert_eq!(
        source.pull(
            &mut |f| pulled.push(f.header().id_hash()),
            &mut |_| false,
            2
        ),
        2
    );
    let sink = Sink::new(&Trace::default());
    source.clone().add_downstream(sink.clone());
    source.request(u64::MAX);
    assert_eq!(pulled, [1, 2]);
    assert_eq!(sink.ids(), [3, 4]);
}

#[test]
fn a_killed_frame_at_a_heap_top_goes_out_for_do_finally() {
    let rig = Rig::new(1, 1);
    let (frame, kill) = rig.kit.frame_with_switch(1, timeline(9));
    rig.pool.offer(0, frame).unwrap();
    rig.request(0);
    assert!(rig.sinks[0].ids().is_empty(), "held while alive");
    kill.store(true, Ordering::Release);
    rig.request(0);
    assert_eq!(
        rig.sinks[0].ids(),
        [1],
        "out although its marker is not reached"
    );
}

#[test]
fn a_killed_frame_under_a_top_that_is_not_due_leaves_when_it_reaches_the_top() {
    let rig = Rig::new(1, 0);
    let (top, _) = rig
        .kit
        .frame_with_switch(1, Some(Wait::Until(rig.later(Duration::from_secs(10)))));
    let (buried, kill) = rig
        .kit
        .frame_with_switch(2, Some(Wait::Until(rig.later(Duration::from_secs(20)))));
    rig.pool.offer(0, top).unwrap();
    rig.pool.offer(0, buried).unwrap();
    rig.request(0);
    kill.store(true, Ordering::Release);
    rig.request(0);
    assert!(
        rig.sinks[0].ids().is_empty(),
        "the killed frame is below a top that is not due"
    );
    rig.step.advance_by(Duration::from_secs(10));
    rig.request(0);
    assert_eq!(
        rig.sinks[0].ids(),
        [1, 2],
        "the top leaves, and the killed frame reaches the top"
    );
}

#[test]
fn an_offer_after_complete_hands_the_frame_back_untouched() {
    let rig = Rig::new(2, 1);
    rig.pool.complete();
    let frame = rig.kit.frame(3, timeline(1));
    let back = rig.pool.offer(1, frame).unwrap_err();
    assert_eq!((back.id, back.wait), (3, timeline(1)));
    assert!(rig.kit.seen.try_recv().is_err(), "no lifecycle method ran");
    rig.request(1);
    assert!(rig.sinks[1].ids().is_empty());
}

/// The ids of the frames the pool let go, and nothing else: no frame ran or finished.
fn stranded_ids(kit: &Kit) -> Vec<u64> {
    let mut ids: Vec<u64> = kit
        .seen
        .try_iter()
        .map(|event| match event {
            Ev::Stranded(id) => id,
            other => panic!("a frame the pool let go was not to run or finish: {other:?}"),
        })
        .collect();
    ids.sort_unstable();
    ids
}

/// Offers three frames to partition 0 and one that waits to partition 1, which a request moves into its heap.
fn rig_holding_frames() -> Rig {
    let rig = Rig::new(2, 1);
    for id in 1..=3 {
        rig.pool.offer(0, rig.kit.frame(id, None)).unwrap();
    }
    rig.pool.offer(1, rig.kit.frame(4, timeline(9))).unwrap();
    rig.request(1);
    assert!(rig.sinks[1].ids().is_empty(), "the frame is held");
    rig
}

#[test]
fn complete_drops_the_queued_and_deferred_frames_once_and_runs_nothing() {
    let rig = rig_holding_frames();
    assert_eq!(rig.kit.dropped.load(Ordering::SeqCst), 0);
    rig.pool.complete();
    rig.pool.complete();
    assert_eq!(rig.kit.dropped.load(Ordering::SeqCst), 4);
    assert_eq!(stranded_ids(&rig.kit), [1, 2, 3, 4], "each told once");
    drop(rig.pool);
    assert_eq!(rig.kit.dropped.load(Ordering::SeqCst), 4, "none twice");
}

#[test]
fn a_source_completed_by_the_lattice_drops_the_frames_it_holds() {
    let rig = rig_holding_frames();
    for source in rig.pool.sources() {
        source.complete();
    }
    assert_eq!(rig.kit.dropped.load(Ordering::SeqCst), 4);
    assert_eq!(stranded_ids(&rig.kit), [1, 2, 3, 4]);
}

#[test]
fn a_complete_during_a_visit_drops_the_rest_as_the_visit_ends_and_not_the_frame_it_delivered() {
    let rig = rig_holding_frames();
    let source = rig.pool.sources()[0].clone();
    let visited = source.clone();
    let (inside, entered) = channel();
    let (leave, leaving) = channel::<()>();
    let mut delivered = Vec::new();
    let held = &mut delivered;
    std::thread::scope(|scope| {
        // Moved in, so a failed assertion drops it and the visit's wait ends at once.
        let leave = leave;
        scope.spawn(move || {
            visited.pull(
                &mut |frame| {
                    held.push(frame);
                    inside.send(()).unwrap();
                    leaving
                        .recv_timeout(HANG)
                        .expect("the test never let the visit end");
                },
                &mut |_| false,
                1,
            );
        });
        entered
            .recv_timeout(HANG)
            .expect("the visit delivered a frame");
        rig.pool.complete();
        assert!(source.is_complete());
        assert_eq!(
            rig.kit.dropped.load(Ordering::SeqCst),
            1,
            "only the other partition's"
        );
        leave.send(()).unwrap();
    });
    assert_eq!(
        rig.kit.dropped.load(Ordering::SeqCst),
        4 - 1,
        "the visit dropped the rest"
    );
    drop(delivered);
    assert_eq!(rig.kit.dropped.load(Ordering::SeqCst), 4);
    assert_eq!(stranded_ids(&rig.kit), [2, 3, 4], "not the delivered frame");
}

#[test]
fn a_complete_from_inside_the_visit_drops_the_rest_as_the_visit_ends() {
    let rig = rig_holding_frames();
    let source = rig.pool.sources()[0].clone();
    let mut delivered = Vec::new();
    source.pull(
        &mut |frame| {
            delivered.push(frame);
            rig.pool.complete();
        },
        &mut |_| false,
        1,
    );
    assert_eq!(
        rig.kit.dropped.load(Ordering::SeqCst),
        3,
        "the other two and the other partition's"
    );
    drop(delivered);
    assert_eq!(rig.kit.dropped.load(Ordering::SeqCst), 4);
    assert_eq!(stranded_ids(&rig.kit), [2, 3, 4], "not the delivered frame");
}

#[test]
fn an_offer_to_a_partition_out_of_range_hands_the_frame_back_untouched() {
    let rig = Rig::new(2, 1);
    let back = rig.pool.offer(2, rig.kit.frame(3, None)).unwrap_err();
    assert_eq!(back.id, 3);
    assert!(rig.kit.seen.try_recv().is_err(), "no lifecycle method ran");
}

#[test]
fn an_offer_naming_a_timeline_the_pool_does_not_have_hands_the_frame_back_untouched() {
    let rig = Rig::new(1, 2);
    let wait = Some(Wait::Timeline {
        timeline: 2,
        marker: 1,
    });
    let back = rig.pool.offer(0, rig.kit.frame(3, wait)).unwrap_err();
    assert_eq!((back.id, back.wait), (3, wait));
    assert!(rig.kit.seen.try_recv().is_err(), "no lifecycle method ran");
    rig.pool
        .offer(
            0,
            rig.kit.frame(
                4,
                Some(Wait::Timeline {
                    timeline: 1,
                    marker: 0,
                }),
            ),
        )
        .unwrap();
}

#[test]
fn a_pool_with_no_partitions_or_too_much_frame_capacity_is_refused_at_construction() {
    let kit = Kit::new();
    let none = WorkPool::unattached(kit.spec(0, 1, Clock::wall()));
    assert!(matches!(none, Err(WorkPoolError::NoPartitions)));
    let too_many = WorkPool::unattached(
        kit.spec(1, 1, Clock::wall())
            .with_frame_capacity(usize::MAX),
    );
    assert!(matches!(too_many, Err(WorkPoolError::FrameCapacity(_))));
}

#[test]
fn a_pool_with_frame_capacity_zero_takes_frames_and_yields_them_in_offer_order() {
    let kit = Kit::new();
    let pool = WorkPool::unattached(kit.spec(1, 0, Clock::wall()).with_frame_capacity(0)).unwrap();
    let finished = pool.take_frame(1);
    let serial = finished.serial;
    DefaultExecutor::new().run(finished.into_box());
    assert_eq!(kit.seen.try_recv().unwrap(), Ev::Ran(1));
    assert_eq!(kit.seen.try_recv().unwrap(), Ev::Finally(1));
    let next = pool.take_frame(2);
    assert_ne!(
        next.serial, serial,
        "reuse is off: a finished frame is not taken again"
    );
    pool.offer(0, next).unwrap();
    for id in 3..=4 {
        let frame = pool.take_frame(id);
        pool.offer(0, frame).unwrap();
    }
    assert_eq!(pulled(&pool), vec![vec![2, 3, 4]]);
}

#[test]
fn a_pool_with_a_custom_chunk_size_yields_every_frame_in_offer_order() {
    let kit = Kit::new();
    let pool = WorkPool::unattached(kit.spec(1, 0, Clock::wall()).with_chunk_size(2)).unwrap();
    for id in 1..=10 {
        pool.offer(0, kit.frame(id, None)).unwrap();
    }
    let source = &pool.sources()[0];
    source.request(u64::MAX);
    let mut pulled = Vec::new();
    while source.pull(
        &mut |f| pulled.push(f.header().id_hash()),
        &mut |_| false,
        10,
    ) > 0
    {}
    assert_eq!(pulled, (1..=10).collect::<Vec<_>>());
}

#[test]
fn a_chunk_size_outside_one_to_max_size_is_refused_at_construction() {
    let kit = Kit::new();
    let zero = WorkPool::unattached(kit.spec(1, 0, Clock::wall()).with_chunk_size(0));
    assert!(matches!(zero, Err(WorkPoolError::ChunkSize(0))));
    let too_big = MAX_SIZE as usize + 1;
    let over = WorkPool::unattached(kit.spec(1, 0, Clock::wall()).with_chunk_size(too_big));
    assert!(matches!(over, Err(WorkPoolError::ChunkSize(c)) if c == too_big));
}

#[test]
fn complete_completes_every_source_once_and_is_idempotent() {
    let rig = Rig::new(3, 0);
    assert!(!rig.pool.is_complete());
    rig.pool.complete();
    rig.pool.complete();
    assert!(rig.pool.is_complete());
    assert!(
        rig.sinks
            .iter()
            .all(|sink| sink.completes.load(Ordering::SeqCst) == 1)
    );
}

/// A frame of a type the pool does not take.
#[derive(Debug)]
struct Other(Gauge);

impl Frame for Other {
    fn do_finally(frame: TypedFrame<Self>) {
        frame.0.fetch_add(1, Ordering::SeqCst);
    }
}

/// A frame with no wait, placed by `hash`.
fn routed(kit: &Kit, id: u64, hash: u64) -> TypedFrame<Job> {
    let mut frame = kit.frame(id, None);
    *frame.header_mut() = FrameHeader::new(hash);
    frame
}

/// The ids each partition's source hands out, in partition order, pulling every source dry.
fn pulled(pool: &WorkPool<u64, Job>) -> Vec<Vec<u64>> {
    pool.sources()
        .iter()
        .map(|source| {
            let mut ids = Vec::new();
            source.pull(
                &mut |frame| ids.push(frame.downcast_ref::<Job>().unwrap().id),
                &mut |_| false,
                u64::MAX,
            );
            ids
        })
        .collect()
}

#[test]
fn the_same_routing_hash_always_lands_in_the_same_partition() {
    let kit = Kit::new();
    let pool = WorkPool::unattached(kit.spec(4, 0, Clock::wall())).unwrap();
    for (round, hash) in [0, 1, 0x1234_5678_9abc_def0, u64::MAX / 3, u64::MAX]
        .into_iter()
        .enumerate()
    {
        let (first, second) = (2 * round as u64, 2 * round as u64 + 1);
        pool.offer_by_hash(routed(&kit, first, hash)).unwrap();
        pool.offer_by_hash(routed(&kit, second, hash)).unwrap();
        let homes = pulled(&pool);
        let home = |id| homes.iter().position(|ids| ids.contains(&id));
        assert!(
            home(first).is_some(),
            "hash {hash:#x}: the first frame left no partition"
        );
        assert_eq!(home(first), home(second), "hash {hash:#x}");
    }
}

#[test]
fn the_hashes_at_each_partition_boundary_land_in_that_partition() {
    let kit = Kit::new();
    let pool = WorkPool::unattached(kit.spec(3, 0, Clock::wall())).unwrap();
    // Partition 1 starts at 0x5555..56 and partition 2 at 0xAAAA..AB; the hash before each is the last of the one below.
    let cases = [
        (0x0, 0),
        (0x5555_5555_5555_5555, 0),
        (0x5555_5555_5555_5556, 1),
        (0xAAAA_AAAA_AAAA_AAAA, 1),
        (0xAAAA_AAAA_AAAA_AAAB, 2),
        (u64::MAX, 2),
    ];
    for (id, (hash, partition)) in cases.into_iter().enumerate() {
        let id = id as u64;
        pool.offer_by_hash(routed(&kit, id, hash)).unwrap();
        let homes = pulled(&pool);
        assert_eq!(
            homes[partition],
            [id],
            "hash {hash:#x} belongs to partition {partition}"
        );
    }
}

#[test]
fn with_one_partition_every_hash_lands_in_partition_zero() {
    let kit = Kit::new();
    let pool = WorkPool::unattached(kit.spec(1, 0, Clock::wall())).unwrap();
    for (id, hash) in [0, 1, u64::MAX / 2, u64::MAX].into_iter().enumerate() {
        pool.offer_by_hash(routed(&kit, id as u64, hash)).unwrap();
    }
    assert_eq!(pulled(&pool), [vec![0, 1, 2, 3]]);
}

#[test]
fn the_frame_sink_routes_a_frame_of_the_pools_type_by_its_hash() {
    let kit = Kit::new();
    let pool = WorkPool::unattached(kit.spec(3, 0, Clock::wall())).unwrap();
    let sink: &dyn FrameSink = &pool;
    sink.offer(routed(&kit, 7, 0xAAAA_AAAA_AAAA_AAAB).into_box())
        .unwrap();
    assert_eq!(pulled(&pool), [vec![], vec![], vec![7]]);
}

#[test]
fn the_frame_sink_hands_back_a_frame_of_another_type_untouched() {
    let kit = Kit::new();
    let pool = WorkPool::unattached(kit.spec(2, 0, Clock::wall())).unwrap();
    let finals: Gauge = Arc::new(AtomicU64::new(0));
    let sink: &dyn FrameSink = &pool;
    let other = TypedFrame::new(FrameHeader::new(9), Other(finals.clone())).into_box();
    let back = sink.offer(other).unwrap_err();
    assert!(back.is::<Other>(), "the frame is handed back as it was");
    assert_eq!(finals.load(Ordering::SeqCst), 0, "no lifecycle method ran");
}

#[test]
fn an_offer_by_hash_or_through_the_sink_after_complete_hands_the_frame_back_untouched() {
    let kit = Kit::new();
    let pool = WorkPool::unattached(kit.spec(2, 0, Clock::wall())).unwrap();
    pool.complete();
    let back = pool.offer_by_hash(routed(&kit, 3, 1 << 63)).unwrap_err();
    assert_eq!(back.id, 3);
    let sink: &dyn FrameSink = &pool;
    let back = sink.offer(routed(&kit, 4, 0).into_box()).unwrap_err();
    assert_eq!(back.downcast_ref::<Job>().unwrap().id, 4);
    assert!(kit.seen.try_recv().is_err(), "no lifecycle method ran");
}

#[test]
fn a_frame_comes_out_of_the_partition_its_routing_hash_picks_not_its_id_hash() {
    let kit = Kit::new();
    let pool = WorkPool::unattached(kit.spec(4, 0, Clock::wall())).unwrap();
    let mut frame = kit.frame(1, None);
    let id_hash = frame.header().id_hash();
    // The partition of a hash with N = 4 is its top two bits. Find a seed whose routing hash picks another one.
    let seed = (0u64..)
        .find(|&seed| {
            frame.header_mut().randomize_hash(seed);
            frame.header().routing_hash() >> 62 != id_hash >> 62
        })
        .expect("some seed moves the frame to another partition");
    let by_routing = (frame.header().routing_hash() >> 62) as usize;
    pool.offer_by_hash(frame).unwrap();
    let homes = pulled(&pool);
    assert_eq!(
        homes[by_routing],
        [1],
        "seed {seed}: the frame must come out of the partition its routing hash picks"
    );
}

/// Tests that need a worker to run a frame start a real lattice.
#[cfg(target_os = "linux")]
mod lattice {
    use euhedral_core::config::{FragmentConfig, IdlePolicy, LatticeConfig};
    use euhedral_core::control_plane::ControlPlaneLattice;
    use euhedral_core::impls::BaseCloneableObject;
    use euhedral_hardware_utils::affinity;

    use super::*;

    fn start_lattice() -> Arc<ControlPlaneLattice> {
        let allowed = affinity::base_mask();
        let wanted: Vec<usize> = std::env::var("EUHEDRAL_TEST_CPUS")
            .ok()
            .map(|v| v.split(',').filter_map(|c| c.trim().parse().ok()).collect())
            .filter(|v: &Vec<usize>| !v.is_empty())
            .unwrap_or_else(|| vec![0, 1]);
        let mut cpus: Vec<usize> = wanted
            .into_iter()
            .filter(|&c| allowed.contains(c))
            .collect();
        if cpus.is_empty() {
            cpus = allowed.iter().take(2).collect();
        }
        assert!(!cpus.is_empty(), "this process may run on some CPU");
        let park = Duration::from_micros(100);
        let idle = IdlePolicy::fixed(park, IdlePolicy::DEFAULT_CONTENTION_HALF_LIFE)
            .unwrap()
            .with_unproductive_park(park);
        let fragment = FragmentConfig::default().with_idle_policy(idle);
        let mut config = LatticeConfig::new(Arc::new(BaseCloneableObject::new(
            fragment,
            DefaultExecutor::new(),
        )));
        config.name = "work-pool-test".into();
        config.shard_name = "work-pool-test".into();
        config.allowed_cpus = cpus.iter().copied().collect();
        config.shutdown_timeout = Duration::from_secs(5);
        config.startup_timeout = Duration::from_secs(10);
        let lattice = ControlPlaneLattice::new(config).unwrap();
        lattice.start().unwrap();
        lattice
    }

    #[test]
    fn a_pooled_frame_taken_finished_and_taken_again_is_the_same_frame() {
        let kit = Kit::new();
        let lattice = start_lattice();
        let pool = WorkPool::attached(&lattice, kit.spec(1, 0, Clock::wall())).unwrap();
        let first = pool.take_frame(7);
        let serial = first.serial;
        pool.offer(0, first).unwrap();
        assert_eq!(kit.next(), Ev::Ran(7));
        assert_eq!(kit.next(), Ev::Finally(7));
        let again = pool.take_frame(8);
        assert_eq!((again.serial, again.id), (serial, 8));
        pool.complete();
        lattice.close().wait();
    }

    #[test]
    fn a_pool_closed_gracefully_on_a_lattice_runs_its_frames_then_fires_on_complete() {
        let kit = Kit::new();
        let lattice = start_lattice();
        let pool = WorkPool::attached(&lattice, kit.spec(2, 0, Clock::wall())).unwrap();
        let (fired, fires) = channel();
        assert!(
            pool.on_complete(Box::new(move || {
                let _ = fired.send(());
            }))
            .is_ok()
        );
        pool.offer(0, kit.frame(1, None)).unwrap();
        pool.offer(1, kit.frame(2, None)).unwrap();
        pool.complete_gracefully();
        fires
            .recv_timeout(HANG)
            .expect("the pool never reported it was empty");
        let mut events: Vec<_> = (0..4).map(|_| kit.next()).collect();
        events.sort_by_key(|event| format!("{event:?}"));
        assert_eq!(
            events,
            [Ev::Finally(1), Ev::Finally(2), Ev::Ran(1), Ev::Ran(2)]
        );
        assert!(pool.is_complete());
        lattice.close().wait();
    }

    #[test]
    fn the_lattice_lets_go_of_every_source_once_the_pool_completes() {
        let kit = Kit::new();
        let lattice = start_lattice();
        let pool = WorkPool::attached(&lattice, kit.spec(3, 0, Clock::wall())).unwrap();
        assert!(
            pool.sources().iter().all(|s| Arc::strong_count(s) > 1),
            "the lattice holds each source while attached"
        );
        let sources: Vec<_> = pool.sources().iter().map(Arc::downgrade).collect();
        pool.offer(0, kit.frame(1, None)).unwrap();
        assert_eq!(kit.next(), Ev::Ran(1));
        assert_eq!(kit.next(), Ev::Finally(1));
        pool.complete();
        // Synchronize every worker across a cycle boundary so any visit racing with `complete` releases its source.
        lattice
            .clear(HANG, || {})
            .expect("workers finish in-flight visits after pool completion");
        assert!(
            pool.sources().iter().all(|s| Arc::strong_count(s) == 1),
            "the lattice still holds a source of the completed pool"
        );
        drop(pool);
        assert!(
            sources.iter().all(|source| source.upgrade().is_none()),
            "a source is still held after the pool and the lattice let go"
        );
        lattice.close().wait();
    }

    #[test]
    fn every_source_serves_the_offers_of_every_round() {
        let kit = Kit::new();
        let lattice = start_lattice();
        let pool = WorkPool::attached(&lattice, kit.spec(3, 0, Clock::wall())).unwrap();
        for round in 0..2u64 {
            for partition in 0..3u64 {
                let id = round * 10 + partition;
                pool.offer(partition as usize, kit.frame(id, None)).unwrap();
                assert_eq!(kit.next(), Ev::Ran(id));
                assert_eq!(kit.next(), Ev::Finally(id));
            }
            assert!(pool.sources().iter().all(|source| !source.is_complete()));
        }
        pool.complete();
        lattice.close().wait();
    }

    #[test]
    fn a_kill_runs_the_cleanup_of_held_frames_and_never_their_body() {
        let kit = Kit::new();
        let lattice = start_lattice();
        let spec = kit.spec(1, 1, Clock::wall()).with_kill_switch(switch());
        let pool = WorkPool::attached(&lattice, spec).unwrap();
        let hour = Instant::now() + Duration::from_secs(3600);
        pool.offer(0, kit.frame(1, timeline(9))).unwrap();
        pool.offer(0, kit.frame(2, Some(Wait::Until(hour))))
            .unwrap();
        pool.kill();
        let mut finished = [kit.next(), kit.next()];
        finished.sort_by_key(|event| format!("{event:?}"));
        assert_eq!(finished, [Ev::Finally(1), Ev::Finally(2)]);
        pool.reset_kill_switch();
        pool.offer(0, kit.frame(3, None)).unwrap();
        assert_eq!(kit.next(), Ev::Ran(3));
        assert_eq!(kit.next(), Ev::Finally(3));
        assert!(!pool.is_complete());
        pool.complete();
        lattice.close().wait();
        assert!(
            kit.seen.try_recv().is_err(),
            "no body of a killed frame ran"
        );
    }

    #[test]
    fn a_frame_reused_during_a_kill_is_killed_like_a_new_one_and_runs_after_reset_kill_switch() {
        let kit = Kit::new();
        let lattice = start_lattice();
        let spec = kit.spec(1, 0, Clock::wall()).with_kill_switch(switch());
        let pool = WorkPool::attached(&lattice, spec).unwrap();
        pool.offer(0, pool.take_frame(1)).unwrap();
        assert_eq!(kit.next(), Ev::Ran(1));
        assert_eq!(kit.next(), Ev::Finally(1));
        pool.kill();
        pool.offer(0, pool.take_frame(2)).unwrap();
        assert_eq!(kit.next(), Ev::Finally(2));
        pool.reset_kill_switch();
        let reused = pool.take_frame(3);
        assert!(
            reused.header().kill_switch().is_none(),
            "a reused frame carries no lent switch"
        );
        pool.offer(0, reused).unwrap();
        assert_eq!(kit.next(), Ev::Ran(3));
        assert_eq!(kit.next(), Ev::Finally(3));
        pool.complete();
        lattice.close().wait();
        assert!(kit.seen.try_recv().is_err(), "no body of frame 2 ran");
    }

    #[test]
    fn a_killed_frame_in_the_queue_reaches_a_worker_that_skips_execute_and_runs_do_finally() {
        let kit = Kit::new();
        let lattice = start_lattice();
        let pool = WorkPool::attached(&lattice, kit.spec(2, 1, Clock::wall())).unwrap();
        let (frame, kill) = kit.frame_with_switch(5, None);
        kill.store(true, Ordering::Release);
        pool.offer(1, frame).unwrap();
        assert_eq!(kit.next(), Ev::Finally(5));
        pool.complete();
        lattice.close().wait();
        assert!(kit.seen.try_recv().is_err(), "execute never ran");
    }
}

fn switch() -> Arc<AtomicBool> {
    Arc::new(AtomicBool::new(false))
}

fn rig_with_switch(ordered: bool, kill: &Arc<AtomicBool>) -> Rig {
    Rig::build(1, 1, |_, spec| {
        let spec = spec.with_kill_switch(kill.clone());
        if ordered { spec.with_ordered() } else { spec }
    })
}

#[test]
fn a_kill_sends_queued_held_and_timeline_frames_out_killed_and_they_run_only_do_finally() {
    let rig = rig_with_switch(false, &switch());
    rig.pool.offer(0, rig.kit.frame(1, timeline(9))).unwrap();
    rig.pool
        .offer(
            0,
            rig.kit
                .frame(2, Some(Wait::Until(rig.later(Duration::from_secs(3600))))),
        )
        .unwrap();
    rig.request(0);
    assert!(rig.sinks[0].ids().is_empty(), "both wait while alive");
    rig.pool.offer(0, rig.kit.frame(3, None)).unwrap();
    rig.pool.kill();
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [1, 2, 3]);
    assert_eq!(rig.sinks[0].dead(), [1, 2, 3]);
}

#[test]
fn an_offer_while_killed_is_killed_and_a_frame_offered_after_reset_kill_switch_runs_its_body() {
    let rig = rig_with_switch(false, &switch());
    rig.pool.kill();
    rig.pool.offer(0, rig.kit.frame(1, None)).unwrap();
    rig.request(0);
    assert_eq!(rig.sinks[0].dead(), [1]);
    rig.pool.reset_kill_switch();
    rig.pool.offer(0, rig.kit.frame(2, None)).unwrap();
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [1, 2]);
    assert_eq!(rig.sinks[0].dead(), [1], "the new frame runs its body");
    assert!(!rig.pool.is_complete());
}

#[test]
fn a_reset_lets_the_frames_still_in_the_pool_run_again() {
    let rig = rig_with_switch(false, &switch());
    rig.pool.offer(0, rig.kit.frame(1, timeline(1))).unwrap();
    rig.pool.kill();
    rig.pool.reset_kill_switch();
    rig.kit.gauge.store(1, Ordering::Release);
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [1]);
    assert!(rig.sinks[0].dead().is_empty());
}

#[test]
fn a_kill_while_killed_and_a_reset_while_not_killed_change_nothing_more() {
    let kill = switch();
    let rig = rig_with_switch(false, &kill);
    rig.pool.reset_kill_switch();
    assert!(!kill.load(Ordering::Acquire));
    rig.pool.kill();
    rig.pool.kill();
    assert!(kill.load(Ordering::Acquire));
    rig.pool.reset_kill_switch();
    assert!(!kill.load(Ordering::Acquire));
    assert!(!rig.pool.is_complete());
}

#[test]
fn a_frame_with_its_own_switch_is_governed_by_it_killed_or_not() {
    let rig = rig_with_switch(false, &switch());
    let (own, own_kill) = rig.kit.frame_with_switch(1, timeline(9));
    rig.pool.offer(0, own).unwrap();
    rig.pool.kill();
    rig.request(0);
    assert!(
        rig.sinks[0].ids().is_empty(),
        "the pool's kill does not touch it"
    );
    let (other, _other_kill) = rig.kit.frame_with_switch(2, None);
    rig.pool.offer(0, other).unwrap();
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [2], "and it runs its body while killed");
    assert!(rig.sinks[0].dead().is_empty());
    rig.pool.reset_kill_switch();
    own_kill.store(true, Ordering::Release);
    rig.request(0);
    assert_eq!(rig.sinks[0].dead(), [1], "its own switch still kills it");
}

#[test]
fn a_frame_that_ran_in_one_pool_is_governed_by_the_pool_it_is_offered_to() {
    let first = rig_with_switch(false, &switch());
    let second = rig_with_switch(false, &switch());
    for id in [1, 2] {
        first.pool.offer(0, first.kit.frame(id, None)).unwrap();
    }
    first.request(0);
    let frames = first.sinks[0].take_kept();
    assert_eq!(frames.len(), 2);
    for frame in frames {
        second.pool.offer(0, frame).unwrap();
    }
    first.pool.kill();
    second.request(0);
    assert_eq!(second.sinks[0].ids(), [1, 2]);
    assert!(
        second.sinks[0].dead().is_empty(),
        "the first pool's kill does not reach them"
    );
    first.pool.reset_kill_switch();
    for id in [3, 4] {
        first.pool.offer(0, first.kit.frame(id, None)).unwrap();
    }
    first.request(0);
    for frame in first.sinks[0].take_kept() {
        second.pool.offer(0, frame).unwrap();
    }
    second.pool.kill();
    second.request(0);
    assert_eq!(
        second.sinks[0].dead(),
        [3, 4],
        "the second pool's kill does"
    );
}

#[test]
fn killing_one_frame_of_a_pool_leaves_its_other_frames_and_later_offers_running() {
    let kill = switch();
    let rig = rig_with_switch(false, &kill);
    rig.pool.offer(0, rig.kit.frame(1, None)).unwrap();
    rig.pool.offer(0, rig.kit.frame(2, timeline(9))).unwrap();
    rig.request(0);
    let mut frames = rig.sinks[0].take_kept();
    assert_eq!(frames.len(), 1);
    frames[0].kill();
    assert!(!frames[0].is_alive());
    assert!(
        !kill.load(Ordering::Acquire),
        "the pool's switch is not set"
    );
    rig.pool.offer(0, rig.kit.frame(3, None)).unwrap();
    rig.kit.gauge.store(9, Ordering::Release);
    rig.request(0);
    let mut ids = rig.sinks[0].ids();
    ids.sort_unstable();
    assert_eq!(ids, [1, 2, 3]);
    assert!(rig.sinks[0].dead().is_empty());
}

#[test]
fn a_kill_in_an_ordered_pool_releases_the_chain_and_frames_after_reset_kill_switch_follow_in_order()
{
    let rig = rig_with_switch(true, &switch());
    rig.pool.offer(0, rig.kit.frame(1, timeline(9))).unwrap();
    for id in [2, 3] {
        rig.pool.offer(0, rig.kit.frame(id, None)).unwrap();
    }
    rig.request(0);
    assert!(rig.sinks[0].ids().is_empty(), "the front holds the chain");
    rig.pool.kill();
    rig.request(0);
    assert_eq!(
        rig.sinks[0].dead(),
        [1, 2, 3],
        "the kill releases the chain"
    );
    rig.pool.reset_kill_switch();
    for id in [4, 5, 6] {
        rig.pool.offer(0, rig.kit.frame(id, None)).unwrap();
    }
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [1, 2, 3, 4, 5, 6]);
    assert_eq!(rig.sinks[0].dead(), [1, 2, 3]);
}

#[test]
fn an_offer_the_pool_refuses_hands_the_frame_back_without_the_pools_switch() {
    let rig = rig_with_switch(false, &switch());
    rig.pool.complete();
    let frame = rig.pool.offer(0, rig.kit.frame(1, None)).unwrap_err();
    assert!(frame.header().kill_switch().is_none());
}

fn ordered(partitions: usize) -> Rig {
    Rig::build(partitions, 1, |_, spec| spec.with_ordered())
}

#[test]
fn an_ordered_pool_holds_frames_behind_a_front_that_is_not_ready() {
    let rig = ordered(1);
    rig.pool.offer(0, rig.kit.frame(1, timeline(1))).unwrap();
    rig.pool.offer(0, rig.kit.frame(2, None)).unwrap();
    rig.request(0);
    assert!(
        rig.sinks[0].ids().is_empty(),
        "the ready frame waits behind the front"
    );
}

#[test]
fn an_ordered_front_that_is_not_ready_holds_only_its_own_partition() {
    let rig = ordered(2);
    rig.pool.offer(0, rig.kit.frame(1, timeline(1))).unwrap();
    rig.pool.offer(0, rig.kit.frame(2, None)).unwrap();
    rig.pool.offer(1, rig.kit.frame(3, None)).unwrap();
    rig.request(0);
    rig.request(1);
    assert!(rig.sinks[0].ids().is_empty());
    assert_eq!(rig.sinks[1].ids(), [3]);
}

#[test]
fn an_ordered_front_goes_out_once_ready_and_the_frames_behind_follow_in_offer_order() {
    let rig = ordered(1);
    rig.pool.offer(0, rig.kit.frame(1, timeline(1))).unwrap();
    for id in [2, 3] {
        rig.pool.offer(0, rig.kit.frame(id, None)).unwrap();
    }
    rig.request(0);
    assert!(
        rig.sinks[0].ids().is_empty(),
        "nothing goes out before the front is ready"
    );
    rig.kit.gauge.store(1, Ordering::Release);
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [1, 2, 3]);
}

#[test]
fn an_ordered_killed_front_goes_out_at_once_for_do_finally() {
    let rig = ordered(1);
    let (front, kill) = rig.kit.frame_with_switch(1, timeline(9));
    rig.pool.offer(0, front).unwrap();
    rig.pool.offer(0, rig.kit.frame(2, None)).unwrap();
    rig.request(0);
    assert!(rig.sinks[0].ids().is_empty(), "held while alive");
    kill.store(true, Ordering::Release);
    rig.request(0);
    assert_eq!(
        rig.sinks[0].ids(),
        [1, 2],
        "out although its marker is not reached"
    );
}

#[test]
fn an_ordered_pool_runs_the_readiness_check_while_its_front_waits() {
    let calls = Arc::new(AtomicU64::new(0));
    let rig = Rig::build(1, 1, |kit, spec| {
        let calls = calls.clone();
        let (gauge, events, serials, dropped) = (
            kit.gauge.clone(),
            kit.events.clone(),
            kit.serials.clone(),
            kit.dropped.clone(),
        );
        spec.with_ordered().with_readiness(move |_, _limit, emit| {
            calls.fetch_add(1, Ordering::SeqCst);
            let job = Job {
                id: 99,
                serial: serials.fetch_add(1, Ordering::SeqCst),
                wait: None,
                gauge: gauge.clone(),
                events: events.clone(),
                recycler: None,
                never_ready: false,
                dropped: dropped.clone(),
            };
            emit(TypedFrame::new(FrameHeader::new(99), job).into_box());
        })
    });
    rig.pool.offer(0, rig.kit.frame(1, timeline(1))).unwrap();
    rig.request(0);
    rig.request(0);
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    assert_eq!(rig.sinks[0].ids(), [99, 99]);
}

#[test]
fn an_ordered_pull_checks_the_front_before_the_callers_stop() {
    let rig = ordered(1);
    rig.pool.offer(0, rig.kit.frame(1, timeline(1))).unwrap();
    rig.pool.offer(0, rig.kit.frame(2, None)).unwrap();
    let source = &rig.pool.sources()[0];
    let mut pulled = Vec::new();
    let mut take = |frame: FrameBox| pulled.push(frame.header().id_hash());
    let mut asked = Vec::new();
    let mut never = |f: &FrameBox| {
        asked.push(f.header().id_hash());
        false
    };
    assert_eq!(source.pull(&mut take, &mut never, 10), 0);
    assert!(
        asked.is_empty(),
        "the caller's stop is not asked about a front that is not ready"
    );
    rig.kit.gauge.store(1, Ordering::Release);
    assert_eq!(source.pull(&mut take, &mut |_| false, 10), 2);
    assert_eq!(pulled, [1, 2]);
}

#[test]
fn an_ordered_front_with_no_wait_goes_out_at_once_even_when_it_says_not_ready() {
    let rig = ordered(1);
    let mut front = rig.kit.frame(1, None);
    front.never_ready = true;
    rig.pool.offer(0, front).unwrap();
    rig.pool.offer(0, rig.kit.frame(2, None)).unwrap();
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [1, 2]);
}

#[test]
fn an_ordered_readiness_check_that_readies_the_front_sends_it_and_the_frames_behind_in_one_request()
{
    let rig = Rig::build(1, 1, |kit, spec| {
        let gauge = kit.gauge.clone();
        spec.with_ordered()
            .with_readiness(move |_, _, _| gauge.store(1, Ordering::Release))
    });
    rig.pool.offer(0, rig.kit.frame(1, timeline(1))).unwrap();
    rig.pool.offer(0, rig.kit.frame(2, None)).unwrap();
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [1, 2]);
}

/// Records each pushed frame's id and whether it is `Other` (heterogeneous) vs `Job`.
struct TypedSink {
    pushed: Mutex<Vec<(u64, bool)>>,
    completes: AtomicU64,
}

impl TypedSink {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            pushed: Mutex::new(Vec::new()),
            completes: AtomicU64::new(0),
        })
    }

    fn take_pushed(&self) -> Vec<(u64, bool)> {
        std::mem::take(&mut *lock(&self.pushed))
    }
}

impl LatticeTerminal for TypedSink {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for TypedSink {
    fn push(&self, frame: FrameBox) {
        let id = frame.header().id_hash();
        let is_other = frame.is::<Other>();
        lock(&self.pushed).push((id, is_other));
    }

    fn on_complete(&self) {
        self.completes.fetch_add(1, Ordering::SeqCst);
    }

    fn on_error(&self, _error: Failure) {}
}

type DeadLetters = Arc<Mutex<Vec<(u64, DeadLetterReason)>>>;

fn dead_letter_fixture() -> (Arc<QueueIngestSink>, DeadLetterHandle, DeadLetters) {
    let sink = Arc::new(QueueIngestSink::new());
    Arc::new(DefaultExecutor::new()).input(sink.delegate());
    let received = Arc::new(Mutex::new(Vec::new()));
    let log = received.clone();
    let handle = DeadLetterHandle::new(sink.clone(), move |frame, reason| {
        log.lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push((frame.header().id_hash(), reason));
    });
    (sink, handle, received)
}

fn drain_dead_letters(sink: &QueueIngestSink) {
    sink.delegate().request(u64::MAX);
}

#[test]
fn standalone_work_source_refuses_invalid_chunk_size() {
    let clock = Clock::stepped(StepClock::new());
    let zero = WorkSource::<Job>::new(WorkSourceSpec::new(0, clock.clone()).with_chunk_size(0));
    assert!(matches!(zero, Err(WorkPoolError::ChunkSize(0))));
    let too_big = MAX_SIZE as usize + 1;
    let over = WorkSource::<Job>::new(WorkSourceSpec::new(0, clock).with_chunk_size(too_big));
    assert!(matches!(over, Err(WorkPoolError::ChunkSize(c)) if c == too_big));
}

#[test]
fn standalone_work_source_offer_pull_with_stop_request_and_close() {
    let kit = Kit::new();
    let clock = Clock::stepped(StepClock::new());
    let spec = WorkSourceSpec::new(1, clock)
        .with_partition(3)
        .with_chunk_size(4);
    let source = Arc::new(WorkSource::<Job>::new(spec).unwrap());
    assert_eq!(source.partition(), 3);
    assert!(!source.is_complete());

    for id in 1..=4 {
        source.offer(kit.frame(id, None)).unwrap();
    }

    // Zero demand is a no-op.
    assert_eq!(
        source.pull(&mut |_| panic!("no pull"), &mut |_| false, 0),
        0
    );

    // Pull with stop preserves FIFO order via drain_while and leaves the stopped frame in place.
    let mut pulled = Vec::new();
    let taken = source.pull(
        &mut |frame| pulled.push(frame.header().id_hash()),
        &mut |frame| frame.header().id_hash() == 3,
        10,
    );
    assert_eq!((taken, pulled), (2, vec![1, 2]));

    // Attach a downstream and drive remaining frames via request().
    let sink = Sink::new(&Trace::default());
    source.clone().add_downstream(sink.clone());
    source.request(1);
    assert_eq!(sink.ids(), [3]);
    source.request(u64::MAX);
    assert_eq!(sink.ids(), [3, 4]);

    // Close is idempotent, notifies downstream once, and refuses subsequent offers untouched.
    source.close();
    source.close();
    assert!(source.is_complete());
    assert_eq!(sink.completes.load(Ordering::SeqCst), 1);
    let refused = source.offer(kit.frame(5, None)).unwrap_err();
    assert_eq!(refused.id, 5);
    assert!(kit.seen.try_recv().is_err(), "no lifecycle method ran");
}

#[test]
fn standalone_work_source_request_pushes_via_default_executor_fast_receiver() {
    let kit = Kit::new();
    let clock = Clock::stepped(StepClock::new());
    let source = Arc::new(WorkSource::<Job>::new(WorkSourceSpec::new(0, clock)).unwrap());
    Arc::new(DefaultExecutor::new()).input(source.clone());

    source.offer(kit.frame(10, None)).unwrap();
    source.offer(kit.frame(11, None)).unwrap();
    source.request(2);

    let events: Vec<Ev> = kit.seen.try_iter().collect();
    assert_eq!(
        events,
        vec![Ev::Ran(10), Ev::Finally(10), Ev::Ran(11), Ev::Finally(11)]
    );
}

#[test]
fn readiness_receives_exact_remaining_limit_emits_heterogeneous_frames_and_skips_pull() {
    let kit = Kit::new();
    let clock = Clock::stepped(StepClock::new());
    let calls: Arc<Mutex<Vec<(usize, u64)>>> = Arc::new(Mutex::new(Vec::new()));
    let observed = calls.clone();
    let other_finals = Arc::new(AtomicU64::new(0));
    let other_id = Arc::new(AtomicU64::new(100));

    let spec = WorkSourceSpec::new(1, clock)
        .with_partition(2)
        .with_readiness(move |partition, limit, emit| {
            lock(&observed).push((partition, limit));
            if limit > 0 {
                let id = other_id.fetch_add(1, Ordering::SeqCst);
                let frame = TypedFrame::new(FrameHeader::new(id), Other(other_finals.clone()));
                emit(frame.into_box());
            }
        });
    let source = Arc::new(WorkSource::<Job>::new(spec).unwrap());
    let sink = TypedSink::new();
    source.clone().add_downstream(sink.clone());

    // Defer two frames on timeline 0 (markers 1 and 2).
    source.offer(kit.frame(1, timeline(1))).unwrap();
    source.offer(kit.frame(2, timeline(2))).unwrap();
    source.request(10);
    assert_eq!(lock(&calls).as_slice(), &[(2, 10)]);
    assert_eq!(sink.take_pushed(), vec![(100, true)]);
    lock(&calls).clear();

    // Ready both deferred frames and request(2): deferred satisfies all demand (limit == 0), so
    // readiness must NOT run.
    kit.gauge.store(2, Ordering::Release);
    source.offer(kit.frame(40, None)).unwrap();
    source.request(2);
    assert!(
        lock(&calls).is_empty(),
        "readiness must not run when deferred already met demand"
    );
    assert_eq!(sink.take_pushed(), vec![(1, false), (2, false)]);

    // Pull must NEVER invoke readiness even with remaining demand and empty deferred heaps.
    let mut pulled = Vec::new();
    let taken = source.pull(
        &mut |frame| pulled.push(frame.header().id_hash()),
        &mut |_| false,
        5,
    );
    assert_eq!((taken, pulled), (1, vec![40]));
    assert!(lock(&calls).is_empty(), "pull must never run readiness");

    // Defer two more frames (markers 3 and 4), then ready them and offer two queued frames.
    source.offer(kit.frame(3, timeline(3))).unwrap();
    source.offer(kit.frame(4, timeline(4))).unwrap();
    source.request(10);
    sink.take_pushed();
    lock(&calls).clear();

    kit.gauge.store(4, Ordering::Release);
    source.offer(kit.frame(50, None)).unwrap();
    source.offer(kit.frame(51, None)).unwrap();

    // request(3): 2 deferred frames leave limit = 1 for readiness, which emits 1 heterogeneous
    // `Other` FrameBox, meeting demand = 3 so queued frames (50, 51) remain queued.
    source.request(3);
    assert_eq!(lock(&calls).as_slice(), &[(2, 1)]);
    assert_eq!(
        sink.take_pushed(),
        vec![(3, false), (4, false), (102, true)]
    );
    lock(&calls).clear();

    // Next request(4): 0 deferred -> limit = 4 -> readiness emits 1 `Other`, then queued 50 and 51.
    source.request(4);
    assert_eq!(lock(&calls).as_slice(), &[(2, 4)]);
    assert_eq!(
        sink.take_pushed(),
        vec![(103, true), (50, false), (51, false)]
    );
}

#[test]
fn work_source_close_drains_alive_frames_to_dead_letters_and_drops_dead_ones_plainly() {
    let kit = Kit::new();
    let clock = Clock::stepped(StepClock::new());
    let (dl_sink, dl_handle, dl_received) = dead_letter_fixture();
    let (_dl_sink2, dl_handle2, _) = dead_letter_fixture();

    let source = Arc::new(WorkSource::<Job>::new(WorkSourceSpec::new(1, clock)).unwrap());
    assert!(source.set_dead_letters(dl_handle).is_ok());
    assert!(
        source.set_dead_letters(dl_handle2).is_err(),
        "second set_dead_letters must return Err(handle)"
    );
    let sink = Sink::new(&Trace::default());
    source.clone().add_downstream(sink);

    // Move two frames into deferred (1 stays alive, 2 is killed after deferring).
    let (deferred_alive, _) = kit.frame_with_switch(1, timeline(5));
    let (deferred_dead, kill_deferred) = kit.frame_with_switch(2, timeline(6));
    source.offer(deferred_alive).unwrap();
    source.offer(deferred_dead).unwrap();
    source.request(10);
    kill_deferred.store(true, Ordering::Release);

    // Leave two frames queued in incoming (3 stays alive, 4 is killed before close).
    let (queued_alive, _) = kit.frame_with_switch(3, None);
    let (queued_dead, kill_queued) = kit.frame_with_switch(4, None);
    source.offer(queued_alive).unwrap();
    source.offer(queued_dead).unwrap();
    kill_queued.store(true, Ordering::Release);

    source.close();

    // Stranded ran for all four; no execute/do_finally ran; dead frames dropped immediately.
    assert_eq!(stranded_ids(&kit), [1, 2, 3, 4]);
    assert_eq!(
        kit.dropped.load(Ordering::SeqCst),
        2,
        "only the two dead frames dropped plainly on close"
    );

    drain_dead_letters(&dl_sink);
    let mut got = lock(&dl_received).clone();
    got.sort_by_key(|(id, _)| *id);
    assert_eq!(
        got,
        vec![
            (1, DeadLetterReason::SourceDropped),
            (3, DeadLetterReason::SourceDropped),
        ]
    );
    assert_eq!(
        kit.dropped.load(Ordering::SeqCst),
        4,
        "alive frames dropped after dead-letter handler finished"
    );
    assert!(kit.seen.try_recv().is_err(), "no frame finalizer ran");
}

#[test]
fn work_source_drop_without_close_drains_alive_frames_to_dead_letters() {
    let kit = Kit::new();
    let clock = Clock::stepped(StepClock::new());
    let (dl_sink, dl_handle, dl_received) = dead_letter_fixture();

    let source =
        WorkSource::<Job>::new(WorkSourceSpec::new(0, clock).with_dead_letters(dl_handle)).unwrap();
    let (alive, _) = kit.frame_with_switch(10, None);
    let (dead, kill_dead) = kit.frame_with_switch(11, None);
    kill_dead.store(true, Ordering::Release);
    source.offer(alive).unwrap();
    source.offer(dead).unwrap();

    drop(source);

    assert_eq!(stranded_ids(&kit), [10, 11]);
    assert_eq!(kit.dropped.load(Ordering::SeqCst), 1);

    drain_dead_letters(&dl_sink);
    assert_eq!(
        *lock(&dl_received),
        vec![(10, DeadLetterReason::SourceDropped)]
    );
    assert_eq!(kit.dropped.load(Ordering::SeqCst), 2);
    assert!(kit.seen.try_recv().is_err(), "no frame finalizer ran");
}

#[test]
fn work_pool_spec_with_dead_letters_forwards_held_frames_from_all_partitions() {
    let kit = Kit::new();
    let clock = Clock::stepped(StepClock::new());
    let (dl_sink, dl_handle, dl_received) = dead_letter_fixture();

    let pool = WorkPool::unattached(kit.spec(2, 0, clock).with_dead_letters(dl_handle)).unwrap();
    pool.offer(0, kit.frame(20, None)).unwrap();
    pool.offer(1, kit.frame(21, None)).unwrap();
    pool.complete();

    drain_dead_letters(&dl_sink);
    let mut got = lock(&dl_received).clone();
    got.sort_by_key(|(id, _)| *id);
    assert_eq!(
        got,
        vec![
            (20, DeadLetterReason::SourceDropped),
            (21, DeadLetterReason::SourceDropped),
        ]
    );
}

#[test]
fn tracked_work_pool_admit_retire_live_complete_gracefully_and_offer() {
    let kit = Kit::new();
    let clock = Clock::stepped(StepClock::new());
    let tracked = TrackedWorkPool::new(WorkPool::unattached(kit.spec(2, 0, clock)).unwrap());

    assert_eq!(tracked.live(), 0);
    assert!(!tracked.is_complete());
    assert!(tracked.admit());
    assert!(tracked.admit());
    assert_eq!(tracked.live(), 2);

    let frame_a = tracked.take_frame(1);
    tracked.offer(0, frame_a).unwrap();
    tracked.offer_by_hash(routed(&kit, 2, 1 << 63)).unwrap();
    assert_eq!(tracked.sources().len(), 2);

    // Graceful completion refuses new admits but keeps the pool open until live reaches 0.
    tracked.complete_gracefully();
    tracked.complete_gracefully();
    assert!(!tracked.admit());
    assert!(!tracked.is_complete());
    assert_eq!(tracked.live(), 2);

    // Existing live units can still offer frames before retiring.
    tracked.offer(1, kit.frame(3, None)).unwrap();

    assert!(tracked.retire());
    assert_eq!(tracked.live(), 1);
    assert!(!tracked.is_complete());

    assert!(tracked.retire());
    assert_eq!(tracked.live(), 0);
    // Queued frames keep the pool open until drained and visited empty.
    assert!(!tracked.is_complete());

    let mut pulled = Vec::new();
    for source in tracked.sources() {
        source.pull(
            &mut |frame| pulled.push(frame.downcast_ref::<Job>().unwrap().id),
            &mut |_| false,
            u64::MAX,
        );
        // Second visit finds the partition empty and ends it.
        assert_eq!(
            source.pull(&mut |_| panic!("expected empty"), &mut |_| false, u64::MAX),
            0
        );
    }
    pulled.sort_unstable();
    assert_eq!(pulled, [1, 2, 3]);
    assert!(tracked.is_complete());
    assert!(tracked.sources().iter().all(|s| s.is_complete()));

    // Graceful completion on an idle pool refuses new admits and completes on the first empty visit.
    let idle = TrackedWorkPool::new(
        WorkPool::unattached(kit.spec(1, 0, Clock::stepped(StepClock::new()))).unwrap(),
    );
    idle.complete_gracefully();
    assert!(!idle.admit());
    assert!(!idle.is_complete());
    assert_eq!(
        idle.sources()[0].pull(&mut |_| panic!("expected empty"), &mut |_| false, u64::MAX),
        0
    );
    assert!(idle.is_complete());
    assert!(!idle.admit());
}

#[test]
fn tracked_work_pool_strand_and_frame_sink_send_refused_alive_frames_to_dead_letters() {
    let kit = Kit::new();
    let clock = Clock::stepped(StepClock::new());
    let (dl_sink, dl_handle, dl_received) = dead_letter_fixture();
    let (_dl_sink2, dl_handle2, _) = dead_letter_fixture();

    let tracked = TrackedWorkPool::new(WorkPool::unattached(kit.spec(1, 0, clock)).unwrap());
    assert!(tracked.set_dead_letters(dl_handle).is_ok());
    assert!(tracked.set_dead_letters(dl_handle2).is_err());

    tracked.complete();
    assert!(!tracked.admit());

    // FrameSink::offer on a completed pool strands alive frames to the dead-letter handle.
    let sink: &dyn FrameSink = &tracked;
    sink.offer(kit.frame(7, None).into_box()).unwrap();
    tracked.strand(kit.frame(8, None).into_box());

    // Dead frames passed to strand are leaked without dropping on the calling thread and not
    // sent to the dead-letter handle.
    let (dead, kill) = kit.frame_with_switch(9, None);
    kill.store(true, Ordering::Release);
    tracked.strand(dead.into_box());
    assert_eq!(kit.dropped.load(Ordering::SeqCst), 0);

    drain_dead_letters(&dl_sink);
    let mut got = lock(&dl_received).clone();
    got.sort_by_key(|(id, _)| *id);
    assert_eq!(
        got,
        vec![
            (7, DeadLetterReason::SourceCompleted),
            (8, DeadLetterReason::SourceCompleted),
        ]
    );
}

#[test]
fn host_completion_park_is_done_and_is_failed_cover_both_orders_and_drop() {
    // Park before fire.
    let (completion, fire) = HostCompletion::new();
    assert!(!completion.is_done());
    assert!(!completion.is_failed());
    let seen = Arc::new(Mutex::new(Vec::new()));
    let record = seen.clone();
    completion.park(move |failed| lock(&record).push(failed));
    assert!(lock(&seen).is_empty(), "must not run before fire");
    fire.fire();
    assert!(completion.is_done());
    assert!(!completion.is_failed());
    assert_eq!(*lock(&seen), vec![false]);

    // Park after fire runs immediately with failed == false.
    let late = Arc::new(Mutex::new(Vec::new()));
    let record_late = late.clone();
    completion.park(move |failed| lock(&record_late).push(failed));
    assert_eq!(*lock(&late), vec![false]);

    // Dropped HostFire signals failed == true to both pre-parked and post-parked waiters.
    let (failed_completion, dropped_fire) = HostCompletion::new();
    let outcomes = Arc::new(Mutex::new(Vec::new()));
    let record_pre = outcomes.clone();
    failed_completion.park(move |failed| lock(&record_pre).push(failed));
    assert!(lock(&outcomes).is_empty());
    drop(dropped_fire);
    assert!(failed_completion.is_done());
    assert!(failed_completion.is_failed());
    assert_eq!(*lock(&outcomes), vec![true]);

    let record_post = outcomes.clone();
    failed_completion.park(move |failed| lock(&record_post).push(failed));
    assert_eq!(*lock(&outcomes), vec![true, true]);
}

#[test]
fn retire_slot_rearm_public_api_resets_arrived_and_status() {
    let slot = RetireSlot::new();
    assert!(!slot.arrived());
    assert_eq!(slot.status(), None);
    slot.arrive(-5);
    assert!(slot.arrived());
    assert_eq!(slot.status(), Some(-5));
    slot.rearm();
    assert!(!slot.arrived());
    assert_eq!(slot.status(), None);
    slot.arrive(0);
    assert!(slot.arrived());
    assert_eq!(slot.status(), Some(0));
}

#[derive(Debug)]
struct DomainTimeline {
    id: QueueId,
    domain: Arc<FailureDomain>,
}

impl Timeline for DomainTimeline {
    fn id(&self) -> QueueId {
        self.id
    }

    fn completed(&self) -> u64 {
        0
    }

    fn name(&self) -> &str {
        "domain-timeline"
    }

    fn failure_domain(&self) -> Option<Arc<FailureDomain>> {
        Some(self.domain.clone())
    }
}

#[test]
fn failure_domain_declare_dead_and_is_dead_public_api() {
    let domain = FailureDomain::new();
    let pool = LanePool::new(vec![Arc::new(DomainTimeline {
        id: QueueId::next(),
        domain: domain.clone(),
    })])
    .unwrap();
    assert!(!domain.is_dead());
    assert!(!pool.is_dead());

    domain.declare_dead();
    domain.declare_dead();
    assert!(domain.is_dead());
    assert!(pool.is_dead());
}

#[test]
fn tracked_work_pool_frame_sink_refuses_wrong_type_and_bad_timeline_untouched_and_strands_only_completed_partition()
 {
    let kit = Kit::new();
    let clock = Clock::stepped(StepClock::new());
    let (dl_sink, dl_handle, dl_received) = dead_letter_fixture();
    let tracked = TrackedWorkPool::new(WorkPool::unattached(kit.spec(2, 1, clock)).unwrap());
    tracked.set_dead_letters(dl_handle).unwrap();
    let sink: &dyn FrameSink = &tracked;

    // Wrong frame type on an open pool returns Err untouched without stranding or leaking.
    let other_finals = Arc::new(AtomicU64::new(0));
    let other = TypedFrame::new(FrameHeader::new(9), Other(other_finals.clone())).into_box();
    let back = sink.offer(other).unwrap_err();
    assert!(back.is::<Other>());
    assert_eq!(other_finals.load(Ordering::SeqCst), 0);
    drop(back);

    // Out-of-range timeline on an open pool returns Err untouched without stranding or leaking.
    let bad_wait = Some(Wait::Timeline {
        timeline: 1,
        marker: 0,
    });
    let mut bad_frame = kit.frame(11, bad_wait);
    *bad_frame.header_mut() = FrameHeader::new(0);
    let back = sink.offer(bad_frame.into_box()).unwrap_err();
    assert_eq!(back.downcast_ref::<Job>().unwrap().id, 11);
    assert_eq!(kit.dropped.load(Ordering::SeqCst), 0);
    drop(back);
    assert_eq!(kit.dropped.load(Ordering::SeqCst), 1);

    drain_dead_letters(&dl_sink);
    assert!(
        lock(&dl_received).is_empty(),
        "nothing stranded on open pool"
    );

    // Partial completion: close partition 0 only while partition 1 stays open.
    tracked.sources()[0].close();
    assert!(!tracked.is_complete(), "partition 1 is still open");

    // Frame routed to closed partition 0 is stranded even though the pool is only half-complete.
    let mut to_closed = kit.frame(20, None);
    *to_closed.header_mut() = FrameHeader::new(0);
    sink.offer(to_closed.into_box()).unwrap();

    // Frame routed to open partition 1 is accepted normally.
    let mut to_open = kit.frame(21, None);
    *to_open.header_mut() = FrameHeader::new(u64::MAX);
    sink.offer(to_open.into_box()).unwrap();

    // Bad-timeline frame routed to open partition 1 is still refused untouched.
    let mut bad_on_open = kit.frame(22, bad_wait);
    *bad_on_open.header_mut() = FrameHeader::new(u64::MAX);
    let back = sink.offer(bad_on_open.into_box()).unwrap_err();
    assert_eq!(back.downcast_ref::<Job>().unwrap().id, 22);
    drop(back);

    // Wrong frame type even when targeting a closed partition returns Err untouched.
    let other_closed = TypedFrame::new(FrameHeader::new(0), Other(other_finals.clone())).into_box();
    let back = sink.offer(other_closed).unwrap_err();
    assert!(back.is::<Other>());
    drop(back);

    drain_dead_letters(&dl_sink);
    assert_eq!(
        *lock(&dl_received),
        vec![(0, DeadLetterReason::SourceCompleted)]
    );

    let mut pulled_open = Vec::new();
    tracked.sources()[1].pull(
        &mut |frame| pulled_open.push(frame.downcast_ref::<Job>().unwrap().id),
        &mut |_| false,
        10,
    );
    assert_eq!(pulled_open, vec![21]);
}

#[test]
fn tracked_work_pool_unmatched_retire_is_refused_without_changing_state() {
    let kit = Kit::new();
    let clock = Clock::stepped(StepClock::new());
    let tracked = TrackedWorkPool::new(WorkPool::unattached(kit.spec(1, 0, clock)).unwrap());

    // Open pool with live == 0: the refusal moves no count and completes nothing.
    assert!(!tracked.retire(), "unmatched retire must be refused");
    assert_eq!(tracked.live(), 0);
    assert!(!tracked.is_complete());
    assert!(tracked.admit(), "pool must still accept admits");
    assert_eq!(tracked.live(), 1);
    assert!(tracked.retire());
    assert_eq!(tracked.live(), 0);
    assert!(!tracked.retire(), "a second retire has no admit left");
    assert_eq!(tracked.live(), 0);

    // Gracefully completed pool with REFUSING set and live == 0: an unmatched retire must not
    // flip REFUSING or wrap live().
    tracked.complete_gracefully();
    assert!(!tracked.admit());
    assert!(
        !tracked.retire(),
        "unmatched retire while draining must be refused"
    );
    assert_eq!(tracked.live(), 0);
    assert_eq!(
        tracked.sources()[0].pull(&mut |_| {}, &mut |_| false, u64::MAX),
        0
    );
    assert!(tracked.is_complete());
    assert!(
        !tracked.retire(),
        "unmatched retire after complete must be refused"
    );
    assert_eq!(tracked.live(), 0);
    assert!(tracked.is_complete());
    assert!(!tracked.admit(), "REFUSING bit must remain set");
}

#[test]
fn tracked_work_pool_unmatched_retire_before_graceful_completion_still_completes_on_last_retire() {
    let kit = Kit::new();
    let clock = Clock::stepped(StepClock::new());
    let tracked = TrackedWorkPool::new(WorkPool::unattached(kit.spec(1, 0, clock)).unwrap());

    assert!(!tracked.retire());
    assert!(tracked.admit());
    tracked.complete_gracefully();
    assert!(!tracked.is_complete());
    assert!(tracked.retire());
    assert_eq!(
        tracked.sources()[0].pull(&mut |_| {}, &mut |_| false, u64::MAX),
        0
    );
    assert!(tracked.is_complete());
    assert!(!tracked.retire());
    assert_eq!(tracked.live(), 0);
}

struct DropCount(Arc<AtomicU64>);

impl Drop for DropCount {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

#[test]
fn host_completion_panicking_park_callback_wakes_other_waiters_frees_nodes_and_never_aborts_on_drop()
 {
    // 1. Panicking callback on fire(): remaining waiters still run and all closures drop.
    let (completion, fire) = HostCompletion::new();
    let ran = Arc::new(Mutex::new(Vec::new()));
    let drops = Arc::new(AtomicU64::new(0));
    {
        let (r, g) = (ran.clone(), DropCount(drops.clone()));
        completion.park(move |failed| {
            let _guard = g;
            lock(&r).push((1u32, failed));
        });
    }
    {
        let g = DropCount(drops.clone());
        completion.park(move |_failed| {
            let _guard = g;
            panic!("waiter 2 panicked on fire");
        });
    }
    {
        let (r, g) = (ran.clone(), DropCount(drops.clone()));
        completion.park(move |failed| {
            let _guard = g;
            lock(&r).push((3u32, failed));
        });
    }
    fire.fire();
    assert!(completion.is_done());
    assert!(!completion.is_failed());
    let mut got = lock(&ran).clone();
    got.sort_by_key(|(id, _)| *id);
    assert_eq!(got, vec![(1, false), (3, false)]);
    assert_eq!(drops.load(Ordering::SeqCst), 3, "every parked node freed");

    // 2. Panicking callback on drop(fire): remaining waiters still run and all closures drop.
    let (completion, fire) = HostCompletion::new();
    let ran = Arc::new(Mutex::new(Vec::new()));
    let drops = Arc::new(AtomicU64::new(0));
    {
        let (r, g) = (ran.clone(), DropCount(drops.clone()));
        completion.park(move |failed| {
            let _guard = g;
            lock(&r).push((1u32, failed));
        });
    }
    {
        let g = DropCount(drops.clone());
        completion.park(move |_failed| {
            let _guard = g;
            panic!("waiter 2 panicked on drop");
        });
    }
    {
        let (r, g) = (ran.clone(), DropCount(drops.clone()));
        completion.park(move |failed| {
            let _guard = g;
            lock(&r).push((3u32, failed));
        });
    }
    drop(fire);
    assert!(completion.is_done());
    assert!(completion.is_failed());
    let mut got = lock(&ran).clone();
    got.sort_by_key(|(id, _)| *id);
    assert_eq!(got, vec![(1, true), (3, true)]);
    assert_eq!(drops.load(Ordering::SeqCst), 3, "every parked node freed");

    // 3. Panicking callback during drop(fire) while already unwinding must not abort the process.
    let (completion, fire) = HostCompletion::new();
    let ran = Arc::new(Mutex::new(Vec::new()));
    let drops = Arc::new(AtomicU64::new(0));
    {
        let (r, g) = (ran.clone(), DropCount(drops.clone()));
        completion.park(move |failed| {
            let _guard = g;
            lock(&r).push((1u32, failed));
        });
    }
    {
        let g = DropCount(drops.clone());
        completion.park(move |_failed| {
            let _guard = g;
            panic!("waiter 2 panicked during unwind drop");
        });
    }
    let unwound = catch_unwind(AssertUnwindSafe(move || {
        let _held = fire;
        panic!("outer unwind");
    }));
    assert!(unwound.is_err());
    assert!(completion.is_done());
    assert!(completion.is_failed());
    assert_eq!(*lock(&ran), vec![(1, true)]);
    assert_eq!(drops.load(Ordering::SeqCst), 2, "every parked node freed");
}

/// A callback that records how many frames had been dropped when it ran, and how often it ran.
fn seeing_drops(dropped: &Gauge, seen: &Gauge, runs: &Gauge) -> Box<dyn FnOnce() + Send> {
    let (dropped, seen, runs) = (dropped.clone(), seen.clone(), runs.clone());
    Box::new(move || {
        seen.store(dropped.load(Ordering::SeqCst), Ordering::SeqCst);
        runs.fetch_add(1, Ordering::SeqCst);
    })
}

fn gauge() -> Gauge {
    Arc::new(AtomicU64::new(0))
}

#[test]
fn work_source_fires_after_it_dropped_what_it_held_and_at_once_when_registered_late() {
    let rig = rig_holding_frames();
    let source = rig.pool.sources()[0].clone();
    let (seen, runs) = (gauge(), gauge());
    assert!(
        source
            .on_complete(seeing_drops(&rig.kit.dropped, &seen, &runs))
            .is_ok()
    );
    assert_eq!(
        runs.load(Ordering::SeqCst),
        0,
        "an offer is not a completion"
    );
    source.complete();
    assert_eq!(runs.load(Ordering::SeqCst), 1);
    assert_eq!(seen.load(Ordering::SeqCst), 3, "its three frames were gone");
    source.complete();
    source.close();
    assert_eq!(runs.load(Ordering::SeqCst), 1, "never twice");
    let late = gauge();
    assert!(
        source
            .on_complete(seeing_drops(&rig.kit.dropped, &seen, &late))
            .is_ok()
    );
    assert_eq!(late.load(Ordering::SeqCst), 1, "registered after: at once");
}

#[test]
fn work_source_drops_what_it_held_before_the_callback_when_the_receiver_panics() {
    let rig = rig_holding_frames();
    let source = rig.pool.sources()[0].clone();
    rig.sinks[0].panics.store(true, Ordering::SeqCst);
    let (seen, runs) = (gauge(), gauge());
    assert!(
        source
            .on_complete(seeing_drops(&rig.kit.dropped, &seen, &runs))
            .is_ok()
    );
    source.complete();
    assert_eq!(runs.load(Ordering::SeqCst), 1, "exactly once");
    assert_eq!(seen.load(Ordering::SeqCst), 3, "its three frames were gone");
}

struct CloseAndPanicSink {
    source: Weak<WorkSource<Job>>,
    seen: Mutex<Vec<u64>>,
    completes: AtomicU64,
}

impl LatticeTerminal for CloseAndPanicSink {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for CloseAndPanicSink {
    fn push(&self, frame: FrameBox) {
        lock(&self.seen).push(frame.header().id_hash());
        self.source.upgrade().unwrap().complete();
        panic_any(42_u64);
    }

    fn on_complete(&self) {
        self.completes.fetch_add(1, Ordering::SeqCst);
    }

    fn on_error(&self, _error: Failure) {}
}

fn source_holding_queued_and_deferred_frames(kit: &Kit) -> Arc<WorkSource<Job>> {
    let clock = Clock::stepped(StepClock::new());
    let source = Arc::new(WorkSource::new(WorkSourceSpec::new(1, clock)).unwrap());
    source.offer(kit.frame(1, timeline(9))).unwrap();
    assert_eq!(
        source.pull(&mut |_| panic!("timeline pending"), &mut |_| false, 1),
        0
    );
    source.offer(kit.frame(2, None)).unwrap();
    source.offer(kit.frame(3, None)).unwrap();
    source
}

#[test]
fn work_source_finishes_close_when_push_receiver_unwinds() {
    let kit = Kit::new();
    let source = source_holding_queued_and_deferred_frames(&kit);
    let sink = Arc::new(CloseAndPanicSink {
        source: Arc::downgrade(&source),
        seen: Mutex::new(Vec::new()),
        completes: AtomicU64::new(0),
    });
    source.clone().add_downstream(sink.clone());
    let (seen, runs) = (gauge(), gauge());
    assert!(
        source
            .on_complete(seeing_drops(&kit.dropped, &seen, &runs))
            .is_ok()
    );

    let panic = catch_unwind(AssertUnwindSafe(|| source.request(3))).unwrap_err();
    assert_eq!(panic.downcast_ref::<u64>(), Some(&42));
    assert_eq!(*lock(&sink.seen), [2]);
    assert_eq!(stranded_ids(&kit), [1, 3]);
    assert_eq!(seen.load(Ordering::SeqCst), 3);
    assert_eq!(runs.load(Ordering::SeqCst), 1);
    assert_eq!(sink.completes.load(Ordering::SeqCst), 1);

    source.request(3);
    source.complete();
    assert_eq!(*lock(&sink.seen), [2]);
    assert_eq!(runs.load(Ordering::SeqCst), 1);
    assert_eq!(sink.completes.load(Ordering::SeqCst), 1);
}

#[test]
fn work_source_finishes_close_when_pull_consumer_unwinds() {
    let kit = Kit::new();
    let source = source_holding_queued_and_deferred_frames(&kit);
    let (seen, runs) = (gauge(), gauge());
    assert!(
        source
            .on_complete(seeing_drops(&kit.dropped, &seen, &runs))
            .is_ok()
    );

    let mut pulled = Vec::new();
    let panic = catch_unwind(AssertUnwindSafe(|| {
        source.pull(
            &mut |frame| {
                pulled.push(frame.header().id_hash());
                source.complete();
                panic_any(42_u64);
            },
            &mut |_| false,
            3,
        );
    }))
    .unwrap_err();
    assert_eq!(panic.downcast_ref::<u64>(), Some(&42));
    assert_eq!(pulled, [2]);
    assert_eq!(stranded_ids(&kit), [1, 3]);
    assert_eq!(seen.load(Ordering::SeqCst), 3);
    assert_eq!(runs.load(Ordering::SeqCst), 1);

    assert_eq!(
        source.pull(&mut |_| panic!("source closed"), &mut |_| false, 3),
        0
    );
    source.complete();
    assert_eq!(runs.load(Ordering::SeqCst), 1);
}

#[test]
fn a_panicking_pool_callback_does_not_delay_the_sources_own_callback() {
    let rig = Rig::new(1, 0);
    assert!(
        rig.pool
            .on_complete(Box::new(|| panic!("pool callback failed")))
            .is_ok()
    );
    let source = rig.pool.sources()[0].clone();
    let (seen, runs) = (gauge(), gauge());
    assert!(
        source
            .on_complete(seeing_drops(&rig.kit.dropped, &seen, &runs))
            .is_ok()
    );
    source.complete();
    assert_eq!(runs.load(Ordering::SeqCst), 1, "the source's own ran");
}

#[test]
fn work_source_with_a_visit_in_flight_fires_when_the_visit_has_released_the_rest() {
    let rig = rig_holding_frames();
    let source = rig.pool.sources()[0].clone();
    let (seen, runs) = (gauge(), gauge());
    assert!(
        source
            .on_complete(seeing_drops(&rig.kit.dropped, &seen, &runs))
            .is_ok()
    );
    let visited = source.clone();
    let (inside, entered) = channel();
    let (leave, leaving) = channel::<()>();
    let mut delivered = Vec::new();
    let held = &mut delivered;
    std::thread::scope(|scope| {
        let leave = leave;
        scope.spawn(move || {
            visited.pull(
                &mut |frame| {
                    held.push(frame);
                    inside.send(()).unwrap();
                    leaving
                        .recv_timeout(HANG)
                        .expect("the test never let the visit end");
                },
                &mut |_| false,
                1,
            );
        });
        entered
            .recv_timeout(HANG)
            .expect("the visit delivered a frame");
        source.complete();
        assert_eq!(
            runs.load(Ordering::SeqCst),
            0,
            "the visit still holds the rest"
        );
        leave.send(()).unwrap();
    });
    assert_eq!(runs.load(Ordering::SeqCst), 1, "the visit's exit fired it");
    assert_eq!(
        seen.load(Ordering::SeqCst),
        2,
        "the rest was dropped first, not the delivered frame"
    );
    drop(delivered);
}

#[test]
fn work_pool_fires_once_after_every_source_dropped_what_it_held() {
    let rig = rig_holding_frames();
    let (seen, runs) = (gauge(), gauge());
    assert!(
        rig.pool
            .on_complete(seeing_drops(&rig.kit.dropped, &seen, &runs))
            .is_ok()
    );
    rig.pool.sources()[0].complete();
    assert_eq!(
        runs.load(Ordering::SeqCst),
        0,
        "one partition is still open"
    );
    rig.pool.sources()[1].complete();
    assert_eq!(runs.load(Ordering::SeqCst), 1);
    assert_eq!(seen.load(Ordering::SeqCst), 4, "every frame was gone");
    rig.pool.complete();
    assert_eq!(runs.load(Ordering::SeqCst), 1, "never twice");
}

#[test]
fn work_pool_refuses_a_second_registration_and_hands_the_callback_back() {
    let rig = Rig::new(2, 1);
    let (seen, runs) = (gauge(), gauge());
    assert!(
        rig.pool
            .on_complete(seeing_drops(&rig.kit.dropped, &seen, &runs))
            .is_ok()
    );
    let spare = gauge();
    let refused = rig
        .pool
        .on_complete(seeing_drops(&rig.kit.dropped, &seen, &spare))
        .expect_err("the pool holds one");
    assert_eq!(spare.load(Ordering::SeqCst), 0, "it did not run");
    rig.pool.complete();
    assert_eq!(runs.load(Ordering::SeqCst), 1);
    refused();
    assert_eq!(spare.load(Ordering::SeqCst), 1, "it came back whole");
}

#[test]
fn work_pool_registration_leaves_every_source_registration_free() {
    let rig = Rig::new(2, 1);
    let (seen, on_second, on_pool, on_first) = (gauge(), gauge(), gauge(), gauge());
    assert!(
        rig.pool.sources()[1]
            .on_complete(seeing_drops(&rig.kit.dropped, &seen, &on_second))
            .is_ok()
    );
    assert!(
        rig.pool
            .on_complete(seeing_drops(&rig.kit.dropped, &seen, &on_pool))
            .is_ok()
    );
    assert!(
        rig.pool.sources()[0]
            .on_complete(seeing_drops(&rig.kit.dropped, &seen, &on_first))
            .is_ok(),
        "the pool took no source's slot"
    );
    rig.pool.sources()[1].complete();
    assert_eq!(on_second.load(Ordering::SeqCst), 1);
    assert_eq!(on_pool.load(Ordering::SeqCst), 0, "a source is still open");
    rig.pool.sources()[0].complete();
    assert_eq!(on_first.load(Ordering::SeqCst), 1);
    assert_eq!(on_pool.load(Ordering::SeqCst), 1, "every source released");
}

/// A pool callback that records how many frames the sink had been handed when it ran, and how often it ran.
fn seeing_handed_out(sink: &Arc<Sink>, seen: &Gauge, runs: &Gauge) -> Box<dyn FnOnce() + Send> {
    let (sink, seen, runs) = (sink.clone(), seen.clone(), runs.clone());
    Box::new(move || {
        seen.store(sink.ids().len() as u64, Ordering::SeqCst);
        runs.fetch_add(1, Ordering::SeqCst);
    })
}

#[test]
fn a_graceful_close_serves_every_queued_frame_then_ends_on_an_empty_visit_and_fires_once() {
    let rig = Rig::new(1, 0);
    let (seen, runs) = (gauge(), gauge());
    assert!(
        rig.pool
            .on_complete(seeing_handed_out(&rig.sinks[0], &seen, &runs))
            .is_ok()
    );
    for id in 1..=3 {
        rig.pool.offer(0, rig.kit.frame(id, None)).unwrap();
    }
    rig.pool.complete_gracefully();
    rig.pool.complete_gracefully();
    assert!(!rig.pool.is_complete(), "asking does not end it");
    rig.pool.sources()[0].request(2);
    assert_eq!(
        rig.sinks[0].ids(),
        [1, 2],
        "the visit served what it was asked"
    );
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [1, 2, 3]);
    assert_eq!(
        runs.load(Ordering::SeqCst),
        0,
        "the last visit still delivered"
    );
    rig.request(0);
    assert_eq!(runs.load(Ordering::SeqCst), 1, "the count reached zero");
    assert_eq!(
        seen.load(Ordering::SeqCst),
        3,
        "after the last frame went out"
    );
    assert_eq!(rig.sinks[0].completes.load(Ordering::SeqCst), 1);
    assert!(rig.pool.is_complete());
    rig.request(0);
    rig.pool.complete_gracefully();
    assert_eq!(runs.load(Ordering::SeqCst), 1, "never twice");
    assert!(stranded_ids(&rig.kit).is_empty(), "nothing was let go");
}

#[test]
fn a_graceful_close_ends_a_source_through_the_pull_path() {
    let rig = Rig::new(1, 0);
    let runs = gauge();
    let counted = runs.clone();
    let source = rig.pool.sources()[0].clone();
    assert!(
        source
            .on_complete(Box::new(move || {
                counted.fetch_add(1, Ordering::SeqCst);
            }))
            .is_ok()
    );
    rig.pool.offer(0, rig.kit.frame(1, None)).unwrap();
    source.complete_gracefully();
    let mut pulled = Vec::new();
    let mut pull = || source.pull(&mut |frame| pulled.push(frame), &mut |_| false, u64::MAX);
    assert_eq!(pull(), 1);
    assert_eq!(runs.load(Ordering::SeqCst), 0, "that visit delivered");
    assert_eq!(pull(), 0);
    assert_eq!(runs.load(Ordering::SeqCst), 1, "the empty pull ended it");
    assert!(source.is_complete());
    assert!(rig.pool.offer(0, rig.kit.frame(2, None)).is_err());
}

#[test]
fn a_graceful_close_keeps_the_source_open_until_the_deferred_frame_is_ready_and_served() {
    let rig = Rig::new(1, 1);
    let (seen, runs) = (gauge(), gauge());
    assert!(
        rig.pool
            .on_complete(seeing_handed_out(&rig.sinks[0], &seen, &runs))
            .is_ok()
    );
    rig.pool.offer(0, rig.kit.frame(1, timeline(9))).unwrap();
    rig.request(0);
    rig.pool.complete_gracefully();
    rig.request(0);
    rig.request(0);
    assert!(rig.sinks[0].ids().is_empty(), "the frame is not ready");
    assert_eq!(runs.load(Ordering::SeqCst), 0);
    assert!(!rig.pool.is_complete());
    rig.kit.gauge.store(9, Ordering::SeqCst);
    rig.request(0);
    assert_eq!(rig.sinks[0].ids(), [1]);
    rig.request(0);
    assert_eq!(runs.load(Ordering::SeqCst), 1);
    assert_eq!(seen.load(Ordering::SeqCst), 1);
    assert!(rig.pool.is_complete());
}

#[test]
fn an_offer_during_a_graceful_close_is_delivered_and_one_after_the_end_is_handed_back() {
    let rig = Rig::new(1, 1);
    rig.pool.offer(0, rig.kit.frame(1, None)).unwrap();
    rig.pool.complete_gracefully();
    rig.pool.offer(0, rig.kit.frame(2, None)).unwrap();
    rig.request(0);
    rig.pool.offer(0, rig.kit.frame(3, None)).unwrap();
    rig.request(0);
    assert!(!rig.pool.is_complete(), "the last visit delivered");
    rig.request(0);
    assert!(rig.pool.is_complete());
    assert_eq!(
        rig.sinks[0].ids(),
        [1, 2, 3],
        "each accepted frame was served"
    );
    let back = rig
        .pool
        .offer(0, rig.kit.frame(7, timeline(1)))
        .unwrap_err();
    assert_eq!((back.id, back.wait), (7, timeline(1)));
    assert!(stranded_ids(&rig.kit).is_empty(), "no lifecycle method ran");
}

#[test]
fn a_forced_complete_during_a_graceful_close_releases_what_is_held_and_fires_once() {
    let rig = rig_holding_frames();
    let (seen, runs) = (gauge(), gauge());
    assert!(
        rig.pool
            .on_complete(seeing_drops(&rig.kit.dropped, &seen, &runs))
            .is_ok()
    );
    rig.pool.complete_gracefully();
    rig.request(1);
    assert_eq!(runs.load(Ordering::SeqCst), 0, "frames are held");
    rig.pool.complete();
    assert_eq!(runs.load(Ordering::SeqCst), 1);
    assert_eq!(seen.load(Ordering::SeqCst), 4, "every frame was gone first");
    assert_eq!(stranded_ids(&rig.kit), [1, 2, 3, 4]);
    rig.pool.complete_gracefully();
    rig.request(0);
    rig.request(1);
    assert_eq!(runs.load(Ordering::SeqCst), 1, "never twice");
}

#[test]
fn a_graceful_close_of_an_empty_pool_fires_on_each_sources_first_visit() {
    let rig = Rig::new(3, 0);
    let (seen, runs) = (gauge(), gauge());
    assert!(
        rig.pool
            .on_complete(seeing_drops(&rig.kit.dropped, &seen, &runs))
            .is_ok()
    );
    rig.pool.complete_gracefully();
    rig.request(0);
    rig.request(1);
    assert_eq!(
        runs.load(Ordering::SeqCst),
        0,
        "one partition is still open"
    );
    rig.request(2);
    assert_eq!(runs.load(Ordering::SeqCst), 1);
    assert!(rig.pool.is_complete());
    assert!(
        rig.sinks
            .iter()
            .all(|sink| sink.completes.load(Ordering::SeqCst) == 1)
    );
}

/// A frame whose `wait` tells the test it was asked, then waits for the test to let it answer.
struct Gated {
    asked: Sender<()>,
    answer: Mutex<Receiver<()>>,
}

impl std::fmt::Debug for Gated {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Gated")
    }
}

impl Frame for Gated {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        Ok(())
    }
}

impl Deferrable for Gated {
    fn stranded(&mut self) {}

    fn wait(&self) -> Option<Wait> {
        let _ = self.asked.send(());
        lock(&self.answer)
            .recv_timeout(HANG)
            .expect("the test never let the offer go on");
        None
    }

    fn is_ready(&self, _now: Instant) -> bool {
        true
    }
}

#[test]
fn an_offer_that_passed_the_completion_check_as_the_source_ended_is_handed_back() {
    let source = Arc::new(
        WorkSource::<Gated>::new(WorkSourceSpec::new(0, Clock::stepped(StepClock::new()))).unwrap(),
    );
    source.clone().add_downstream(Sink::new(&Trace::default()));
    let runs = gauge();
    let counted = runs.clone();
    assert!(
        source
            .on_complete(Box::new(move || {
                counted.fetch_add(1, Ordering::SeqCst);
            }))
            .is_ok()
    );
    let (asked, was_asked) = channel();
    let (answer, answered) = channel();
    let frame = TypedFrame::new(
        FrameHeader::new(1),
        Gated {
            asked,
            answer: Mutex::new(answered),
        },
    );
    let handed_back = std::thread::scope(|scope| {
        let offered = scope.spawn(|| source.offer(frame));
        was_asked
            .recv_timeout(HANG)
            .expect("the offer never reached the frame");
        source.complete_gracefully();
        source.request(1);
        assert_eq!(runs.load(Ordering::SeqCst), 1, "it held nothing: it ended");
        answer.send(()).unwrap();
        offered.join().unwrap()
    });
    assert!(handed_back.is_err(), "refused, not accepted and stranded");
    assert!(source.is_complete());
    assert_eq!(runs.load(Ordering::SeqCst), 1);
}

#[test]
fn offers_racing_a_graceful_close_are_each_served_or_handed_back_and_none_is_stranded() {
    const FRAMES: u64 = if cfg!(miri) { 16 } else { 2000 };
    let rig = Rig::new(1, 0);
    let (seen, runs) = (gauge(), gauge());
    assert!(
        rig.pool
            .on_complete(seeing_handed_out(&rig.sinks[0], &seen, &runs))
            .is_ok()
    );
    let frames: Vec<_> = (1..=FRAMES).map(|id| rig.kit.frame(id, None)).collect();
    let (started, producing) = channel();
    let deadline = Instant::now() + HANG;
    let accepted = std::thread::scope(|scope| {
        let pool = &rig.pool;
        let producer = scope.spawn(move || {
            let mut accepted = Vec::new();
            for (id, frame) in (1..=FRAMES).zip(frames) {
                if pool.offer(0, frame).is_err() {
                    break;
                }
                accepted.push(id);
                if accepted.len() == 4 {
                    started.send(()).unwrap();
                }
            }
            accepted
        });
        producing
            .recv_timeout(HANG)
            .expect("the producer never offered four frames");
        rig.pool.complete_gracefully();
        while !rig.pool.is_complete() {
            assert!(
                Instant::now() < deadline,
                "the source never completed after its last offer"
            );
            rig.request(0);
        }
        producer.join().unwrap()
    });
    let mut served = rig.sinks[0].ids();
    served.sort_unstable();
    assert_eq!(served, accepted, "every accepted frame was served");
    assert_eq!(runs.load(Ordering::SeqCst), 1);
    assert_eq!(seen.load(Ordering::SeqCst), accepted.len() as u64);
    assert!(stranded_ids(&rig.kit).is_empty(), "none was let go");
}

#[test]
fn tracked_work_pool_complete_gracefully_serves_deferred_frame_after_last_retire_before_on_complete()
 {
    let kit = Kit::new();
    let step = StepClock::new();
    let clock = Clock::stepped(step);
    let (dl_sink, dl_handle, dl_received) = dead_letter_fixture();
    let pool = WorkPool::unattached(kit.spec(1, 1, clock)).unwrap();
    let trace = Trace::default();
    let sink = Sink::new(&trace);
    pool.sources()[0].clone().add_downstream(sink.clone());
    let tracked = TrackedWorkPool::new(pool);
    tracked.set_dead_letters(dl_handle).unwrap();

    let (seen, runs) = (gauge(), gauge());
    assert!(
        tracked
            .on_complete(seeing_handed_out(&sink, &seen, &runs))
            .is_ok()
    );

    assert!(tracked.admit());
    tracked.offer(0, kit.frame(1, timeline(5))).unwrap();
    tracked.sources()[0].request(u64::MAX);
    assert!(sink.ids().is_empty(), "frame 1 is deferred behind marker 5");

    tracked.complete_gracefully();
    assert!(!tracked.admit(), "new admits are refused");
    assert!(!tracked.is_complete());
    assert_eq!(runs.load(Ordering::SeqCst), 0);

    // Last unit retires while frame 1 is still deferred: must NOT force-complete or strand.
    assert!(tracked.retire());
    assert_eq!(tracked.live(), 0);
    assert!(
        !tracked.is_complete(),
        "deferred frame must keep the pool open"
    );
    assert_eq!(
        runs.load(Ordering::SeqCst),
        0,
        "on_complete must not fire before the deferred frame is served"
    );
    assert!(stranded_ids(&kit).is_empty(), "nothing stranded");

    // Visits while still unready keep the pool open; offers while draining still succeed.
    tracked.sources()[0].request(u64::MAX);
    assert!(!tracked.is_complete());
    assert_eq!(runs.load(Ordering::SeqCst), 0);
    tracked.offer(0, kit.frame(2, None)).unwrap();

    // Advance timeline marker: deferred frame 1 and draining offer 2 are both served.
    kit.gauge.store(5, Ordering::SeqCst);
    tracked.sources()[0].request(u64::MAX);
    assert_eq!(sink.ids(), [1, 2]);
    assert_eq!(
        runs.load(Ordering::SeqCst),
        0,
        "the visit that delivered does not end the source"
    );
    assert!(!tracked.is_complete());

    // Subsequent empty visit ends the source and fires on_complete once.
    tracked.sources()[0].request(u64::MAX);
    assert!(tracked.is_complete());
    assert_eq!(runs.load(Ordering::SeqCst), 1);
    assert_eq!(seen.load(Ordering::SeqCst), 2);
    assert!(stranded_ids(&kit).is_empty());

    // After the source has ended, FrameSink::offer strands alive frames to dead letters.
    let frame_sink: &dyn FrameSink = &tracked;
    frame_sink.offer(kit.frame(9, None).into_box()).unwrap();
    drain_dead_letters(&dl_sink);
    assert_eq!(
        *lock(&dl_received),
        vec![(9, DeadLetterReason::SourceCompleted)]
    );
}

#[test]
fn tracked_work_pool_complete_gracefully_with_zero_live_serves_deferred_frame_before_on_complete() {
    let kit = Kit::new();
    let step = StepClock::new();
    let clock = Clock::stepped(step.clone());
    let deadline = clock.now() + Duration::from_secs(5);
    let pool = WorkPool::unattached(kit.spec(1, 0, clock)).unwrap();
    let trace = Trace::default();
    let sink = Sink::new(&trace);
    pool.sources()[0].clone().add_downstream(sink.clone());
    let tracked = TrackedWorkPool::new(pool);

    let (seen, runs) = (gauge(), gauge());
    assert!(
        tracked
            .on_complete(seeing_handed_out(&sink, &seen, &runs))
            .is_ok()
    );

    tracked
        .offer(0, kit.frame(10, Some(Wait::Until(deadline))))
        .unwrap();
    tracked.sources()[0].request(u64::MAX);
    assert!(sink.ids().is_empty());

    // Call complete_gracefully directly while live == 0: must still serve the deferred frame.
    tracked.complete_gracefully();
    assert!(!tracked.admit());
    assert!(!tracked.is_complete());
    assert_eq!(runs.load(Ordering::SeqCst), 0);
    assert!(stranded_ids(&kit).is_empty());

    step.advance_by(Duration::from_secs(5));
    tracked.sources()[0].request(u64::MAX);
    assert_eq!(sink.ids(), [10]);
    assert_eq!(runs.load(Ordering::SeqCst), 0);

    tracked.sources()[0].request(u64::MAX);
    assert!(tracked.is_complete());
    assert_eq!(runs.load(Ordering::SeqCst), 1);
    assert_eq!(seen.load(Ordering::SeqCst), 1);
    assert!(stranded_ids(&kit).is_empty());
}

#[test]
fn work_pool_kill_sweeps_dead_timeline_frames_below_live_not_due_top() {
    let pool_switch = Arc::new(AtomicBool::new(false));
    let rig = Rig::build(1, 1, |_, spec| spec.with_kill_switch(pool_switch.clone()));

    let (live_top, _own_switch) = rig.kit.frame_with_switch(1, timeline(5));
    rig.pool.offer(0, live_top).unwrap();
    rig.pool.offer(0, rig.kit.frame(2, timeline(10))).unwrap();
    rig.pool.offer(0, rig.kit.frame(3, timeline(20))).unwrap();
    rig.request(0);
    assert!(
        rig.sinks[0].ids().is_empty(),
        "all three wait in the timeline heap"
    );

    rig.pool.kill();
    rig.request(0);

    let mut swept = rig.sinks[0].ids();
    swept.sort_unstable();
    assert_eq!(
        swept,
        [2, 3],
        "killed frames below the live not-due top must be swept immediately"
    );
    let mut dead = rig.sinks[0].dead();
    dead.sort_unstable();
    assert_eq!(dead, [2, 3]);

    // Live top remains in the heap until its marker is reached, then releases alive.
    rig.kit.gauge.store(5, Ordering::SeqCst);
    rig.request(0);
    assert_eq!(rig.sinks[0].ids().len(), 3);
    assert!(rig.sinks[0].ids().contains(&1));
    assert!(!rig.sinks[0].dead().contains(&1));
}

#[test]
fn work_pool_kill_sweeps_dead_deadline_frames_below_live_not_due_top() {
    let pool_switch = Arc::new(AtomicBool::new(false));
    let rig = Rig::build(1, 0, |_, spec| spec.with_kill_switch(pool_switch.clone()));

    let (live_top, _own_switch) = rig
        .kit
        .frame_with_switch(1, Some(Wait::Until(rig.later(Duration::from_secs(10)))));
    rig.pool.offer(0, live_top).unwrap();
    rig.pool
        .offer(
            0,
            rig.kit
                .frame(2, Some(Wait::Until(rig.later(Duration::from_secs(20))))),
        )
        .unwrap();
    rig.pool
        .offer(
            0,
            rig.kit
                .frame(3, Some(Wait::Until(rig.later(Duration::from_secs(30))))),
        )
        .unwrap();
    rig.request(0);
    assert!(
        rig.sinks[0].ids().is_empty(),
        "all three wait in the deadline heap"
    );

    rig.pool.kill();
    rig.request(0);

    let mut swept = rig.sinks[0].ids();
    swept.sort_unstable();
    assert_eq!(
        swept,
        [2, 3],
        "killed deadline frames below the live earlier deadline must be swept immediately"
    );
    let mut dead = rig.sinks[0].dead();
    dead.sort_unstable();
    assert_eq!(dead, [2, 3]);

    // Live top stays deferred until the step clock reaches its deadline.
    rig.step.advance_by(Duration::from_secs(9));
    rig.request(0);
    assert_eq!(rig.sinks[0].ids().len(), 2);

    rig.step.advance_by(Duration::from_secs(1));
    rig.request(0);
    assert_eq!(rig.sinks[0].ids().len(), 3);
    assert!(rig.sinks[0].ids().contains(&1));
    assert!(!rig.sinks[0].dead().contains(&1));
}

#[test]
fn work_pool_kill_sweep_honors_demand_limit_and_stop_predicate() {
    let pool_switch = Arc::new(AtomicBool::new(false));
    let rig = Rig::build(1, 1, |_, spec| spec.with_kill_switch(pool_switch.clone()));
    let source = rig.pool.sources()[0].clone();

    let (live_top, _own_switch) = rig.kit.frame_with_switch(1, timeline(5));
    rig.pool.offer(0, live_top).unwrap();
    rig.pool.offer(0, rig.kit.frame(2, timeline(10))).unwrap();
    rig.pool.offer(0, rig.kit.frame(3, timeline(20))).unwrap();
    rig.pool.offer(0, rig.kit.frame(4, timeline(30))).unwrap();

    let mut pulled = Vec::new();
    assert_eq!(
        source.pull(&mut |f| pulled.push(f), &mut |_| false, 10),
        0,
        "all four wait in the timeline heap"
    );

    rig.pool.kill();

    // 1. Honor demand == 1 during sweep.
    let mut got_ids = Vec::new();
    let count = source.pull(
        &mut |f| {
            assert!(!f.is_alive());
            got_ids.push(f.header().id_hash());
        },
        &mut |_| false,
        1,
    );
    assert_eq!(count, 1, "demand == 1 must release only one dead frame");

    // 2. Honor stop returning true immediately: releases nothing, preserves heap.
    let count = source.pull(&mut |_| panic!("stop returned true"), &mut |_| true, 10);
    assert_eq!(count, 0);

    // 3. Honor stop returning true after the first swept frame.
    let mut seen_this_pull = 0u64;
    let count = source.pull(
        &mut |f| {
            assert!(!f.is_alive());
            got_ids.push(f.header().id_hash());
        },
        &mut |_| {
            let stop_now = seen_this_pull >= 1;
            seen_this_pull += 1;
            stop_now
        },
        10,
    );
    assert_eq!(count, 1, "stop after 1 must leave the last dead frame");

    // 4. Drain the remaining dead frame.
    let count = source.pull(
        &mut |f| {
            assert!(!f.is_alive());
            got_ids.push(f.header().id_hash());
        },
        &mut |_| false,
        10,
    );
    assert_eq!(count, 1);

    got_ids.sort_unstable();
    assert_eq!(got_ids, [2, 3, 4], "every dead frame released exactly once");

    // Live top stayed intact across all sweeps and releases alive once ready.
    rig.kit.gauge.store(5, Ordering::SeqCst);
    let mut live_ids = Vec::new();
    let count = source.pull(
        &mut |f| {
            assert!(f.is_alive());
            live_ids.push(f.header().id_hash());
        },
        &mut |_| false,
        10,
    );
    assert_eq!(count, 1);
    assert_eq!(live_ids, [1]);
}

#[test]
fn standalone_work_source_with_kill_switch_sweeps_dead_frames_below_live_top() {
    let kit = Kit::new();
    let clock = Clock::stepped(StepClock::new());
    let source_switch = Arc::new(AtomicBool::new(false));
    let source = Arc::new(
        WorkSource::<Job>::new(
            WorkSourceSpec::new(1, clock).with_kill_switch(source_switch.clone()),
        )
        .unwrap(),
    );
    let trace = Trace::default();
    let sink = Sink::new(&trace);
    source.clone().add_downstream(sink.clone());

    let (live_top, _own_switch) = kit.frame_with_switch(1, timeline(5));
    let mut killed = kit.frame(2, timeline(10));
    assert!(killed.header_mut().lend_kill_switch(source_switch.clone()));
    source.offer(live_top).unwrap();
    source.offer(killed).unwrap();
    source.request(u64::MAX);
    assert!(sink.ids().is_empty());

    source_switch.store(true, Ordering::Release);
    source.request(u64::MAX);
    assert_eq!(sink.ids(), [2]);
    assert_eq!(sink.dead(), [2]);

    kit.gauge.store(5, Ordering::SeqCst);
    source.request(u64::MAX);
    assert_eq!(sink.ids(), [2, 1]);
    assert_eq!(sink.dead(), [2]);
}

#[test]
fn tracked_work_pool_admit_follow_up_keeps_pool_open_until_last_retire_and_refuses_after_drain_or_complete()
 {
    let kit = Kit::new();
    let clock = Clock::stepped(StepClock::new());
    let pool = WorkPool::unattached(kit.spec(1, 1, clock)).unwrap();
    let trace = Trace::default();
    let sink = Sink::new(&trace);
    pool.sources()[0].clone().add_downstream(sink.clone());
    let tracked = TrackedWorkPool::new(pool);

    let (seen, runs) = (gauge(), gauge());
    assert!(
        tracked
            .on_complete(seeing_handed_out(&sink, &seen, &runs))
            .is_ok()
    );

    // Open with live == 0: admit_follow_up succeeds and is_closing is false.
    assert!(!tracked.is_closing());
    assert!(tracked.admit_follow_up());
    assert_eq!(tracked.live(), 1);
    assert!(tracked.retire());
    assert_eq!(tracked.live(), 0);
    assert!(!tracked.is_closing());

    // Parent admits, then complete_gracefully refuses admit() while allowing follow-ups.
    assert!(tracked.admit());
    assert_eq!(tracked.live(), 1);
    tracked.complete_gracefully();
    assert!(tracked.is_closing());
    assert!(!tracked.admit());
    assert!(!tracked.is_complete());

    assert!(
        tracked.admit_follow_up(),
        "follow-up must succeed while parent is live"
    );
    assert_eq!(tracked.live(), 2);

    // Parent retires: follow-up is still live, so the pool has not started graceful drain yet.
    assert!(tracked.retire());
    assert_eq!(tracked.live(), 1);
    tracked.sources()[0].request(u64::MAX);
    assert!(
        !tracked.is_complete(),
        "empty visit while follow-up is live must not complete the pool"
    );
    assert_eq!(runs.load(Ordering::SeqCst), 0);

    // Follow-up offers a deferred frame and retires, triggering WorkPool::complete_gracefully.
    tracked.offer(0, kit.frame(41, timeline(5))).unwrap();
    tracked.sources()[0].request(u64::MAX);
    assert!(sink.ids().is_empty(), "deferred frame waits on marker 5");
    assert!(tracked.retire());
    assert_eq!(tracked.live(), 0);
    assert!(
        !tracked.admit_follow_up(),
        "follow-up must be refused once last unit retired after complete_gracefully"
    );
    assert!(
        !tracked.is_complete(),
        "deferred frame keeps the pool open after last retire"
    );
    assert_eq!(runs.load(Ordering::SeqCst), 0);

    // Advance timeline marker: deferred frame is served, then the next empty visit completes once.
    kit.gauge.store(5, Ordering::SeqCst);
    tracked.sources()[0].request(u64::MAX);
    assert_eq!(sink.ids(), [41]);
    assert!(!tracked.is_complete());
    assert_eq!(runs.load(Ordering::SeqCst), 0);

    tracked.sources()[0].request(u64::MAX);
    assert!(tracked.is_complete());
    assert_eq!(runs.load(Ordering::SeqCst), 1);
    assert_eq!(seen.load(Ordering::SeqCst), 1);
    assert!(!tracked.admit_follow_up());

    // Forced complete() refuses admit_follow_up even while live > 0.
    let forced = TrackedWorkPool::new(
        WorkPool::unattached(kit.spec(1, 0, Clock::stepped(StepClock::new()))).unwrap(),
    );
    assert!(forced.admit());
    assert_eq!(forced.live(), 1);
    assert!(!forced.is_closing());
    forced.complete();
    assert!(forced.is_complete());
    assert!(!forced.admit());
    assert!(
        !forced.admit_follow_up(),
        "forced complete must refuse follow-up admission even while live > 0"
    );
    assert_eq!(forced.live(), 1);
}

#[test]
fn once_frame_through_work_pool_executes_strands_refuses_and_handles_kill() {
    type BoxOnce = OnceFrame<Box<dyn FnOnce(bool) + Send>>;

    let make_once = |id: u64,
                     ran: &Arc<AtomicU64>,
                     canceled: &Arc<AtomicU64>,
                     kill: Option<Arc<AtomicBool>>| {
        let ran = Arc::clone(ran);
        let canceled = Arc::clone(canceled);
        let cb: Box<dyn FnOnce(bool) + Send> = Box::new(move |did_run| {
            if did_run {
                ran.fetch_add(1, Ordering::Relaxed);
            } else {
                canceled.fetch_add(1, Ordering::Relaxed);
            }
        });
        OnceFrame::with_header(FrameHeader::with_kill_switch(id, kill), cb)
    };

    let make_pool = || {
        let spec = WorkPoolSpec::<Box<dyn FnOnce(bool) + Send>, BoxOnce>::new(
            2,
            0,
            Clock::stepped(StepClock::new()),
            |_recycler| {
                FrameFactory::new(OnceFrame::new, |_cb, _frame: &mut TypedFrame<BoxOnce>| {})
            },
        )
        .with_frame_capacity(0);
        WorkPool::unattached(spec).unwrap()
    };

    let executor = DefaultExecutor::new();

    // 1. Executing OnceFrames through WorkPool calls continuation with true.
    let (ran, canceled) = (gauge(), gauge());
    let pool = make_pool();
    pool.offer(0, make_once(1, &ran, &canceled, None)).unwrap();
    pool.offer(1, make_once(2, &ran, &canceled, None)).unwrap();
    for source in pool.sources() {
        let mut taken = Vec::new();
        source.pull(&mut |f| taken.push(f), &mut |_| false, u64::MAX);
        for frame in taken {
            executor.run(frame);
        }
    }
    assert_eq!(ran.load(Ordering::Relaxed), 2);
    assert_eq!(canceled.load(Ordering::Relaxed), 0);

    // 2. A killed OnceFrame pulled from WorkPool and finalized by an executor calls false once.
    let (ran, canceled) = (gauge(), gauge());
    let kill = Arc::new(AtomicBool::new(false));
    let mut killed = make_once(3, &ran, &canceled, Some(Arc::clone(&kill)));
    killed.kill();
    pool.offer(0, killed).unwrap();
    let mut taken = Vec::new();
    pool.sources()[0].pull(&mut |f| taken.push(f), &mut |_| false, u64::MAX);
    assert_eq!(taken.len(), 1);
    assert_eq!(canceled.load(Ordering::Relaxed), 0);
    executor.run(taken.pop().unwrap());
    assert_eq!(ran.load(Ordering::Relaxed), 0);
    assert_eq!(canceled.load(Ordering::Relaxed), 1);

    // 3. Refusing a OnceFrame on an out-of-range partition returns Err(frame) untouched.
    let (ran, canceled) = (gauge(), gauge());
    let refused = pool
        .offer(99, make_once(4, &ran, &canceled, None))
        .unwrap_err();
    assert_eq!(ran.load(Ordering::Relaxed), 0);
    assert_eq!(canceled.load(Ordering::Relaxed), 0);
    drop(refused);
    assert_eq!(ran.load(Ordering::Relaxed), 0);
    assert_eq!(canceled.load(Ordering::Relaxed), 0);

    // 4. Closing WorkPool with held OnceFrames calls Deferrable::stranded -> false once.
    let (ran, canceled) = (gauge(), gauge());
    pool.offer(0, make_once(5, &ran, &canceled, None)).unwrap();
    pool.offer(1, make_once(6, &ran, &canceled, None)).unwrap();
    pool.complete();
    assert_eq!(ran.load(Ordering::Relaxed), 0);
    assert_eq!(canceled.load(Ordering::Relaxed), 2);

    // 5. Refusing a OnceFrame on a closed WorkPool returns Err(frame) untouched (even on drop).
    let (ran_closed, canceled_closed) = (gauge(), gauge());
    let refused_closed = pool
        .offer(0, make_once(7, &ran_closed, &canceled_closed, None))
        .unwrap_err();
    assert_eq!(ran_closed.load(Ordering::Relaxed), 0);
    assert_eq!(canceled_closed.load(Ordering::Relaxed), 0);
    drop(refused_closed);
    assert_eq!(ran_closed.load(Ordering::Relaxed), 0);
    assert_eq!(canceled_closed.load(Ordering::Relaxed), 0);
    // Dropping the closed pool does not invoke stranded continuations a second time.
    drop(pool);
    assert_eq!(canceled.load(Ordering::Relaxed), 2);

    // 6. Standalone WorkSource: close invokes stranded once, and refusal after close calls nothing.
    let (ran_src, canceled_src) = (gauge(), gauge());
    let source =
        WorkSource::<BoxOnce>::new(WorkSourceSpec::new(0, Clock::stepped(StepClock::new())))
            .unwrap();
    source
        .offer(make_once(8, &ran_src, &canceled_src, None))
        .unwrap();
    source.close();
    assert_eq!(ran_src.load(Ordering::Relaxed), 0);
    assert_eq!(canceled_src.load(Ordering::Relaxed), 1);

    let (ran_ref, canceled_ref) = (gauge(), gauge());
    let refused_src = source
        .offer(make_once(9, &ran_ref, &canceled_ref, None))
        .unwrap_err();
    drop(refused_src);
    assert_eq!(ran_ref.load(Ordering::Relaxed), 0);
    assert_eq!(canceled_ref.load(Ordering::Relaxed), 0);
    drop(source);
    assert_eq!(canceled_src.load(Ordering::Relaxed), 1);
}
