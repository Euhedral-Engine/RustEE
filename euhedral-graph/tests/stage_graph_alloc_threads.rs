//! Quanta run by one thread, then by 8 worker threads: the pools of runs and frames serve the takes, also when takers
//! race. This binary counts allocations only on threads that opt in via `CountGuard` (the test driver and the 8 worker
//! threads), ignoring `libtest`'s harness thread and any unrelated threads; it still holds one test and runs alone.
//!
//! A take makes a new object only when its pool is empty, so the runs and frames ever made are at most the most that
//! are out of the pool at once. How many that is depends on how the workers interleave (a worker preempted while it
//! finishes a frame keeps that frame out of the pool), so the test does not assert a count that depends on it. It
//! asserts two properties instead:
//!
//! - one thread, driven in a fixed order, allocates nothing once warmed up (the schedule is the same every round);
//! - 8 workers, whatever their interleaving, make no more than the pools can ever be asked for: every quantum in
//!   flight with all its frames out at once, plus what each worker keeps out while it finishes one frame. One
//!   quantum costs at most what the first, cold quantum cost (measured here) with every frame kind it can have out at
//!   once. A pool whose takers lose races to each other makes an object per lost race instead (about one take in eight
//!   with 8 workers), a dozen times that.

use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use euhedral_core::frames::{Failure, FrameBox};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_data_structures::queues::{Consumer, MpmcQueue, Multi, Producer};
use euhedral_graph::{
    Completions, DEFAULT_RETRY_BACKSTOP, DeviceQueue, EdgeKind, ExternalEdge, GraphRuntime, LaneId,
    LanePool, Marker, QuantumOutcome, QueueId, Stage, StageCx, StageError, StageGraph,
    StageGraphSpec, StageId, StageSpec, Submitted,
};

static ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);

thread_local! {
    static COUNT_THIS_THREAD: Cell<bool> = const { Cell::new(false) };
}

/// Enables allocation counting on the current thread until dropped.
struct CountGuard {
    previous: bool,
}

impl CountGuard {
    fn enable() -> Self {
        let previous = COUNT_THIS_THREAD.with(|flag| flag.replace(true));
        Self { previous }
    }
}

impl Drop for CountGuard {
    fn drop(&mut self) {
        let _ = COUNT_THIS_THREAD.try_with(|flag| flag.set(self.previous));
    }
}

struct Counting;

// SAFETY: every call is forwarded unchanged to the system allocator; `COUNT_THIS_THREAD` uses
// `const` static TLS and `try_with` so it never allocates or panics during thread teardown.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if COUNT_THIS_THREAD.try_with(Cell::get).unwrap_or(false) {
            ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        }
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if COUNT_THIS_THREAD.try_with(Cell::get).unwrap_or(false) {
            ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        }
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

#[derive(Debug)]
struct HandLane {
    id: QueueId,
    submitted: AtomicU64,
    completed: AtomicU64,
}

impl DeviceQueue for HandLane {
    fn id(&self) -> QueueId {
        self.id
    }

    fn completed(&self) -> u64 {
        self.completed.load(Ordering::Acquire)
    }

    fn name(&self) -> &str {
        "hand"
    }
}

struct Probe {
    hands: Vec<Arc<HandLane>>,
}

impl Stage<u64> for Probe {
    fn run(&self, _quantum: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        let lane = cx.lane.expect("every stage has a lane");
        let hand = &self.hands[usize::from(lane.0)];
        let value = hand.submitted.fetch_add(1, Ordering::AcqRel) + 1;
        Ok(Submitted::marker(Marker::new(hand.id, lane, value)))
    }
}

/// Where the graph's source delivers the frames a request makes: a bounded queue the workers drain.
struct Collect(Producer<FrameBox, Multi>);

impl LatticeTerminal for Collect {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Collect {
    fn push(&self, frame: FrameBox) {
        assert!(self.0.offer(frame).is_ok(), "the delivered frames fit");
    }

    fn on_complete(&self) {}

    fn on_error(&self, _failure: Failure) {}
}

/// What a worker reaches: the frames delivered, the graph's source (one thread at a time is inside it, as a lattice
/// lets one worker in), the completions and the lanes.
struct Rig<'a> {
    frames: &'a Consumer<FrameBox, Multi>,
    source: &'a Arc<dyn LatticeSource>,
    inside: &'a AtomicBool,
    completions: &'a Completions,
    hands: &'a [Arc<HandLane>],
}

fn run_frame(frame: FrameBox) {
    DefaultExecutor::new().run(frame);
}

/// One unit of a worker's work: runs a queued frame, a frame the graph's source makes or one a completion emitted;
/// when there is none, marks every hand lane as completed up to what it was given. Whether it ran a frame.
fn step(rig: &Rig<'_>) -> bool {
    let mut frame = rig.frames.poll();
    if frame.is_none()
        && rig
            .inside
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_ok()
    {
        rig.source.pull(&mut |f| frame = Some(f), &mut |_| false, 1);
        if frame.is_none() {
            rig.source.request(1);
            frame = rig.frames.poll();
        }
        rig.inside.store(false, Ordering::Release);
    }
    if frame.is_none() {
        rig.completions.reap();
        rig.completions
            .pull(&mut |f| frame = Some(f), &mut |_| false, 1);
    }
    if let Some(frame) = frame {
        run_frame(frame);
        return true;
    }
    for hand in rig.hands {
        hand.completed
            .fetch_max(hand.submitted.load(Ordering::Acquire), Ordering::AcqRel);
    }
    false
}

const WORKERS: usize = 8;
const BATCH: u64 = 32;
const WARM_UP: u64 = 100;
const MEASURED: u64 = 400;
/// Maximum heap allocations a single `GraphFrame` makes over its lifetime in this graph:
/// the boxed frame, its `Arc<HostBack>` slot, and its `inputs` and `waits` marker lists.
const ALLOCS_PER_FRAME: usize = 4;
/// Maximum frames a single quantum of this 4-stage, 4-lane diamond can have out at once:
/// 4 stages, 4 lane boundaries, and 1 retirement.
const MAX_FRAMES_PER_QUANTUM: usize = 9;
/// Generous hang guard for threaded waits; names what never happened if exceeded.
const WORKER_DEADLINE: Duration = Duration::from_secs(60);

struct StopOnDrop<'a>(&'a AtomicBool);

impl Drop for StopOnDrop<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Release);
    }
}

struct PanicFlagOnDrop<'a>(&'a AtomicBool);

impl Drop for PanicFlagOnDrop<'_> {
    fn drop(&mut self) {
        if thread::panicking() {
            self.0.store(true, Ordering::Release);
        }
    }
}

#[test]
#[allow(clippy::disallowed_methods)] // The test's own threads run frames, as lattice workers do.
fn quanta_reuse_pools_single_threaded_and_across_8_workers() {
    let _count = CountGuard::enable();
    let probe = ALLOCATIONS.load(Ordering::Relaxed);
    drop(black_box(Box::new(7u64)));
    assert!(
        ALLOCATIONS.load(Ordering::Relaxed) > probe,
        "the counting allocator is live"
    );

    let hands: Vec<Arc<HandLane>> = (0..4)
        .map(|_| {
            Arc::new(HandLane {
                id: QueueId::next(),
                submitted: AtomicU64::new(0),
                completed: AtomicU64::new(0),
            })
        })
        .collect();
    let pool = Arc::new(LanePool::new(
        hands
            .iter()
            .map(|h| h.clone() as Arc<dyn DeviceQueue>)
            .collect(),
    ));
    let completions = Completions::new(&pool);
    let queue = MpmcQueue::<FrameBox>::bounded(4096);
    let frames: Consumer<FrameBox, Multi> = queue.consumer();
    let collect = Arc::new(Collect(queue.producer()));
    // A diamond over four lanes: the root feeds two branches on other lanes, and the join follows both.
    let mut spec = StageGraphSpec::new();
    for lane in 0..4u16 {
        spec.stage(StageSpec {
            name: "probe",
            ordered: None,
            lanes: vec![LaneId(lane)],
        });
    }
    spec.edge(StageId(0), StageId(1), EdgeKind::Submission)
        .unwrap()
        .edge(StageId(0), StageId(2), EdgeKind::Submission)
        .unwrap()
        .edge(StageId(1), StageId(3), EdgeKind::Submission)
        .unwrap()
        .edge(StageId(2), StageId(3), EdgeKind::Submission)
        .unwrap();
    let retired = Arc::new(AtomicU64::new(0));
    let counted = retired.clone();
    let stages: Vec<Arc<dyn Stage<u64>>> = (0..4)
        .map(|_| {
            Arc::new(Probe {
                hands: hands.clone(),
            }) as Arc<dyn Stage<u64>>
        })
        .collect();
    let graph = StageGraph::new_unattached(
        spec,
        stages,
        GraphRuntime {
            completions: completions.clone(),
            lanes: pool,
            retries: Arc::default(),
            retry_backstop: DEFAULT_RETRY_BACKSTOP,
        },
        move |_, outcome| {
            assert_eq!(outcome, QuantumOutcome::Completed);
            counted.fetch_add(1, Ordering::Release);
        },
    )
    .expect("a valid graph");
    let source = graph.source().expect("an unattached graph has a source");
    source.clone().add_downstream(collect);
    let inside = AtomicBool::new(false);
    let rig = Rig {
        frames: &frames,
        source: &source,
        inside: &inside,
        completions: &completions,
        hands: &hands,
    };

    let kill = Arc::new(AtomicBool::new(false));
    let mut started = 0u64;

    // The first quantum, cold, run to the end by this thread: everything one quantum can cost, with the one-time
    // allocations of the process besides.
    let cold_before = ALLOCATIONS.load(Ordering::Relaxed);
    let _ = graph
        .start(started, kill.clone(), None::<ExternalEdge>)
        .expect("start succeeds");
    started += 1;
    drive_until_idle(&rig, &retired, started);
    let cold = ALLOCATIONS.load(Ordering::Relaxed) - cold_before;
    assert!(cold > 0, "a cold quantum allocates");

    // One thread, the same order every round: after warm-up a quantum allocates nothing.
    let mut one_thread_batch = |count: u64| {
        for _ in 0..count {
            let _ = graph
                .start(started, kill.clone(), None::<ExternalEdge>)
                .expect("start succeeds");
            started += 1;
        }
        drive_until_idle(&rig, &retired, started);
    };
    for _ in 0..WARM_UP {
        one_thread_batch(BATCH);
    }
    let before = ALLOCATIONS.load(Ordering::Relaxed);
    for _ in 0..MEASURED {
        one_thread_batch(BATCH);
    }
    let allocated = ALLOCATIONS.load(Ordering::Relaxed) - before;
    assert_eq!(
        allocated,
        0,
        "{allocated} allocations over {} quanta run by one thread after warm-up",
        MEASURED * BATCH
    );

    // 8 workers.
    let done = AtomicBool::new(false);
    let ready = AtomicUsize::new(0);
    let worker_panicked = AtomicBool::new(false);
    let deadline = Instant::now() + WORKER_DEADLINE;
    let allocated = thread::scope(|scope| {
        let _stop = StopOnDrop(&done);
        for _ in 0..WORKERS {
            let rig = &rig;
            let done = &done;
            let ready = &ready;
            let worker_panicked = &worker_panicked;
            scope.spawn(move || {
                let _panic_flag = PanicFlagOnDrop(worker_panicked);
                let _count = CountGuard::enable();
                ready.fetch_add(1, Ordering::Release);
                while !done.load(Ordering::Acquire) {
                    if !step(rig) {
                        thread::yield_now();
                    }
                }
            });
        }
        while ready.load(Ordering::Acquire) < WORKERS {
            assert!(
                !worker_panicked.load(Ordering::Acquire),
                "a worker panicked before starting"
            );
            assert!(
                Instant::now() < deadline,
                "timed out waiting for {WORKERS} workers to start ({} ready)",
                ready.load(Ordering::Acquire)
            );
            thread::yield_now();
        }
        let mut batch = |count: u64| {
            for _ in 0..count {
                let _ = graph
                    .start(started, kill.clone(), None::<ExternalEdge>)
                    .expect("start succeeds");
                started += 1;
            }
            while retired.load(Ordering::Acquire) < started {
                assert!(
                    !worker_panicked.load(Ordering::Acquire),
                    "a worker panicked while driving quanta ({}/{} retired)",
                    retired.load(Ordering::Acquire),
                    started
                );
                assert!(
                    Instant::now() < deadline,
                    "timed out waiting for quanta to retire ({}/{} retired)",
                    retired.load(Ordering::Acquire),
                    started
                );
                thread::yield_now();
            }
        };
        let before = ALLOCATIONS.load(Ordering::Relaxed);
        for _ in 0..WARM_UP + MEASURED {
            batch(BATCH);
        }
        ALLOCATIONS.load(Ordering::Relaxed) - before
    });
    assert_eq!(graph.live(), 0);
    // At most `BATCH` quanta are started and not retired, and each of the `WORKERS` workers may still hold one frame
    // (and the run it concludes) of a quantum that retired. A quantum has at most `MAX_FRAMES_PER_QUANTUM` frames out
    // at once (4 stages, a boundary for each of 4 lanes, one retirement), each costing at most `ALLOCS_PER_FRAME`
    // allocations, so it costs at most what the cold quantum did plus those frames besides.
    let per_quantum = cold + ALLOCS_PER_FRAME * MAX_FRAMES_PER_QUANTUM;
    let bound = (BATCH as usize + WORKERS) * per_quantum;
    assert!(
        allocated <= bound,
        "{allocated} allocations over {} quanta of 4 stages on {WORKERS} workers, above the {bound} of pools that \
         only make what {} quanta in flight (each at most {per_quantum} allocations) and {WORKERS} lagging workers \
         can have out at once",
        (WARM_UP + MEASURED) * BATCH,
        BATCH
    );
}

/// Runs frames on this thread, in a fixed order, until every started quantum retired and nothing is left to run.
fn drive_until_idle(rig: &Rig<'_>, retired: &AtomicU64, started: u64) {
    // Every step either runs a frame or marks the lanes completed, which lets the next one run frames; a quantum needs
    // a bounded number of them.
    let mut steps = 0u64;
    while retired.load(Ordering::Acquire) < started {
        step(rig);
        steps += 1;
        assert!(steps < 100_000, "the quanta retire");
    }
    // The frames left after the retirement: idle once a step that marked the lanes completed finds nothing either.
    let mut idle = 0;
    while idle < 2 {
        idle = if step(rig) { 0 } else { idle + 1 };
        steps += 1;
        assert!(steps < 100_000, "trailing frames drain after retirement");
    }
}
