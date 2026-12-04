//! A stage graph's quantum allocates nothing after warm-up: its run, its frames, its markers and its external edges
//! are pooled. This binary counts allocations only on threads that opt in via `CountGuard`, ignoring `libtest`'s
//! harness thread and any unrelated threads; it still holds one test and runs alone. The lanes are controlled, so a
//! quantum's retirements are armed on them and handed back by the delivery, as a device's callback does.
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "test fixture: the lane's armed retirements sit behind a lock"
)]

use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use euhedral_core::frames::{Failure, FrameBox};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_graph::{
    Clock, Completions, ControlError, DEFAULT_RETRY_BACKSTOP, DeviceQueue, EdgeKind, ExternalEdge,
    GraphRuntime, LaneControl, LaneId, LanePool, Marker, QuantumOutcome, QuantumRef, QueueId,
    RetireSlot, Stage, StageCx, StageError, StageGraph, StageGraphSpec, StageId, StageSpec,
    Submitted,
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

/// A lane whose work completes when the test says so.
#[derive(Debug)]
struct HandLane {
    id: QueueId,
    submitted: AtomicU64,
    completed: AtomicU64,
    /// The retirements armed and not yet delivered.
    slots: Mutex<Vec<Arc<RetireSlot>>>,
    armed: AtomicUsize,
}

impl HandLane {
    fn new() -> Self {
        Self {
            id: QueueId::next(),
            submitted: AtomicU64::new(0),
            completed: AtomicU64::new(0),
            slots: Mutex::new(Vec::new()),
            armed: AtomicUsize::new(0),
        }
    }

    fn pending(&self) -> bool {
        self.completed.load(Ordering::Acquire) < self.submitted.load(Ordering::Acquire)
            || !self.slots.lock().unwrap().is_empty()
    }

    /// Completes the work, then delivers the retirements armed behind it, as the device's callback does.
    fn finish(&self) {
        self.completed
            .store(self.submitted.load(Ordering::Acquire), Ordering::Release);
        loop {
            let slot = self.slots.lock().unwrap().pop();
            let Some(slot) = slot else { return };
            slot.arrive(0);
        }
    }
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

    fn control(&self) -> Option<&dyn LaneControl> {
        Some(self)
    }
}

impl LaneControl for HandLane {
    fn await_marker(&self, _marker: Marker) -> Result<(), ControlError> {
        Ok(())
    }

    fn notify_retired(&self, slot: &Arc<RetireSlot>) -> Result<(), ControlError> {
        self.armed.fetch_add(1, Ordering::Relaxed);
        self.slots.lock().unwrap().push(slot.clone());
        Ok(())
    }

    fn confirm_retired(&self, _status: i32) -> Option<ControlError> {
        None
    }
}

/// Submits to its lane, or does CPU work.
struct Probe {
    hands: Vec<Arc<HandLane>>,
}

impl Stage<u64> for Probe {
    fn run(&self, _quantum: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        Ok(match cx.lane {
            Some(lane) => {
                let hand = &self.hands[usize::from(lane.0)];
                let value = hand.submitted.fetch_add(1, Ordering::AcqRel) + 1;
                Submitted::marker(Marker::new(hand.id, lane, value))
            }
            None => Submitted::done(),
        })
    }
}

/// Where the graph's source delivers the frames a request makes: a bounded queue the test drains.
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

fn run_frame(frame: FrameBox) {
    DefaultExecutor::new().run(frame);
}

struct World {
    hands: Vec<Arc<HandLane>>,
    completions: Arc<Completions>,
    frames: Consumer<FrameBox, Single>,
    graph: Arc<StageGraph<u64>>,
    source: Arc<dyn LatticeSource>,
    retired: Arc<AtomicUsize>,
}

impl World {
    fn new() -> Self {
        let hands: Vec<Arc<HandLane>> = (0..2).map(|_| Arc::new(HandLane::new())).collect();
        let pool = Arc::new(LanePool::new(
            hands
                .iter()
                .map(|h| h.clone() as Arc<dyn DeviceQueue>)
                .collect(),
        ));
        let completions = Completions::new(&pool);
        let queue = MpscQueue::<FrameBox>::bounded(1024);
        let frames = queue.consumer();
        let collect = Arc::new(Collect(queue.producer()));
        // Stage 0 on lane 0 feeds stage 1 on lane 1 (a device wait) and, through a completion edge, a CPU stage 2;
        // the join, stage 3 on lane 0, follows both.
        let mut spec = StageGraphSpec::new();
        let lanes: [&[u16]; 4] = [&[0], &[1], &[], &[0]];
        for lanes in lanes {
            spec.stage(StageSpec {
                name: "probe",
                ordered: None,
                lanes: lanes.iter().map(|&l| LaneId(l)).collect(),
            });
        }
        spec.edge(StageId(0), StageId(1), EdgeKind::Submission)
            .unwrap()
            .edge(StageId(0), StageId(2), EdgeKind::Completion)
            .unwrap()
            .edge(StageId(1), StageId(3), EdgeKind::Submission)
            .unwrap()
            .edge(StageId(2), StageId(3), EdgeKind::Submission)
            .unwrap();
        let retired = Arc::new(AtomicUsize::new(0));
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
                clock: Clock::wall(),
                retries: Arc::default(),
                retry_backstop: DEFAULT_RETRY_BACKSTOP,
            },
            move |_, outcome| {
                assert_eq!(outcome, QuantumOutcome::Completed);
                counted.fetch_add(1, Ordering::Relaxed);
            },
        )
        .expect("a valid graph");
        let source = graph.source().expect("an unattached graph has a source");
        source.clone().add_downstream(collect);
        Self {
            hands,
            completions,
            frames,
            graph,
            source,
            retired,
        }
    }

    /// Runs frames, and completes the lanes' work, until nothing is left to do.
    fn settle(&mut self) {
        loop {
            while let Some(frame) = self.frames.poll() {
                run_frame(frame);
            }
            let mut frame = None;
            self.source
                .pull(&mut |f| frame = Some(f), &mut |_| false, 1);
            if frame.is_none() {
                self.completions.reap();
                self.completions
                    .pull(&mut |f| frame = Some(f), &mut |_| false, 1);
            }
            if let Some(frame) = frame {
                run_frame(frame);
                continue;
            }
            self.source.request(1);
            if let Some(frame) = self.frames.poll() {
                run_frame(frame);
                continue;
            }
            if self.hands.iter().any(|h| h.pending()) {
                self.hands.iter().for_each(|h| h.finish());
                continue;
            }
            return;
        }
    }
}

const WARM_UP: u64 = 300;
const MEASURED: u64 = 3_000;

#[test]
fn a_quantum_allocates_nothing_after_warm_up() {
    let _count = CountGuard::enable();
    // The counter sees allocations on a counted thread.
    let probe = ALLOCATIONS.load(Ordering::Relaxed);
    drop(std::hint::black_box(Box::new(7u64)));
    assert!(
        ALLOCATIONS.load(Ordering::Relaxed) > probe,
        "the counting allocator is live"
    );

    let mut world = World::new();
    let kill = Arc::new(AtomicBool::new(false));
    // Each quantum names the stage 3 of the one before it: a submission edge into its root on even rounds, a
    // completion edge on odd ones. The work is settled after every second quantum, so that an edge is satisfied
    // either at once (the stage has submitted) or later (the edge waits on the stage's stack).
    let mut previous: Option<QuantumRef> = None;
    let mut round = |world: &mut World, q: u64| {
        let edge = previous.take().map(|from| ExternalEdge {
            from,
            from_stage: StageId(3),
            to_stage: StageId(0),
            kind: if q.is_multiple_of(2) {
                EdgeKind::Submission
            } else {
                EdgeKind::Completion
            },
        });
        previous = Some(world.graph.start(q, kill.clone(), edge).unwrap());
        if !q.is_multiple_of(2) {
            world.settle();
        }
    };

    let before_warm_up = ALLOCATIONS.load(Ordering::Relaxed);
    for q in 0..WARM_UP {
        round(&mut world, q);
    }
    assert!(
        ALLOCATIONS.load(Ordering::Relaxed) > before_warm_up,
        "warming up allocates the pooled runs and frames"
    );

    let before = ALLOCATIONS.load(Ordering::Relaxed);
    for q in WARM_UP..WARM_UP + MEASURED {
        round(&mut world, q);
    }
    let allocated = ALLOCATIONS.load(Ordering::Relaxed) - before;
    drop(previous);
    world.settle();

    assert_eq!(
        world.retired.load(Ordering::Relaxed) as u64,
        WARM_UP + MEASURED,
        "every quantum retired"
    );
    assert_eq!(world.graph.live(), 0);
    assert!(
        world
            .hands
            .iter()
            .map(|h| h.armed.load(Ordering::Relaxed))
            .sum::<usize>()
            >= MEASURED as usize,
        "every quantum armed a retirement on a controlled lane"
    );
    assert_eq!(
        allocated, 0,
        "{allocated} allocations over {MEASURED} quanta of 4 stages, each with an external edge"
    );
}
