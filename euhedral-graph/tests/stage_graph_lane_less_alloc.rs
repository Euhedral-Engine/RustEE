//! A quantum whose stages name no lane allocates nothing after warm-up (run, kill and abandon alike):
//! - when its last hold drops inside its own last stage frame, it concludes there and costs only its stages' frames;
//! - when a `QuantumRef` holds it past its stages and drops elsewhere, it concludes in one pooled `Retire` frame.
//!
//! Allocations are counted per thread so tests in this binary do not disturb one another's counts.

use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use euhedral_core::frames::{Failure, FrameBox};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_graph::{
    Clock, Completions, DEFAULT_RETRY_BACKSTOP, DeviceQueue, EdgeKind, GraphRuntime, LanePool,
    QuantumOutcome, QueueId, Stage, StageCx, StageError, StageGraph, StageGraphSpec, StageId,
    StageSpec, Submitted,
};

thread_local! {
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

struct Counting;

// SAFETY: every call is forwarded unchanged to the system allocator; the counter is a thread-local cell.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
        // SAFETY: the caller's contract, forwarded.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

fn allocations() -> usize {
    ALLOCATIONS.with(Cell::get)
}

fn assert_counting_allocator_live() {
    let probe = allocations();
    drop(black_box(Box::new(7u64)));
    assert!(allocations() > probe, "the counting allocator is live");
}

/// A query-only lane: the pool's home lane for the quanta.
#[derive(Debug)]
struct IdleLane(QueueId);

impl DeviceQueue for IdleLane {
    fn id(&self) -> QueueId {
        self.0
    }

    fn completed(&self) -> u64 {
        0
    }

    fn name(&self) -> &str {
        "idle"
    }
}

/// Host work; the quantum number 2 mod 3 fails (with an empty message: building one allocates nothing).
struct HostStage;

impl Stage<u64> for HostStage {
    fn run(&self, quantum: &u64, _cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        if quantum % 3 == 2 {
            return Err(StageError::Corrupt(String::new()));
        }
        Ok(Submitted::done())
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

/// The next frame the graph's source holds, else one a request of it makes.
fn next_frame(
    source: &Arc<dyn LatticeSource>,
    frames: &mut Consumer<FrameBox, Single>,
) -> Option<FrameBox> {
    let mut frame = None;
    source.pull(&mut |f| frame = Some(f), &mut |_| false, 1);
    if frame.is_none() {
        source.request(1);
        frame = frames.poll();
    }
    frame
}

fn run_frame(frame: FrameBox) {
    DefaultExecutor::new().run(frame);
}

/// Runs the frames queued, and counts them.
fn drain(world: &mut Harness) -> usize {
    let mut ran = 0;
    while let Some(frame) = next_frame(&world.source, &mut world.frames) {
        run_frame(frame);
        ran += 1;
    }
    ran
}

const WARM_UP: u64 = 300;
const MEASURED: u64 = 3_000;

struct Harness {
    graph: Arc<StageGraph<u64>>,
    source: Arc<dyn LatticeSource>,
    frames: Consumer<FrameBox, Single>,
    retired: Arc<AtomicUsize>,
}

/// Builds a two-stage lane-less graph whose quanta complete (`0 mod 3`), are killed (`1 mod 3`),
/// or fail at the root (`2 mod 3`).
fn build_graph() -> Harness {
    let pool = Arc::new(LanePool::new(vec![
        Arc::new(IdleLane(QueueId::next())) as Arc<dyn DeviceQueue>
    ]));
    let queue = MpscQueue::<FrameBox>::bounded(1024);
    let frames = queue.consumer();
    let mut spec = StageGraphSpec::new();
    for _ in 0..2 {
        spec.stage(StageSpec {
            name: "host",
            ordered: None,
            lanes: Vec::new(),
        });
    }
    spec.edge(StageId(0), StageId(1), EdgeKind::Submission)
        .unwrap();
    let retired = Arc::new(AtomicUsize::new(0));
    let counted = retired.clone();
    let graph = StageGraph::new_unattached(
        spec,
        vec![
            Arc::new(HostStage) as Arc<dyn Stage<u64>>,
            Arc::new(HostStage),
        ],
        GraphRuntime {
            completions: Completions::new(&pool),
            lanes: pool,
            clock: Clock::wall(),
            retries: Arc::default(),
            retry_backstop: DEFAULT_RETRY_BACKSTOP,
        },
        move |quantum, outcome| {
            let expected = counted.fetch_add(1, Ordering::Relaxed) as u64;
            assert_eq!(quantum, expected, "unexpected retired quantum");
            let as_expected = match quantum % 3 {
                0 => outcome == QuantumOutcome::Completed,
                1 => outcome == QuantumOutcome::Killed,
                _ => matches!(outcome, QuantumOutcome::Failed { .. }),
            };
            assert!(as_expected, "quantum {quantum}: {outcome:?}");
        },
    )
    .expect("a valid graph");
    let source = graph.source().expect("an unattached graph has a source");
    source
        .clone()
        .add_downstream(Arc::new(Collect(queue.producer())));
    Harness {
        graph,
        source,
        frames,
        retired,
    }
}

#[test]
fn a_quantum_with_no_lane_allocates_nothing_after_warm_up_and_runs_only_its_stages_frames() {
    assert_counting_allocator_live();
    let mut world = build_graph();
    let graph = world.graph.clone();
    let retired = world.retired.clone();

    let killed = Arc::new(AtomicBool::new(true));
    let alive = Arc::new(AtomicBool::new(false));
    // Per quantum number mod 3: run (2 stages, 2 frames), kill (the root's frame ends it: 1), abandon (the root fails:
    // 1 frame).
    let round = |world: &mut Harness, q: u64| {
        let kill = if q % 3 == 1 { &killed } else { &alive };
        let _ = graph.start(q, kill.clone(), Vec::new());
        let ran = drain(world);
        let expected = if q.is_multiple_of(3) { 2 } else { 1 };
        assert_eq!(ran, expected, "frames of quantum {q}");
    };
    for q in 0..WARM_UP {
        round(&mut world, q);
    }
    let before = allocations();
    for q in WARM_UP..WARM_UP + MEASURED {
        round(&mut world, q);
    }
    let allocated = allocations() - before;
    assert_eq!(
        retired.load(Ordering::Relaxed) as u64,
        WARM_UP + MEASURED,
        "every quantum retired in its own frames"
    );
    assert_eq!(graph.live(), 0);
    assert_eq!(
        allocated, 0,
        "{allocated} allocations over {MEASURED} quanta with no lane"
    );
}

#[test]
fn a_held_quantum_ref_retires_in_one_pooled_frame_with_no_allocations_after_warm_up() {
    assert_counting_allocator_live();
    let mut world = build_graph();
    let graph = world.graph.clone();
    let retired = world.retired.clone();

    let killed = Arc::new(AtomicBool::new(true));
    let alive = Arc::new(AtomicBool::new(false));
    // Per quantum number mod 3: run (2 stage frames + 1 Retire frame), kill (1 + 1), abandon (1 + 1).
    let round = |world: &mut Harness, q: u64| {
        let kill = if q % 3 == 1 { &killed } else { &alive };
        let retired_before = retired.load(Ordering::Relaxed);
        let hold = graph
            .start(q, kill.clone(), Vec::new())
            .expect("valid start");
        let stage_frames = drain(world);
        let expected_stage_frames = if q.is_multiple_of(3) { 2 } else { 1 };
        assert_eq!(
            stage_frames, expected_stage_frames,
            "stage frames of quantum {q}"
        );
        assert_eq!(
            retired.load(Ordering::Relaxed),
            retired_before,
            "quantum {q} must not retire while QuantumRef is held"
        );
        assert_eq!(
            graph.live(),
            1,
            "quantum {q} stays live while QuantumRef is held"
        );

        drop(hold);
        assert_eq!(
            retired.load(Ordering::Relaxed),
            retired_before,
            "dropping QuantumRef offers a pooled Retire frame rather than retiring inline"
        );

        let retire_frames = drain(world);
        assert_eq!(retire_frames, 1, "exactly one Retire frame for quantum {q}");
        assert_eq!(
            retired.load(Ordering::Relaxed),
            retired_before + 1,
            "quantum {q} retired in its Retire frame"
        );
        assert_eq!(
            graph.live(),
            0,
            "quantum {q} is no longer live after Retire frame"
        );
    };

    let before_warm_up = allocations();
    for q in 0..WARM_UP {
        round(&mut world, q);
    }
    assert!(
        allocations() > before_warm_up,
        "warming up allocates the pooled run and frames"
    );

    let before = allocations();
    for q in WARM_UP..WARM_UP + MEASURED {
        round(&mut world, q);
    }
    let allocated = allocations() - before;
    assert_eq!(
        retired.load(Ordering::Relaxed) as u64,
        WARM_UP + MEASURED,
        "every quantum retired via its pooled Retire frame"
    );
    assert_eq!(graph.live(), 0);
    assert_eq!(
        allocated, 0,
        "{allocated} allocations over {MEASURED} quanta retired via pooled Retire frames"
    );
}
