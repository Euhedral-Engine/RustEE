//! Shared lanes on the fake backend: any thread submits to a lane through `&self`, a stage of a graph submits to its
//! lane through its context, each retirement names the slot its callback fills, and what a stage holds for its work
//! is released by its `retired` hook once the device work ended. No GPU, no wall clock.
#![cfg(feature = "fake")]
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "test fixtures: the test locks its records and runs peer threads that stand in for workers"
)]

mod common;

use common::refill;
use euhedral_core::generics::AbstractExecutor;
use euhedral_core::impls::DefaultExecutor;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::Duration;

use euhedral_core::frames::Failure;
use euhedral_core::frames::FrameBox;
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_data_structures::queues::{Consumer, MpmcQueue, Multi, Producer};
use euhedral_gpu::fake::{FakeFault, FakeGpu, FakeKernel, FakeModule, FakeOp, FakeQueue};
use euhedral_gpu::{
    Args, CompileOptions, Gpu, GpuError, Lane, LaneEnqueue, LaneStream, Launch, Module,
    POISONED_STATUS, SharedLanes, StreamOptions, open_shared_lanes,
};
use euhedral_graph::{
    Clock, ControlError, EdgeKind, GraphRuntime, HostCompletion, HostFire, LaneControl, LaneId,
    Marker, QuantumOutcome, RetireSlot, Stage, StageCx, StageError, StageGraph, StageGraphSpec,
    StageSpec, Submitted, Timeline,
};

fn lock<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

fn gpu() -> Arc<FakeGpu> {
    let gpu = FakeGpu::new();
    gpu.define("add1", |mem, _launch, args| {
        let at = args.read::<u64>(0).unwrap();
        let word = mem.bytes_mut(at, 4)?;
        let v = u32::from_le_bytes(word.try_into().unwrap()) + 1;
        word.copy_from_slice(&v.to_le_bytes());
        Ok(())
    });
    gpu.define("boom", |_, _, _| Err(FakeFault::IllegalAddress));
    gpu
}

fn kernel(gpu: &Arc<FakeGpu>) -> FakeKernel {
    FakeModule::from_source(gpu, "// fake source", &CompileOptions::default())
        .unwrap()
        .kernel("add1")
        .unwrap()
}

fn boom(gpu: &Arc<FakeGpu>) -> FakeKernel {
    FakeModule::from_source(gpu, "// fake source", &CompileOptions::default())
        .unwrap()
        .kernel("boom")
        .unwrap()
}

fn word(gpu: &FakeGpu, at: u64) -> u32 {
    u32::from_le_bytes(gpu.read(at, 4).try_into().unwrap())
}

fn open(gpu: &Arc<FakeGpu>, lanes: usize) -> SharedLanes<FakeQueue> {
    open_with(gpu, lanes, 1024)
}

fn open_with(gpu: &Arc<FakeGpu>, lanes: usize, markers: u32) -> SharedLanes<FakeQueue> {
    let names = ["a", "b", "c", "d"];
    let specs: Vec<(&str, StreamOptions)> = names[..lanes]
        .iter()
        .map(|name| {
            (
                *name,
                StreamOptions {
                    markers,
                    ..StreamOptions::default()
                },
            )
        })
        .collect();
    open_shared_lanes(gpu, &specs).unwrap()
}

/// Eight threads submit a launch and make its marker on one lane, at once: every marker is distinct, the numbers are
/// contiguous, each launch ran once, and the device completes all of them.
#[test]
fn many_workers_submit_to_one_lane_and_every_marker_completes() {
    let gpu = gpu();
    let kernel = kernel(&gpu);
    let word_at = gpu.alloc(4);
    let lanes = open(&gpu, 1);
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    let markers = Mutex::new(Vec::new());
    let (workers, each) = if cfg!(miri) { (3, 4) } else { (8, 50) };
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                for _ in 0..each {
                    let marker = loop {
                        let made = lane.submit_marked(|q| {
                            // SAFETY: a live fake allocation.
                            unsafe {
                                q.launch(
                                    &kernel,
                                    Launch::linear(1, 1),
                                    &Args::new().device(word_at),
                                )
                            }
                        });
                        match made {
                            Ok(((), marker)) => break marker,
                            Err(GpuError::Busy) => {}
                            Err(other) => panic!("{other}"),
                        }
                    };
                    lock(&markers).push(marker);
                }
            });
        }
    });
    let mut values: Vec<u64> = lock(&markers).iter().map(|m| m.value).collect();
    values.sort_unstable();
    let total = (workers * each) as u64;
    assert_eq!(
        values,
        (1..=total).collect::<Vec<u64>>(),
        "distinct and contiguous"
    );
    gpu.run_until_idle();
    assert!(lock(&markers).iter().all(|m| lanes.queues.reached(*m)));
    assert_eq!(
        u64::from(word(&gpu, word_at)),
        total,
        "every launch ran once (a refused submission ran no work)"
    );
}

/// A submission that cannot be marked is refused before any of its work: the closure does not run.
#[test]
fn a_full_marker_ring_refuses_a_submission_before_its_work() {
    let gpu = gpu();
    let lanes = open_with(&gpu, 1, 1);
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    let ran = AtomicUsize::new(0);
    lane.submit_marked(|_| {
        ran.fetch_add(1, Ordering::SeqCst);
        Ok(())
    })
    .unwrap();
    let refused = lane.submit_marked(|_| {
        ran.fetch_add(1, Ordering::SeqCst);
        Ok(())
    });
    assert!(matches!(refused, Err(GpuError::Busy)));
    assert_eq!(ran.load(Ordering::SeqCst), 1, "the work was never entered");
    gpu.run_until_idle();
    lane.submit_marked(|_| {
        ran.fetch_add(1, Ordering::SeqCst);
        Ok(())
    })
    .unwrap();
    assert_eq!(ran.load(Ordering::SeqCst), 2, "the slot is free again");
}

/// A submission whose work fails leaves no marker and holds no slot.
#[test]
fn a_failed_submission_gives_its_marker_slot_back() {
    let gpu = gpu();
    let lanes = open_with(&gpu, 1, 1);
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    for _ in 0..3 {
        let failed: Result<((), _), _> =
            lane.submit_marked(|_| Err(GpuError::Invalid("the work was refused".into())));
        assert!(matches!(failed, Err(GpuError::Invalid(_))));
    }
    lane.submit_marked(|_| Ok(())).unwrap();
}

/// A submission whose closure panics gives its marker slot back, as one whose work fails does: more panics than the lane
/// has marker slots leave its capacity as it was.
#[test]
fn a_panicking_submission_gives_its_marker_slot_back() {
    let gpu = gpu();
    let lanes = open_with(&gpu, 1, 2);
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    for _ in 0..3 {
        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = lane.submit_marked(|_| -> Result<(), GpuError> { panic!("the work panicked") });
        }));
        assert!(panicked.is_err());
    }
    lane.mark().unwrap();
    lane.submit_marked(|_| Ok(())).unwrap();
    assert!(
        matches!(lane.submit_marked(|_| Ok(())), Err(GpuError::Busy)),
        "the lane holds exactly its two markers"
    );
}

/// The device's retirement callback only fills the slot its arm named.
#[test]
fn a_retirement_fills_the_slot_it_was_armed_with() {
    let gpu = gpu();
    let kernel = kernel(&gpu);
    let word_at = gpu.alloc(4);
    let lanes = open(&gpu, 1);
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    lane.submit(|q| {
        // SAFETY: a live fake allocation.
        unsafe { q.launch(&kernel, Launch::linear(1, 1), &Args::new().device(word_at)) }
    })
    .unwrap();
    let slot = Arc::new(RetireSlot::new());
    lane.notify_retired(&slot).unwrap();
    assert_eq!(slot.status(), None);
    gpu.run_until_idle();
    assert_eq!(slot.status(), Some(0));
    assert_eq!(lane.confirm_retired(0).map(|e| e.to_string()), None);
}

/// A shared-lane retirement armed behind a faulting kernel delivers the non-zero device error status to its
/// `RetireSlot` exactly once rather than hanging unanswered.
#[test]
fn a_device_fault_delivers_its_error_status_once_to_a_shared_lane_retire_slot() {
    let gpu = gpu();
    let fault = boom(&gpu);
    let lanes = open(&gpu, 1);
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    lane.submit(|q| {
        // SAFETY: the fake faulting kernel touches no memory.
        unsafe { q.launch(&fault, Launch::linear(1, 1), &Args::new()) }
    })
    .unwrap();
    let slot = Arc::new(RetireSlot::new());
    lane.notify_retired(&slot).unwrap();
    assert_eq!(slot.status(), None);
    gpu.run_until_idle();
    assert!(
        gpu.poisoned().is_none(),
        "the callback delivers the fault status before host-side confirmation poisons the device"
    );
    let status = slot
        .status()
        .expect("faulted stream must still fill its armed RetireSlot");
    assert_ne!(status, 0);
    assert_ne!(status, POISONED_STATUS);
    assert!(matches!(
        lane.confirm_retired(status),
        Some(ControlError::Failed(_))
    ));
    assert!(gpu.poisoned().is_some());
}

/// Two parties arm retirements on one lane: each reads the status of its own, however their arms and the device's
/// callbacks interleave, and nothing is claimed.
#[test]
fn parties_arming_on_one_lane_each_read_their_own_retirement() {
    let gpu = gpu();
    let kernel = kernel(&gpu);
    let word_at = gpu.alloc(4);
    let lanes = open(&gpu, 1);
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    let first = Arc::new(RetireSlot::new());
    let second = Arc::new(RetireSlot::new());
    lane.notify_retired(&first).unwrap();
    lane.submit(|q| {
        // SAFETY: a live fake allocation.
        unsafe { q.launch(&kernel, Launch::linear(1, 1), &Args::new().device(word_at)) }
    })
    .unwrap();
    lane.notify_retired(&second).unwrap();
    // The device reaches the first retirement before the launch and the second after it.
    while first.status().is_none() {
        assert!(gpu.step());
    }
    assert_eq!(word(&gpu, word_at), 0, "the launch is behind the first");
    assert_eq!(second.status(), None, "the second is not the first's");
    gpu.run_until_idle();
    assert_eq!(second.status(), Some(0));
    assert_eq!(word(&gpu, word_at), 1);
}

#[test]
fn many_parties_arming_at_once_each_see_exactly_their_own_retirement() {
    let gpu = gpu();
    let lanes = open(&gpu, 1);
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();
    let (parties, rounds) = if cfg!(miri) { (3, 3) } else { (8, 40) };
    let slots: Vec<Arc<RetireSlot>> = (0..parties * rounds)
        .map(|_| Arc::new(RetireSlot::new()))
        .collect();
    std::thread::scope(|scope| {
        for party in 0..parties {
            let (lane, slots) = (&lane, &slots);
            scope.spawn(move || {
                for round in 0..rounds {
                    lane.notify_retired(&slots[party * rounds + round]).unwrap();
                }
            });
        }
    });
    gpu.run_until_idle();
    assert!(slots.iter().all(|c| c.status() == Some(0)), "each its own");
}

// ---- a stage graph whose stages submit to their lanes ----

/// The receiver of the graph's source: the frames a `request` delivers wait in its queue for the workers.
struct Collect(Producer<FrameBox, Multi>);

impl LatticeTerminal for Collect {
    fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Collect {
    fn push(&self, frame: FrameBox) {
        assert!(self.0.offer(frame).is_ok(), "the delivery queue has room");
    }

    fn on_complete(&self) {}

    fn on_error(&self, _: Failure) {}
}

fn run_frame(frame: FrameBox) {
    DefaultExecutor::new().run(frame);
}

struct Counted(Arc<AtomicUsize>);

impl Drop for Counted {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

/// A quantum of the tests: its number, and what its stages hold for their work (the host buffers a copy reads).
struct Batch {
    id: u64,
    held: Mutex<Vec<Counted>>,
}

impl Batch {
    fn new(id: u64) -> Self {
        Self {
            id,
            held: Mutex::default(),
        }
    }
}

/// A stage that orders itself behind the markers it was given, submits a launch on its lane with its marker (any `Busy`
/// comes before the work), holds a value for the launch, and releases it in its retirement hook.
struct Launches {
    kernel: FakeKernel,
    word: u64,
    holds: Option<Arc<AtomicUsize>>,
    runs: Arc<AtomicUsize>,
    hooks: Arc<AtomicUsize>,
    /// When set, the stage also has host work, and keeps its fire here for the test to fire.
    host: Arc<Mutex<Option<Vec<HostFire>>>>,
}

impl Stage<Batch, FakeQueue> for Launches {
    fn run(&self, q: &Batch, cx: &StageCx<'_, FakeQueue>) -> Result<Submitted, StageError> {
        self.runs.fetch_add(1, Ordering::SeqCst);
        let lane = cx.lane_handle().expect("a stage with a lane");
        for marker in cx.waits {
            lane.await_marker(*marker)
                .map_err(|e| StageError::Corrupt(e.to_string()))?;
        }
        let made = lane.submit_marked(|e| {
            // SAFETY: a live fake allocation.
            unsafe {
                e.launch(
                    &self.kernel,
                    Launch::linear(1, 1),
                    &Args::new().device(self.word),
                )
            }
        });
        match made {
            Ok(((), marker)) => {
                if let Some(count) = &self.holds {
                    lock(&q.held).push(Counted(count.clone()));
                }
                let mut host = lock(&self.host);
                let Some(fires) = host.as_mut() else {
                    return Ok(Submitted::marker(marker));
                };
                let (completion, fire) = HostCompletion::new();
                fires.push(fire);
                Ok(Submitted {
                    marker: Some(marker),
                    completion: Some(completion),
                })
            }
            Err(GpuError::Busy) => Err(StageError::Retry),
            Err(e) => Err(StageError::Corrupt(e.to_string())),
        }
    }

    fn retired(&self, q: &Batch, _committed: bool) {
        self.hooks.fetch_add(1, Ordering::SeqCst);
        lock(&q.held).clear();
    }
}

type Retired = Arc<Mutex<Vec<(u64, QuantumOutcome)>>>;

struct Fixture {
    gpu: Arc<FakeGpu>,
    lanes: SharedLanes<FakeQueue>,
    graph: Arc<StageGraph<Batch, FakeQueue>>,
    frames: Consumer<FrameBox, Multi>,
    source: Arc<dyn LatticeSource>,
    retired: Retired,
    word: u64,
    runs: Arc<AtomicUsize>,
    hooks: Arc<AtomicUsize>,
    held: Arc<AtomicUsize>,
    host: Arc<Mutex<Option<Vec<HostFire>>>>,
}

impl Fixture {
    fn pump(&self) {
        for _ in 0..10_000 {
            while let Some(frame) = self.frames.poll() {
                run_frame(frame);
            }
            match refill(&*self.source) {
                Some(frame) => run_frame(frame),
                // A request delivers its frame to the receiver's queue.
                None => match self.frames.poll() {
                    Some(frame) => run_frame(frame),
                    None => return,
                },
            }
        }
        panic!("frames never ran out: a retry keeps firing without the device moving");
    }

    /// Steps the device one operation at a time, pumping, until the quantum concludes.
    fn conclude(&self) {
        self.pump();
        while lock(&self.retired).is_empty() {
            assert!(
                self.gpu.step(),
                "the device went idle before the quantum concluded"
            );
            self.pump();
        }
    }

    /// Runs device and frames until nothing moves.
    fn settle(&self) {
        for _ in 0..10_000 {
            self.pump();
            if self.gpu.run_until_idle() == 0 {
                self.pump();
                return;
            }
        }
        panic!("the device never went idle: work keeps being submitted");
    }

    fn start(&self, id: u64) {
        let _ = self.graph.start(Batch::new(id), None, Some(0));
    }
}

fn fixture(
    markers: u32,
    stages: &[Vec<LaneId>],
    edges: &[(usize, usize)],
    kernel_of: impl Fn(&Arc<FakeGpu>) -> FakeKernel,
) -> Fixture {
    let gpu = gpu();
    let kernel = kernel_of(&gpu);
    let at = gpu.alloc(4);
    let lanes = open_with(&gpu, 2, markers);
    let (_, queue_producer, queue_consumer) = MpmcQueue::<FrameBox>::bounded_with_handles(256);
    let frames: Consumer<FrameBox, Multi> = queue_consumer;
    let mut spec = StageGraphSpec::new();
    let ids: Vec<_> = stages
        .iter()
        .map(|allowed| {
            spec.stage(StageSpec {
                name: "s",
                lanes: allowed.clone(),
            })
        })
        .collect();
    for &(a, b) in edges {
        spec.edge(ids[a], ids[b], EdgeKind::Submission).unwrap();
    }
    // The user's health check: a poisoned device is declared dead, and every frame waiting for it is released.
    let device = gpu.clone();
    let pool = lanes.pool.clone();
    spec.set_health_check(move |_| {
        if device.poisoned().is_some() {
            pool.declare_dead();
        }
    });
    let retired: Retired = Arc::new(Mutex::new(Vec::new()));
    let log = retired.clone();
    let runs = Arc::new(AtomicUsize::new(0));
    let hooks = Arc::new(AtomicUsize::new(0));
    let held = Arc::new(AtomicUsize::new(0));
    let host: Arc<Mutex<Option<Vec<HostFire>>>> = Arc::default();
    let impls = stages
        .iter()
        .map(|_| {
            Arc::new(Launches {
                kernel: kernel.clone(),
                word: at,
                holds: Some(held.clone()),
                runs: runs.clone(),
                hooks: hooks.clone(),
                host: host.clone(),
            }) as Arc<dyn Stage<Batch, FakeQueue>>
        })
        .collect();
    let graph = StageGraph::new_unattached(
        spec,
        impls,
        GraphRuntime {
            lanes: lanes.pool.clone(),
            clock: Clock::wall(),
            retries: Arc::default(),
            // A retry waits for a lane's progress only: the clock never wakes it, so a slow run (Miri) cannot spin it.
            retry_backstop: Duration::from_secs(3600),
        },
        move |q: Batch, outcome| lock(&log).push((q.id, outcome)),
    )
    .unwrap();
    let source = graph.source().expect("an unattached graph has a source");
    source
        .clone()
        .add_downstream(Arc::new(Collect(queue_producer)));
    Fixture {
        gpu,
        lanes,
        graph,
        frames,
        source,
        retired,
        word: at,
        runs,
        hooks,
        held,
        host,
    }
}

#[test]
fn a_stage_submits_on_its_lane_and_a_successor_on_another_lane_awaits_its_marker() {
    let f = fixture(1024, &[vec![LaneId(0)], vec![LaneId(1)]], &[(0, 1)], kernel);
    f.start(7);
    f.pump();
    assert!(
        lock(&f.retired).is_empty(),
        "the device has not run: the boundary is ahead"
    );
    assert_eq!(f.gpu.log(), [], "nothing ran on the device yet");
    f.settle();
    assert_eq!(
        *lock(&f.retired),
        [(7, QuantumOutcome::Completed)],
        "the boundary covers both lanes"
    );
    assert_eq!(word(&f.gpu, f.word), 2);
    let log = f.gpu.log();
    let mark = log
        .iter()
        .position(|op| *op == FakeOp::Mark { lane: 0, value: 1 })
        .expect("the first stage's marker");
    let second = log
        .iter()
        .position(|op| matches!(op, FakeOp::Launch { lane: 1, .. }))
        .expect("the second stage's launch");
    let wait = log
        .iter()
        .position(|op| *op == FakeOp::Await { lane: 1, value: 1 })
        .expect("the second lane waited for the marker");
    assert!(mark < wait && wait < second, "{log:?}");
}

/// Java `quiesce`: the lanes a quantum used join its home lane on the device, and the one retirement armed there ends
/// the quantum: it does not end before the work of every lane did.
#[test]
fn a_quantum_does_not_retire_before_the_work_of_every_lane_it_used_ran() {
    let f = fixture(
        1024,
        &[vec![LaneId(0)], vec![LaneId(1)], vec![LaneId(0), LaneId(1)]],
        &[(0, 2), (1, 2)],
        kernel,
    );
    f.start(1);
    f.pump();
    // Run the device one operation at a time: the quantum retires only on the last.
    while f.gpu.step() {
        f.pump();
        if word(&f.gpu, f.word) < 3 {
            assert!(
                lock(&f.retired).is_empty(),
                "retired with only {} of 3 launches run",
                word(&f.gpu, f.word)
            );
        }
    }
    f.pump();
    assert_eq!(word(&f.gpu, f.word), 3);
    assert_eq!(*lock(&f.retired), [(1, QuantumOutcome::Completed)]);
}

/// What a stage holds for its work is released by its hook once the device work ended, and by nothing earlier: not by
/// a retirement another party armed on the lane while the stage's work was queued.
#[test]
fn what_a_stage_holds_is_released_by_its_hook_after_the_work_and_never_before() {
    let f = fixture(1024, &[vec![LaneId(0)]], &[], kernel);
    // Another party arms a retirement on the lane, then the stage submits behind it: the party's fires first, with the
    // stage's launch still queued.
    let other = Arc::new(RetireSlot::new());
    f.lanes
        .pool
        .lane(LaneId(0))
        .unwrap()
        .notify_retired(&other)
        .unwrap();
    f.start(1);
    f.pump();
    assert_eq!(f.held.load(Ordering::SeqCst), 0, "held, not yet dropped");
    while other.status().is_none() {
        assert!(f.gpu.step());
        f.pump();
    }
    assert_eq!(
        word(&f.gpu, f.word),
        0,
        "the stage's launch is still queued"
    );
    assert_eq!(
        f.held.load(Ordering::SeqCst),
        0,
        "another party's retirement releases nothing of the stage's"
    );
    f.settle();
    assert_eq!(word(&f.gpu, f.word), 1);
    assert_eq!(f.hooks.load(Ordering::SeqCst), 1);
    assert_eq!(
        f.held.load(Ordering::SeqCst),
        1,
        "released once, by the hook"
    );
    assert_eq!(*lock(&f.retired), [(1, QuantumOutcome::Completed)]);
}

/// Quanta one after another do not pile up what their stages hold: each is released as its quantum retires.
#[test]
fn values_held_by_stages_are_released_once_their_quanta_retire() {
    const QUANTA: u64 = 50;
    let f = fixture(1024, &[vec![LaneId(0)]], &[], kernel);
    for q in 1..=QUANTA {
        f.start(q);
        f.settle();
    }
    assert_eq!(
        lock(&f.retired).len(),
        QUANTA as usize,
        "every quantum retired"
    );
    assert!(
        lock(&f.retired)
            .iter()
            .all(|(_, o)| *o == QuantumOutcome::Completed)
    );
    assert_eq!(f.hooks.load(Ordering::SeqCst), QUANTA as usize);
    assert_eq!(f.held.load(Ordering::SeqCst), QUANTA as usize);
}

/// A stage whose mark is refused is retried before it submitted anything: a ring of one marker, two stages on one
/// lane, and each stage's work runs once.
#[test]
fn a_busy_marker_ring_makes_a_stage_retry_without_running_its_work_twice() {
    let f = fixture(1, &[vec![LaneId(0)], vec![LaneId(0)]], &[(0, 1)], kernel);
    f.start(1);
    f.settle();
    assert_eq!(*lock(&f.retired), [(1, QuantumOutcome::Completed)]);
    assert_eq!(
        word(&f.gpu, f.word),
        2,
        "two stages each launch once, though one was retried"
    );
    assert!(
        f.runs.load(Ordering::SeqCst) > 2,
        "the second stage was retried at least once"
    );
}

/// A device fault surfaces on the quantum's retirement as a failure of the quantum, and its hooks run, uncommitted.
#[test]
fn a_device_fault_fails_the_quantum_at_its_retirement_and_the_hooks_still_run() {
    let f = fixture(1024, &[vec![LaneId(0)]], &[], boom);
    f.start(1);
    f.settle();
    let retired = lock(&f.retired).clone();
    assert!(
        matches!(&retired[..], [(1, QuantumOutcome::TimelineFailed { .. })]),
        "{retired:?}"
    );
    assert_eq!(f.hooks.load(Ordering::SeqCst), 1);
    assert_eq!(f.held.load(Ordering::SeqCst), 1);
}

/// A quantum concludes once, from the device's retire callback alone, and the work before
/// the arming had run when it concluded. (Fails if the callback does not arrive.)
#[test]
fn a_quantum_concludes_once_from_the_retire_callback_after_the_work_before_it() {
    let f = fixture(1024, &[vec![LaneId(0)]], &[], kernel);
    f.start(1);
    f.pump();
    assert!(lock(&f.retired).is_empty(), "the work is still queued");
    assert_eq!(word(&f.gpu, f.word), 0);
    f.conclude();
    assert_eq!(
        word(&f.gpu, f.word),
        1,
        "the work ran before the quantum ended"
    );
    assert_eq!(*lock(&f.retired), [(1, QuantumOutcome::Completed)]);
    assert_eq!(f.hooks.load(Ordering::SeqCst), 1);
    f.settle();
    assert_eq!(lock(&f.retired).len(), 1, "concluded once");
}

/// A quantum with host work concludes once, after the device's callback and the host fire, in either order. (Fails if
/// the retirement or the fire concludes the quantum alone.)
#[test]
fn a_quantum_with_host_work_concludes_after_the_callback_and_the_fire_in_either_order() {
    for fire_first in [true, false] {
        let f = fixture(1024, &[vec![LaneId(0)]], &[], kernel);
        *lock(&f.host) = Some(Vec::new());
        f.start(1);
        f.pump();
        let fire = lock(&f.host)
            .as_mut()
            .unwrap()
            .pop()
            .expect("the stage ran");
        if fire_first {
            fire.fire();
            f.pump();
            assert!(lock(&f.retired).is_empty(), "the device work is not done");
            f.conclude();
        } else {
            while f.gpu.step() {}
            f.pump();
            assert!(lock(&f.retired).is_empty(), "the host work is not done");
            fire.fire();
            f.conclude();
        }
        assert_eq!(*lock(&f.retired), [(1, QuantumOutcome::Completed)]);
        f.settle();
        assert_eq!(lock(&f.retired).len(), 1, "concluded once");
    }
}

/// A device fault reaches the quantum through the callback's status alone, as `TimelineFailed`, once.
#[test]
fn a_fault_status_from_the_retire_callback_fails_the_quantum_once() {
    let f = fixture(1024, &[vec![LaneId(0)]], &[], boom);
    f.start(1);
    f.conclude();
    let retired = lock(&f.retired).clone();
    assert!(
        matches!(&retired[..], [(1, QuantumOutcome::TimelineFailed { .. })]),
        "{retired:?}"
    );
    assert_eq!(f.hooks.load(Ordering::SeqCst), 1);
}

/// The closure of a marked submission is given the lane's raw stream for library calls (in a direct or a held submission
/// too); a refused marker comes before the closure, so no library call is made.
#[test]
fn the_raw_stream_of_a_lane_is_lent_inside_a_submission_and_only_after_its_marker_is_claimed() {
    let gpu = gpu();
    let lanes = open_with(&gpu, 2, 1);
    let lane = lanes.pool.lane(LaneId(1)).unwrap().clone();
    let seen = Mutex::new(Vec::new());
    lane.submit_marked(|q| {
        lock(&seen).push(q.raw_stream().expect("a lane lends its stream").as_raw());
        Ok(())
    })
    .unwrap();
    let raw = lock(&seen)[0];
    assert_eq!(raw.lane, LaneId(1), "the lane's own stream");
    // The ring of one marker is full: the next submission is refused before its closure runs.
    let refused = lane.submit_marked(|q| {
        lock(&seen).push(q.raw_stream().unwrap().as_raw());
        Ok(())
    });
    assert!(matches!(refused, Err(GpuError::Busy)));
    assert_eq!(
        lock(&seen).len(),
        1,
        "no library call is made behind a refused marker"
    );
    // A held submission (what a recurring sequence's body runs in directly) lends it too.
    let mut hold = euhedral_gpu::GraphHold::new();
    lane.submit_held(&mut hold, |q| {
        assert_eq!(q.raw_stream().expect("lent").as_raw(), raw);
        Ok(())
    })
    .unwrap();
}

/// When the marker ring is full, `submit_marked_after` refuses with `Err(Busy)` before enqueuing any wait and without
/// calling `f`.
#[test]
fn submit_marked_after_full_ring_enqueues_no_wait_and_skips_work() {
    let gpu = gpu();
    let lanes = open_with(&gpu, 2, 1);
    let lane_a = lanes.pool.lane(LaneId(0)).unwrap().clone();
    let lane_b = lanes.pool.lane(LaneId(1)).unwrap().clone();

    let (_, m_a) = lane_a.submit_marked(|_| Ok(())).unwrap();
    // Fill lane B's single marker slot.
    lane_b.submit_marked(|_| Ok(())).unwrap();

    let ran = AtomicUsize::new(0);
    let refused = lane_b.submit_marked_after(&[m_a], |_| {
        ran.fetch_add(1, Ordering::SeqCst);
        Ok(())
    });
    assert!(matches!(refused, Err(GpuError::Busy)));
    assert_eq!(ran.load(Ordering::SeqCst), 0, "work must not run on Busy");

    gpu.run_until_idle();
    assert!(
        !gpu.log()
            .iter()
            .any(|op| matches!(op, FakeOp::Await { .. })),
        "no wait may be enqueued when marker claim is refused: {:?}",
        gpu.log()
    );
}

/// `submit_marked_after` enqueues cross-lane waits before `f`'s operations and records its marker after `f`'s
/// operations, ordering `f`'s work behind all awaited markers while skipping same-lane and already-completed markers.
#[test]
fn submit_marked_after_orders_waits_before_work_and_marker_after_work() {
    let gpu = gpu();
    let k = kernel(&gpu);
    let word_at = gpu.alloc(4);
    let lanes = open_with(&gpu, 3, 4);
    let lane_a = lanes.pool.lane(LaneId(0)).unwrap().clone();
    let lane_b = lanes.pool.lane(LaneId(1)).unwrap().clone();
    let lane_c = lanes.pool.lane(LaneId(2)).unwrap().clone();

    // An already-completed marker on lane A and a still-pending same-lane marker on lane C should add no device wait.
    let (_, done_a) = lane_a.submit_marked(|_| Ok(())).unwrap();
    gpu.run_until_idle();
    assert!(lanes.queues.reached(done_a));
    let (_, same_c) = lane_c.submit_marked(|_| Ok(())).unwrap();
    assert!(!lanes.queues.reached(same_c));

    let (_, m1) = lane_a
        .submit_marked(|q| {
            // SAFETY: live fake allocation.
            unsafe { q.launch(&k, Launch::linear(1, 1), &Args::new().device(word_at)) }
        })
        .unwrap();
    let (_, m2) = lane_b
        .submit_marked(|q| {
            // SAFETY: live fake allocation.
            unsafe { q.launch(&k, Launch::linear(1, 1), &Args::new().device(word_at)) }
        })
        .unwrap();

    let (ret, m_c) = lane_c
        .submit_marked_after(&[done_a, same_c, m1, m2], |q| {
            // SAFETY: live fake allocation.
            unsafe { q.launch(&k, Launch::linear(1, 1), &Args::new().device(word_at)) }?;
            Ok(42u32)
        })
        .unwrap();
    assert_eq!(ret, 42);

    // Step through until idle and inspect lane C's operations after its initial mark.
    gpu.run_until_idle();
    assert!(lanes.queues.reached(m_c));
    assert_eq!(word(&gpu, word_at), 3);

    let log = gpu.log();
    let pos_m1 = log
        .iter()
        .position(|op| {
            *op == FakeOp::Mark {
                lane: 0,
                value: m1.value,
            }
        })
        .expect("m1 recorded");
    let pos_m2 = log
        .iter()
        .position(|op| {
            *op == FakeOp::Mark {
                lane: 1,
                value: m2.value,
            }
        })
        .expect("m2 recorded");
    let pos_await1 = log
        .iter()
        .position(|op| {
            *op == FakeOp::Await {
                lane: 2,
                value: m1.value,
            }
        })
        .expect("lane C awaited m1");
    let pos_await2 = log
        .iter()
        .position(|op| {
            *op == FakeOp::Await {
                lane: 2,
                value: m2.value,
            }
        })
        .expect("lane C awaited m2");
    let pos_launch_c = log
        .iter()
        .position(|op| {
            matches!(
                op,
                FakeOp::Launch {
                    lane: 2,
                    kernel,
                    ..
                } if kernel == "add1"
            )
        })
        .expect("lane C launched");
    let pos_mark_c = log
        .iter()
        .position(|op| {
            *op == FakeOp::Mark {
                lane: 2,
                value: m_c.value,
            }
        })
        .expect("lane C marked");

    assert!(pos_m1 < pos_await1, "await m1 ran after m1 completed");
    assert!(pos_m2 < pos_await2, "await m2 ran after m2 completed");
    assert!(
        pos_await1 < pos_launch_c && pos_await2 < pos_launch_c,
        "waits ran before lane C's work"
    );
    assert!(
        pos_launch_c < pos_mark_c,
        "lane C's marker ran after its work"
    );
    // Only the two pending cross-lane markers produced device waits (done_a and same_c were skipped).
    let awaits_on_c = log
        .iter()
        .filter(|op| matches!(op, FakeOp::Await { lane: 2, .. }))
        .count();
    assert_eq!(awaits_on_c, 2);
}

/// `submit_marked_after` with an empty wait slice behaves identically to `submit_marked`.
#[test]
fn submit_marked_after_empty_waits_matches_submit_marked() {
    let gpu = gpu();
    let k = kernel(&gpu);
    let word_at = gpu.alloc(4);
    let lanes = open_with(&gpu, 1, 2);
    let lane = lanes.pool.lane(LaneId(0)).unwrap().clone();

    let (v1, m1) = lane
        .submit_marked_after(&[], |q| {
            // SAFETY: live fake allocation.
            unsafe { q.launch(&k, Launch::linear(1, 1), &Args::new().device(word_at)) }?;
            Ok(7u32)
        })
        .unwrap();
    assert_eq!(v1, 7);
    assert_eq!(m1.value, 1);
    gpu.run_until_idle();
    assert!(lanes.queues.reached(m1));
    assert_eq!(word(&gpu, word_at), 1);
    assert!(
        !gpu.log()
            .iter()
            .any(|op| matches!(op, FakeOp::Await { .. })),
        "no wait enqueued for empty waits"
    );
}

/// An error from `f` inside `submit_marked_after` gives up the claimed marker cleanly without leaking a slot.
#[test]
fn submit_marked_after_error_from_closure_releases_marker_slot() {
    let gpu = gpu();
    let lanes = open_with(&gpu, 2, 1);
    let lane_a = lanes.pool.lane(LaneId(0)).unwrap().clone();
    let lane_b = lanes.pool.lane(LaneId(1)).unwrap().clone();

    let (_, m_a) = lane_a.submit_marked(|_| Ok(())).unwrap();
    for _ in 0..3 {
        let failed: Result<((), _), _> =
            lane_b.submit_marked_after(&[m_a], |_| Err(GpuError::Invalid("rejected".into())));
        assert!(matches!(failed, Err(GpuError::Invalid(_))));
    }
    // The single slot on lane B is still available.
    let (_, m_b) = lane_b.submit_marked_after(&[m_a], |_| Ok(())).unwrap();
    gpu.run_until_idle();
    assert!(lanes.queues.reached(m_b));
}

/// Work enqueued by a `submit` or `submit_marked_after` closure before returning `Err` still
/// completes strictly ahead of the next submission on the same lane.
#[test]
fn lane_error_after_enqueue_orders_ahead_of_next_submission() {
    let gpu = gpu();
    let lanes = open_with(&gpu, 2, 1);
    let lane_a = lanes.pool.lane(LaneId(0)).unwrap().clone();
    let lane_b = lanes.pool.lane(LaneId(1)).unwrap().clone();

    // Case 1: `Lane::submit` closure enqueues device work, then returns `Err`.
    let buf = gpu.alloc(4);
    let snap = gpu.alloc(4);
    let failed: Result<(), GpuError> = lane_a.submit(|q| {
        // SAFETY: `buf` is a live 4-byte fake device allocation.
        unsafe { q.memset(buf, 0x11, 4)? };
        Err(GpuError::Invalid("after submit enqueue".into()))
    });
    assert!(matches!(failed, Err(GpuError::Invalid(_))));

    let (_, done_a) = lane_a
        .submit_marked(|q| {
            // SAFETY: `buf` and `snap` are disjoint live 4-byte fake device allocations.
            unsafe {
                q.copy_on_device(snap, buf, 4)?;
                q.memset(buf, 0x22, 4)
            }
        })
        .unwrap();
    gpu.run_until_idle();
    assert!(lanes.queues.reached(done_a));
    assert_eq!(
        word(&gpu, snap),
        0x1111_1111,
        "next submit must observe work enqueued before Err"
    );
    assert_eq!(word(&gpu, buf), 0x2222_2222);

    // Case 2: `Lane::submit_marked_after` with a cross-lane wait enqueues device work, then returns
    // `Err`. The enqueued work runs behind the wait and strictly ahead of the next submission, and
    // the single marker slot on `lane_b` is released for the next submission.
    let shared_buf = gpu.alloc(4);
    let mid_snap = gpu.alloc(4);
    let after_snap = gpu.alloc(4);
    let (_, m_a) = lane_a
        .submit_marked(|q| {
            // SAFETY: `shared_buf` is a live 4-byte fake device allocation.
            unsafe { q.memset(shared_buf, 0xaa, 4) }
        })
        .unwrap();

    let failed_after: Result<((), _), _> = lane_b.submit_marked_after(&[m_a], |q| {
        // SAFETY: `shared_buf` and `mid_snap` are disjoint live 4-byte fake device allocations.
        unsafe {
            q.copy_on_device(mid_snap, shared_buf, 4)?;
            q.memset(shared_buf, 0xbb, 4)?;
        }
        Err(GpuError::Invalid(
            "after submit_marked_after enqueue".into(),
        ))
    });
    assert!(matches!(failed_after, Err(GpuError::Invalid(_))));

    let (_, done_b) = lane_b
        .submit_marked(|q| {
            // SAFETY: `shared_buf` and `after_snap` are disjoint live 4-byte fake device allocations.
            unsafe {
                q.copy_on_device(after_snap, shared_buf, 4)?;
                q.memset(shared_buf, 0xcc, 4)
            }
        })
        .unwrap();
    gpu.run_until_idle();
    assert!(lanes.queues.reached(done_b));
    assert_eq!(
        word(&gpu, mid_snap),
        0xaaaa_aaaa,
        "failing closure's work must still order behind its cross-lane wait"
    );
    assert_eq!(
        word(&gpu, after_snap),
        0xbbbb_bbbb,
        "next submission on lane_b must observe work enqueued before Err"
    );
    assert_eq!(word(&gpu, shared_buf), 0xcccc_cccc);
}

/// A foreign-pool or never-made marker anywhere in `waits` is rejected before claiming a slot or enqueuing any wait,
/// leaving zero partial waits and never calling `f`.
#[test]
fn submit_marked_after_rejects_invalid_or_foreign_wait_with_zero_partial_waits() {
    let gpu = gpu();
    let lanes_a = open_with(&gpu, 2, 1);
    let lanes_b = open_with(&gpu, 1, 1);
    let lane0 = lanes_a.pool.lane(LaneId(0)).unwrap().clone();
    let lane1 = lanes_a.pool.lane(LaneId(1)).unwrap().clone();
    let foreign_lane = lanes_b.pool.lane(LaneId(0)).unwrap().clone();

    let (_, valid_m) = lane0.submit_marked(|_| Ok(())).unwrap();
    let (_, foreign_m) = foreign_lane.submit_marked(|_| Ok(())).unwrap();

    // Valid marker first, foreign marker second: must reject up front with zero waits enqueued.
    let ran = AtomicUsize::new(0);
    let err = lane1.submit_marked_after(&[valid_m, foreign_m], |_| {
        ran.fetch_add(1, Ordering::SeqCst);
        Ok(())
    });
    assert!(matches!(err, Err(GpuError::Invalid(_))), "{err:?}");
    assert_eq!(ran.load(Ordering::SeqCst), 0);

    // Valid marker first, never-made marker on same lane second: must also reject with zero waits.
    let never_made = Marker::new(lane1.id(), lane1.lane(), 99);
    let err = lane1.submit_marked_after(&[valid_m, never_made], |_| {
        ran.fetch_add(1, Ordering::SeqCst);
        Ok(())
    });
    assert!(matches!(err, Err(GpuError::Invalid(_))), "{err:?}");
    assert_eq!(ran.load(Ordering::SeqCst), 0);

    // Neither rejection leaked lane 1's single marker slot.
    let (_, ok_m) = lane1.submit_marked(|_| Ok(())).unwrap();
    gpu.run_until_idle();
    assert!(lanes_a.queues.reached(ok_m));
    assert!(
        !gpu.log()
            .iter()
            .any(|op| matches!(op, FakeOp::Await { .. })),
        "no partial wait may be enqueued when waits contains an invalid marker: {:?}",
        gpu.log()
    );
}

/// Both lanes fault in turn; whichever lane faults, the quantum's retirement is never answered, and only the health
/// check ends the wait.
#[test]
fn a_quantum_behind_a_faulted_lane_ends_device_failed_once_the_health_check_declares_the_device_dead()
 {
    for (first, second) in [(0, 1), (1, 0)] {
        let f = fixture(
            1024,
            &[vec![LaneId(first)], vec![LaneId(second)]],
            &[(0, 1)],
            boom,
        );
        f.start(7);
        f.settle();
        assert_eq!(
            f.graph.live(),
            1,
            "lanes {first},{second}: the retirement is never answered"
        );
        f.gpu.observe_fault();
        f.settle();
        assert!(f.gpu.poisoned().is_some());
        f.settle();
        assert_eq!(
            f.graph.live(),
            0,
            "lanes {first},{second}: the quantum retired"
        );
        assert!(
            matches!(
                lock(&f.retired)[..],
                [(7, QuantumOutcome::TimelineFailed { .. })]
            ),
            "lanes {first},{second}: {:?}",
            lock(&f.retired)
        );
        f.graph.complete_gracefully();
        f.graph.kill_all_and_complete();
        f.settle();
        assert!(
            f.source.is_complete(),
            "lanes {first},{second}: the graph completed"
        );
    }
}
