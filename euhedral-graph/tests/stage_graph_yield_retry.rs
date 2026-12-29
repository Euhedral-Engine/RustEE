//! Deterministic tests for `StageError::Yield`, `StageError::RetryAt`, gate contract checks, and
//! `StageGraphSpec::set_readiness`.

use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock, Weak};
use std::time::Duration;

use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader};
use euhedral_core::generics::{
    AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal, SourceCell,
};
use euhedral_core::impls::DefaultExecutor;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_graph::testing::StepClock;
use euhedral_graph::{
    Clock, EdgeKind, Gate, GateRef, GraphRuntime, LanePool, QuantumOutcome, QueueId, RetryCounts,
    Stage, StageCx, StageError, StageGraph, StageGraphSpec, StageId, StageSpec, Submitted,
    Timeline,
};

#[derive(Debug)]
struct HandLane {
    id: QueueId,
    completed: AtomicU64,
}

impl HandLane {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            id: QueueId::next(),
            completed: AtomicU64::new(0),
        })
    }

    fn advance(&self) {
        self.completed.fetch_add(1, Ordering::AcqRel);
    }
}

impl Timeline for HandLane {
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

struct Collect(Producer<FrameBox, Multi>);

impl LatticeTerminal for Collect {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Collect {
    fn push(&self, frame: FrameBox) {
        assert!(self.0.offer(frame).is_ok(), "test receiver queue overflow");
    }

    fn on_complete(&self) {}

    fn on_error(&self, _failure: Failure) {}
}

struct Driver {
    source: Arc<dyn LatticeSource>,
    frames: Consumer<FrameBox, Single>,
}

impl Driver {
    fn new<Q: Send + Sync + 'static>(graph: &Arc<StageGraph<Q>>) -> Self {
        let source = graph.source().expect("unattached graph has a source");
        let (_, queue_producer, frames) = MpscQueue::<FrameBox>::bounded_with_handles(1024);
        source
            .clone()
            .add_downstream(Arc::new(Collect(queue_producer)));
        Self { source, frames }
    }

    fn pull_one(&self) -> Option<FrameBox> {
        let mut frame = None;
        self.source
            .pull(&mut |f| frame = Some(f), &mut |_| false, 1);
        frame
    }

    fn request(&mut self, demand: u64) -> Vec<FrameBox> {
        self.source.request(demand);
        let mut out = Vec::new();
        while let Some(frame) = self.frames.poll() {
            out.push(frame);
        }
        out
    }

    fn next_frame(&mut self) -> Option<FrameBox> {
        if let Some(frame) = self.pull_one() {
            return Some(frame);
        }
        self.source.request(1);
        self.frames.poll()
    }

    /// Runs every currently ready frame until no more are ready; returns how many frames ran.
    fn drain_ready(&mut self) -> usize {
        let mut ran = 0;
        while let Some(frame) = self.next_frame() {
            DefaultExecutor::new().run(frame);
            ran += 1;
        }
        ran
    }
}

fn runtime_with_step_clock(
    backstop: Duration,
) -> (
    GraphRuntime,
    Arc<StepClock>,
    Arc<HandLane>,
    Arc<RetryCounts>,
) {
    let step_clock = StepClock::new();
    let lane = HandLane::new();
    let lanes = Arc::new(LanePool::new(vec![lane.clone() as Arc<dyn Timeline>]).unwrap());
    let retries = Arc::new(RetryCounts::default());
    let runtime = GraphRuntime {
        lanes,
        clock: Clock::stepped(step_clock.clone()),
        retries: retries.clone(),
        retry_backstop: backstop,
    };
    (runtime, step_clock, lane, retries)
}

#[derive(Debug)]
struct PingFrame {
    tag: usize,
    ran: Arc<AtomicUsize>,
    sum: Arc<AtomicUsize>,
}

impl Frame for PingFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.ran.fetch_add(1, Ordering::Relaxed);
        self.sum.fetch_add(self.tag, Ordering::Relaxed);
        Ok(())
    }
}

#[test]
fn yield_reruns_immediately_without_advancing_clock_or_touching_retry_counts() {
    struct Quantum {
        remaining_yields: AtomicUsize,
        accumulated: AtomicUsize,
    }

    struct YieldStage {
        runs: AtomicUsize,
        gates: AtomicUsize,
    }

    impl Stage<Quantum> for YieldStage {
        fn pass_gate(&self, _: &Quantum, _: GateRef<'_>) -> bool {
            self.gates.fetch_add(1, Ordering::Relaxed);
            true
        }

        fn run(&self, quantum: &Quantum, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            self.runs.fetch_add(1, Ordering::Relaxed);
            quantum.accumulated.fetch_add(10, Ordering::Relaxed);
            if quantum.remaining_yields.load(Ordering::Relaxed) > 0 {
                quantum.remaining_yields.fetch_sub(1, Ordering::Relaxed);
                return Err(StageError::Yield);
            }
            Ok(Submitted::done())
        }
    }

    struct ObserveStage {
        observed: AtomicUsize,
    }

    impl Stage<Quantum> for ObserveStage {
        fn run(&self, quantum: &Quantum, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            self.observed.store(
                quantum.accumulated.load(Ordering::Relaxed),
                Ordering::Relaxed,
            );
            Ok(Submitted::done())
        }
    }

    let (runtime, _step_clock, _lane, retries) = runtime_with_step_clock(Duration::from_secs(3600));
    let mut spec = StageGraphSpec::new();
    let s0 = spec.stage(StageSpec {
        name: "yielder",
        lanes: vec![],
    });
    let s1 = spec.stage(StageSpec {
        name: "observer",
        lanes: vec![],
    });
    spec.edge(s0, s1, EdgeKind::Submission).unwrap();

    let yield_stage = Arc::new(YieldStage {
        runs: AtomicUsize::new(0),
        gates: AtomicUsize::new(0),
    });
    let observe_stage = Arc::new(ObserveStage {
        observed: AtomicUsize::new(0),
    });
    let completed = Arc::new(AtomicUsize::new(0));
    let completed_cb = completed.clone();

    let graph = StageGraph::new_unattached(
        spec,
        vec![
            yield_stage.clone() as Arc<dyn Stage<Quantum>>,
            observe_stage.clone() as Arc<dyn Stage<Quantum>>,
        ],
        runtime,
        move |quantum, outcome| {
            assert_eq!(outcome, QuantumOutcome::Completed);
            assert_eq!(quantum.accumulated.load(Ordering::Relaxed), 40);
            completed_cb.fetch_add(1, Ordering::Relaxed);
        },
    )
    .unwrap();
    let driver = Driver::new(&graph);

    let _ = graph
        .start(
            Quantum {
                remaining_yields: AtomicUsize::new(3),
                accumulated: AtomicUsize::new(0),
            },
            None,
            Some(0),
        )
        .unwrap();

    // Each yield re-offers immediately with wait() == None; pull_one returns the frame on every
    // single dispatch without ever advancing the stepped clock or waiting retry_backstop.
    for expected_run in 1..=4 {
        let frame = driver
            .pull_one()
            .expect("yielded stage must be immediately pullable");
        DefaultExecutor::new().run(frame);
        assert_eq!(yield_stage.runs.load(Ordering::Relaxed), expected_run);
    }

    // Successor stage runs on the next dispatch and retires the quantum.
    let frame = driver
        .pull_one()
        .expect("successor stage must be immediately pullable");
    DefaultExecutor::new().run(frame);

    assert_eq!(yield_stage.gates.load(Ordering::Relaxed), 1);
    assert_eq!(observe_stage.observed.load(Ordering::Relaxed), 40);
    assert_eq!(completed.load(Ordering::Relaxed), 1);
    assert_eq!(graph.live(), 0);
    assert_eq!(retries.retries(), 0);
    assert_eq!(retries.progress(), 0);
    assert_eq!(retries.backstops(), 0);
}

#[test]
fn yield_stops_cleanly_on_kill_between_dispatches() {
    struct AlwaysYield {
        runs: AtomicUsize,
        abandoned: AtomicUsize,
    }

    impl Stage<u64> for AlwaysYield {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            self.runs.fetch_add(1, Ordering::Relaxed);
            Err(StageError::Yield)
        }

        fn abandoned(&self, _: &u64, _: Option<&dyn Timeline>) {
            self.abandoned.fetch_add(1, Ordering::Relaxed);
        }
    }

    let (runtime, _step_clock, _lane, retries) = runtime_with_step_clock(Duration::from_secs(3600));
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "yielder",
        lanes: vec![],
    });

    let stage = Arc::new(AlwaysYield {
        runs: AtomicUsize::new(0),
        abandoned: AtomicUsize::new(0),
    });
    let killed = Arc::new(AtomicUsize::new(0));
    let killed_cb = killed.clone();

    let graph = StageGraph::new_unattached(
        spec,
        vec![stage.clone() as Arc<dyn Stage<u64>>],
        runtime,
        move |_, outcome| {
            assert_eq!(outcome, QuantumOutcome::Killed);
            killed_cb.fetch_add(1, Ordering::Relaxed);
        },
    )
    .unwrap();
    let mut driver = Driver::new(&graph);

    let _ = graph.start(1, None, Some(0)).unwrap();
    // Run once: stage returns Yield and re-offers itself.
    let frame = driver.pull_one().expect("root frame ready");
    DefaultExecutor::new().run(frame);
    assert_eq!(stage.runs.load(Ordering::Relaxed), 1);
    assert_eq!(graph.live(), 1);

    // Kill before the re-offered frame executes.
    graph.kill_all_and_complete();
    driver.drain_ready();

    assert_eq!(
        stage.runs.load(Ordering::Relaxed),
        1,
        "killed yield must not re-run"
    );
    assert_eq!(stage.abandoned.load(Ordering::Relaxed), 1);
    assert_eq!(killed.load(Ordering::Relaxed), 1);
    assert_eq!(graph.live(), 0);
    assert_eq!(retries.retries(), 0);
}

#[test]
fn yield_answered_after_kill_in_run_does_not_reoffer() {
    struct KillThenYield {
        graph: OnceLock<Weak<StageGraph<u64>>>,
        runs: AtomicUsize,
    }

    impl Stage<u64> for KillThenYield {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            self.runs.fetch_add(1, Ordering::Relaxed);
            if let Some(graph) = self.graph.get().and_then(Weak::upgrade) {
                graph.kill_all_and_complete();
            }
            Err(StageError::Yield)
        }
    }

    let (runtime, _step_clock, _lane, _retries) =
        runtime_with_step_clock(Duration::from_secs(3600));
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "kill_then_yield",
        lanes: vec![],
    });
    let stage = Arc::new(KillThenYield {
        graph: OnceLock::new(),
        runs: AtomicUsize::new(0),
    });
    let killed = Arc::new(AtomicUsize::new(0));
    let killed_cb = killed.clone();

    let graph = StageGraph::new_unattached(
        spec,
        vec![stage.clone() as Arc<dyn Stage<u64>>],
        runtime,
        move |_, outcome| {
            assert_eq!(outcome, QuantumOutcome::Killed);
            killed_cb.fetch_add(1, Ordering::Relaxed);
        },
    )
    .unwrap();
    let _ = stage.graph.set(Arc::downgrade(&graph));
    let mut driver = Driver::new(&graph);

    let _ = graph.start(1, None, Some(0)).unwrap();
    driver.drain_ready();

    assert_eq!(stage.runs.load(Ordering::Relaxed), 1);
    assert_eq!(killed.load(Ordering::Relaxed), 1);
    assert_eq!(graph.live(), 0);
}

#[test]
fn yield_stops_when_sibling_stage_failed() {
    struct YieldOnce {
        runs: AtomicUsize,
    }
    impl Stage<u64> for YieldOnce {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            self.runs.fetch_add(1, Ordering::Relaxed);
            Err(StageError::Yield)
        }
    }

    struct FailOnce;
    impl Stage<u64> for FailOnce {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            Err(StageError::Corrupt("sibling failed".into()))
        }
    }

    let (runtime, _step_clock, _lane, _retries) =
        runtime_with_step_clock(Duration::from_secs(3600));
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "yielder",
        lanes: vec![],
    });
    spec.stage(StageSpec {
        name: "failer",
        lanes: vec![],
    });
    let yielder = Arc::new(YieldOnce {
        runs: AtomicUsize::new(0),
    });
    let failed_stage = Arc::new(AtomicUsize::new(usize::MAX));
    let failed_cb = failed_stage.clone();

    let graph = StageGraph::new_unattached(
        spec,
        vec![
            yielder.clone() as Arc<dyn Stage<u64>>,
            Arc::new(FailOnce) as Arc<dyn Stage<u64>>,
        ],
        runtime,
        move |_, outcome| match outcome {
            QuantumOutcome::Failed {
                stage,
                error: StageError::Corrupt(msg),
            } => {
                assert_eq!(msg, "sibling failed");
                failed_cb.store(stage.0, Ordering::Relaxed);
            }
            other => panic!("expected Failed(Corrupt), got {other:?}"),
        },
    )
    .unwrap();
    let mut driver = Driver::new(&graph);

    let _ = graph.start(1, None, Some(0)).unwrap();
    driver.drain_ready();

    assert_eq!(
        yielder.runs.load(Ordering::Relaxed),
        1,
        "yielder must run once before sibling fails, then not re-run"
    );
    assert_eq!(failed_stage.load(Ordering::Relaxed), 1);
    assert_eq!(graph.live(), 0);
}

#[test]
fn yield_answered_after_sibling_failed_in_run_does_not_reoffer() {
    struct HoldInPassGate {
        gate: Producer<Gate, Multi>,
    }
    impl Stage<u64> for HoldInPassGate {
        fn pass_gate(&self, _: &u64, gate: GateRef<'_>) -> bool {
            assert!(self.gate.offer(gate.hold()).is_ok());
            false
        }

        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            Ok(Submitted::done())
        }
    }

    struct FailSiblingThenYield {
        sibling_gate: SourceCell<Consumer<Gate, Single>>,
        runs: AtomicUsize,
    }
    impl Stage<u64> for FailSiblingThenYield {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            self.runs.fetch_add(1, Ordering::Relaxed);
            // Failing stage 0's gate inside stage 1's run sets `stopped = true` before Yield
            // returns, exercising `stage_ended`'s halted arm for `StageError::Yield`.
            let gate = self
                .sibling_gate
                .try_enter()
                .expect("single consumer")
                .poll()
                .expect("stage 0 held its gate during admission");
            gate.fail(StageError::Corrupt("sibling gate failed".into()));
            Err(StageError::Yield)
        }
    }

    let (runtime, _step_clock, _lane, _retries) =
        runtime_with_step_clock(Duration::from_secs(3600));
    let (_, gate_queue_producer, gate_queue_consumer) = MpscQueue::<Gate>::bounded_with_handles(4);
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "held_sibling",
        lanes: vec![],
    });
    spec.stage(StageSpec {
        name: "yielder",
        lanes: vec![],
    });
    let yielder = Arc::new(FailSiblingThenYield {
        sibling_gate: SourceCell::new(gate_queue_consumer),
        runs: AtomicUsize::new(0),
    });
    let failed_stage = Arc::new(AtomicUsize::new(usize::MAX));
    let failed_cb = failed_stage.clone();

    let graph = StageGraph::new_unattached(
        spec,
        vec![
            Arc::new(HoldInPassGate {
                gate: gate_queue_producer,
            }) as Arc<dyn Stage<u64>>,
            yielder.clone() as Arc<dyn Stage<u64>>,
        ],
        runtime,
        move |_, outcome| match outcome {
            QuantumOutcome::Failed {
                stage,
                error: StageError::Corrupt(msg),
            } => {
                assert_eq!(msg, "sibling gate failed");
                failed_cb.store(stage.0, Ordering::Relaxed);
            }
            other => panic!("expected Failed(Corrupt), got {other:?}"),
        },
    )
    .unwrap();
    let mut driver = Driver::new(&graph);

    let _ = graph.start(1, None, Some(0)).unwrap();
    // Exactly one frame executes: `yielder` fails the sibling gate, returns `Yield`, and
    // `stage_ended` drops its count without re-offering, retiring the quantum immediately.
    assert_eq!(driver.drain_ready(), 1);
    assert_eq!(yielder.runs.load(Ordering::Relaxed), 1);
    assert_eq!(failed_stage.load(Ordering::Relaxed), 0);
    assert_eq!(graph.live(), 0);
}

#[test]
fn retry_at_parks_until_clock_reaches_deadline_and_ignores_lane_progress() {
    struct DelayedStage {
        clock: Clock,
        delay: Duration,
        runs: AtomicUsize,
        gates: AtomicUsize,
    }

    impl Stage<u64> for DelayedStage {
        fn pass_gate(&self, _: &u64, _: GateRef<'_>) -> bool {
            self.gates.fetch_add(1, Ordering::Relaxed);
            true
        }

        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            let n = self.runs.fetch_add(1, Ordering::Relaxed);
            if n == 0 {
                return Err(StageError::RetryAt(self.clock.now() + self.delay));
            }
            Ok(Submitted::done())
        }
    }

    let (runtime, step_clock, lane, retries) = runtime_with_step_clock(Duration::from_millis(1));
    let clock = runtime.clock.clone();
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "delayed",
        lanes: vec![],
    });
    let stage = Arc::new(DelayedStage {
        clock,
        delay: Duration::from_millis(50),
        runs: AtomicUsize::new(0),
        gates: AtomicUsize::new(0),
    });
    let completed = Arc::new(AtomicUsize::new(0));
    let completed_cb = completed.clone();

    let graph = StageGraph::new_unattached(
        spec,
        vec![stage.clone() as Arc<dyn Stage<u64>>],
        runtime,
        move |_, outcome| {
            assert_eq!(outcome, QuantumOutcome::Completed);
            completed_cb.fetch_add(1, Ordering::Relaxed);
        },
    )
    .unwrap();
    let mut driver = Driver::new(&graph);

    let _ = graph.start(1, None, Some(0)).unwrap();
    // First run returns RetryAt(t0 + 50ms); next drain moves it into deferred.deadlines.
    assert_eq!(driver.drain_ready(), 1);
    assert_eq!(stage.runs.load(Ordering::Relaxed), 1);
    assert_eq!(graph.live(), 1);

    // Advancing lane progress and advancing past retry_backstop (1ms) must NOT wake RetryAt.
    lane.advance();
    step_clock.advance_by(Duration::from_millis(49));
    assert_eq!(driver.drain_ready(), 0);
    assert_eq!(stage.runs.load(Ordering::Relaxed), 1);
    assert_eq!(graph.live(), 1);

    // Reaching exactly t0 + 50ms releases the parked frame and completes the quantum.
    step_clock.advance_by(Duration::from_millis(1));
    assert_eq!(driver.drain_ready(), 1);
    assert_eq!(stage.runs.load(Ordering::Relaxed), 2);
    assert_eq!(stage.gates.load(Ordering::Relaxed), 1);
    assert_eq!(completed.load(Ordering::Relaxed), 1);
    assert_eq!(graph.live(), 0);
    assert_eq!(retries.retries(), 0);
    assert_eq!(retries.progress(), 0);
    assert_eq!(retries.backstops(), 0);
}

#[test]
fn retry_at_present_deadline_runs_without_advancing_clock() {
    struct ImmediateRetryAt {
        clock: Clock,
        runs: AtomicUsize,
    }

    impl Stage<u64> for ImmediateRetryAt {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            if self.runs.fetch_add(1, Ordering::Relaxed) == 0 {
                return Err(StageError::RetryAt(self.clock.now()));
            }
            Ok(Submitted::done())
        }
    }

    let (runtime, _step_clock, _lane, retries) = runtime_with_step_clock(Duration::from_secs(3600));
    let clock = runtime.clock.clone();
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "immediate_retry_at",
        lanes: vec![],
    });
    let stage = Arc::new(ImmediateRetryAt {
        clock,
        runs: AtomicUsize::new(0),
    });
    let completed = Arc::new(AtomicUsize::new(0));
    let completed_cb = completed.clone();

    let graph = StageGraph::new_unattached(
        spec,
        vec![stage.clone() as Arc<dyn Stage<u64>>],
        runtime,
        move |_, outcome| {
            assert_eq!(outcome, QuantumOutcome::Completed);
            completed_cb.fetch_add(1, Ordering::Relaxed);
        },
    )
    .unwrap();
    let mut driver = Driver::new(&graph);

    let _ = graph.start(1, None, Some(0)).unwrap();
    assert_eq!(driver.drain_ready(), 2);
    assert_eq!(stage.runs.load(Ordering::Relaxed), 2);
    assert_eq!(completed.load(Ordering::Relaxed), 1);
    assert_eq!(graph.live(), 0);
    assert_eq!(retries.retries(), 0);
}

#[test]
fn retry_at_killed_before_deadline_releases_immediately_without_rerunning() {
    struct LongRetryAt {
        clock: Clock,
        runs: AtomicUsize,
        abandoned: AtomicUsize,
    }

    impl Stage<u64> for LongRetryAt {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            self.runs.fetch_add(1, Ordering::Relaxed);
            Err(StageError::RetryAt(
                self.clock.now() + Duration::from_secs(60),
            ))
        }

        fn abandoned(&self, _: &u64, _: Option<&dyn Timeline>) {
            self.abandoned.fetch_add(1, Ordering::Relaxed);
        }
    }

    let (runtime, _step_clock, _lane, _retries) =
        runtime_with_step_clock(Duration::from_secs(3600));
    let clock = runtime.clock.clone();
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "long_retry_at",
        lanes: vec![],
    });
    let stage = Arc::new(LongRetryAt {
        clock,
        runs: AtomicUsize::new(0),
        abandoned: AtomicUsize::new(0),
    });
    let killed = Arc::new(AtomicUsize::new(0));
    let killed_cb = killed.clone();

    let graph = StageGraph::new_unattached(
        spec,
        vec![stage.clone() as Arc<dyn Stage<u64>>],
        runtime,
        move |_, outcome| {
            assert_eq!(outcome, QuantumOutcome::Killed);
            killed_cb.fetch_add(1, Ordering::Relaxed);
        },
    )
    .unwrap();
    let mut driver = Driver::new(&graph);

    let _ = graph.start(1, None, Some(0)).unwrap();
    // Run once and move the deferred frame into the deadline heap.
    assert_eq!(driver.drain_ready(), 1);
    assert_eq!(stage.runs.load(Ordering::Relaxed), 1);
    assert_eq!(driver.drain_ready(), 0, "parked before deadline");

    // Kill before deadline without advancing the clock: frame releases immediately and never re-runs.
    graph.kill_all_and_complete();
    assert_eq!(driver.drain_ready(), 1);
    assert_eq!(
        stage.runs.load(Ordering::Relaxed),
        1,
        "killed RetryAt stage must not re-run"
    );
    assert_eq!(stage.abandoned.load(Ordering::Relaxed), 1);
    assert_eq!(killed.load(Ordering::Relaxed), 1);
    assert_eq!(graph.live(), 0);
}

#[test]
fn retry_at_answered_after_kill_in_run_does_not_park() {
    struct KillThenRetryAt {
        clock: Clock,
        graph: OnceLock<Weak<StageGraph<u64>>>,
        runs: AtomicUsize,
    }

    impl Stage<u64> for KillThenRetryAt {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            self.runs.fetch_add(1, Ordering::Relaxed);
            if let Some(graph) = self.graph.get().and_then(Weak::upgrade) {
                graph.kill_all_and_complete();
            }
            Err(StageError::RetryAt(
                self.clock.now() + Duration::from_secs(60),
            ))
        }
    }

    let (runtime, _step_clock, _lane, _retries) =
        runtime_with_step_clock(Duration::from_secs(3600));
    let clock = runtime.clock.clone();
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "kill_then_retry_at",
        lanes: vec![],
    });
    let stage = Arc::new(KillThenRetryAt {
        clock,
        graph: OnceLock::new(),
        runs: AtomicUsize::new(0),
    });
    let killed = Arc::new(AtomicUsize::new(0));
    let killed_cb = killed.clone();

    let graph = StageGraph::new_unattached(
        spec,
        vec![stage.clone() as Arc<dyn Stage<u64>>],
        runtime,
        move |_, outcome| {
            assert_eq!(outcome, QuantumOutcome::Killed);
            killed_cb.fetch_add(1, Ordering::Relaxed);
        },
    )
    .unwrap();
    let _ = stage.graph.set(Arc::downgrade(&graph));
    let mut driver = Driver::new(&graph);

    let _ = graph.start(1, None, Some(0)).unwrap();
    driver.drain_ready();

    assert_eq!(stage.runs.load(Ordering::Relaxed), 1);
    assert_eq!(killed.load(Ordering::Relaxed), 1);
    assert_eq!(graph.live(), 0);
}

#[test]
fn retry_at_stops_on_sibling_failure_without_waiting_for_deadline() {
    struct ParkStage {
        clock: Clock,
        runs: AtomicUsize,
    }

    impl Stage<u64> for ParkStage {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            self.runs.fetch_add(1, Ordering::Relaxed);
            Err(StageError::RetryAt(
                self.clock.now() + Duration::from_secs(60),
            ))
        }
    }

    struct GatedFailStage {
        gate: Producer<Gate, Multi>,
    }

    impl Stage<u64> for GatedFailStage {
        fn pass_gate(&self, _: &u64, gate: GateRef<'_>) -> bool {
            assert!(self.gate.offer(gate.hold()).is_ok());
            false
        }

        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            Err(StageError::Corrupt("boom".into()))
        }
    }

    let (runtime, _step_clock, _lane, _retries) =
        runtime_with_step_clock(Duration::from_secs(3600));
    let clock = runtime.clock.clone();
    let (_, gate_queue_producer, mut gate_consumer) = MpscQueue::<Gate>::bounded_with_handles(4);

    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "parker",
        lanes: vec![],
    });
    spec.stage(StageSpec {
        name: "failer",
        lanes: vec![],
    });
    let parker = Arc::new(ParkStage {
        clock,
        runs: AtomicUsize::new(0),
    });
    let failed = Arc::new(AtomicBool::new(false));
    let failed_cb = failed.clone();

    let graph = StageGraph::new_unattached(
        spec,
        vec![
            parker.clone() as Arc<dyn Stage<u64>>,
            Arc::new(GatedFailStage {
                gate: gate_queue_producer,
            }) as Arc<dyn Stage<u64>>,
        ],
        runtime,
        move |_, outcome| {
            assert_eq!(
                outcome,
                QuantumOutcome::Failed {
                    stage: StageId(1),
                    error: StageError::Corrupt("boom".into()),
                }
            );
            failed_cb.store(true, Ordering::Relaxed);
        },
    )
    .unwrap();
    let mut driver = Driver::new(&graph);

    let _ = graph.start(1, None, Some(0)).unwrap();
    // Run `parker` once and move its `RetryAt` frame into `WorkSource::deferred` while `failer`
    // stays held behind its gate.
    assert_eq!(driver.drain_ready(), 1);
    assert_eq!(parker.runs.load(Ordering::Relaxed), 1);
    assert_eq!(
        driver.drain_ready(),
        0,
        "RetryAt must be parked in deferred"
    );
    assert_eq!(graph.live(), 1);

    // Release the sibling stage so it fails; without advancing the clock, the parked `RetryAt`
    // frame releases from `deferred` without re-running `parker`, retiring the quantum as Failed.
    let gate = gate_consumer.poll().expect("failer held its gate");
    gate.release();
    assert_eq!(driver.drain_ready(), 2);
    assert_eq!(parker.runs.load(Ordering::Relaxed), 1);
    assert!(failed.load(Ordering::Relaxed));
    assert_eq!(graph.live(), 0);
}

#[test]
fn retry_at_does_not_block_retry_lane_progress_wakeup() {
    /// Quantum 1 uses `RetryAt(t0 + 10ms)`; Quantum 2 uses `Retry` (backstop 20ms).
    struct DualStage {
        clock: Clock,
        q1_runs: AtomicUsize,
        q2_runs: AtomicUsize,
    }

    impl Stage<u64> for DualStage {
        fn run(&self, quantum: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            match *quantum {
                1 => {
                    if self.q1_runs.fetch_add(1, Ordering::Relaxed) == 0 {
                        return Err(StageError::RetryAt(
                            self.clock.now() + Duration::from_millis(10),
                        ));
                    }
                    Ok(Submitted::done())
                }
                2 => {
                    if self.q2_runs.fetch_add(1, Ordering::Relaxed) == 0 {
                        return Err(StageError::Retry);
                    }
                    Ok(Submitted::done())
                }
                other => panic!("unexpected quantum {other}"),
            }
        }
    }

    let (runtime, step_clock, lane, retries) = runtime_with_step_clock(Duration::from_millis(20));
    let clock = runtime.clock.clone();
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "dual",
        lanes: vec![],
    });
    let stage = Arc::new(DualStage {
        clock,
        q1_runs: AtomicUsize::new(0),
        q2_runs: AtomicUsize::new(0),
    });
    let q1_done = Arc::new(AtomicBool::new(false));
    let q2_done = Arc::new(AtomicBool::new(false));
    let q1_cb = q1_done.clone();
    let q2_cb = q2_done.clone();

    let graph = StageGraph::new_unattached(
        spec,
        vec![stage.clone() as Arc<dyn Stage<u64>>],
        runtime,
        move |quantum, outcome| {
            assert_eq!(outcome, QuantumOutcome::Completed);
            match quantum {
                1 => q1_cb.store(true, Ordering::Relaxed),
                2 => q2_cb.store(true, Ordering::Relaxed),
                other => panic!("unexpected quantum {other}"),
            }
        },
    )
    .unwrap();
    let mut driver = Driver::new(&graph);

    // Park both on the same partition: Quantum 1 with RetryAt(t0 + 10ms) and Quantum 2 with Retry
    // (retry_backstop = 20ms).
    let _ = graph.start(1, None, Some(0)).unwrap();
    let _ = graph.start(2, None, Some(0)).unwrap();
    assert_eq!(driver.drain_ready(), 2);
    assert_eq!(stage.q1_runs.load(Ordering::Relaxed), 1);
    assert_eq!(stage.q2_runs.load(Ordering::Relaxed), 1);
    assert_eq!(driver.drain_ready(), 0, "both frames are parked");
    assert_eq!(graph.live(), 2);

    // At t0 + 1ms, lane progress must wake Quantum 2 (`Retry`) immediately even though Quantum 1
    // (`RetryAt(t0 + 10ms)`) has an earlier deadline and stays parked until t0 + 10ms.
    step_clock.advance_by(Duration::from_millis(1));
    lane.advance();
    assert_eq!(driver.drain_ready(), 1);
    assert_eq!(stage.q2_runs.load(Ordering::Relaxed), 2);
    assert!(q2_done.load(Ordering::Relaxed));
    assert_eq!(stage.q1_runs.load(Ordering::Relaxed), 1);
    assert!(!q1_done.load(Ordering::Relaxed));
    assert_eq!(retries.retries(), 1);
    assert_eq!(retries.progress(), 1);
    assert_eq!(retries.backstops(), 0);
    assert_eq!(graph.live(), 1);

    // Reaching t0 + 10ms wakes Quantum 1 (`RetryAt`).
    step_clock.advance_by(Duration::from_millis(9));
    assert_eq!(driver.drain_ready(), 1);
    assert_eq!(stage.q1_runs.load(Ordering::Relaxed), 2);
    assert!(q1_done.load(Ordering::Relaxed));
    assert_eq!(graph.live(), 0);
}

#[test]
fn gate_fail_with_yield_or_retry_at_fails_quantum_with_fatal() {
    struct HoldOnce {
        gate: Producer<Gate, Multi>,
    }

    impl Stage<u64> for HoldOnce {
        fn run(&self, _: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
            assert!(self.gate.offer(cx.hold()).is_ok());
            Err(StageError::Held)
        }
    }

    let (runtime, _step_clock, _lane, _retries) = runtime_with_step_clock(Duration::from_secs(1));
    let now = runtime.clock.now();
    for control_error in [
        StageError::Yield,
        StageError::RetryAt(now + Duration::from_millis(10)),
    ] {
        let (_, gate_queue_producer, mut gate_consumer) =
            MpscQueue::<Gate>::bounded_with_handles(4);
        let mut spec = StageGraphSpec::new();
        spec.stage(StageSpec {
            name: "holder",
            lanes: vec![],
        });
        let fatal_seen = Arc::new(AtomicBool::new(false));
        let fatal_cb = fatal_seen.clone();

        let graph = StageGraph::new_unattached(
            spec,
            vec![Arc::new(HoldOnce {
                gate: gate_queue_producer,
            }) as Arc<dyn Stage<u64>>],
            runtime.clone(),
            move |_, outcome| match outcome {
                QuantumOutcome::Failed {
                    stage: StageId(0),
                    error: StageError::Fatal(_),
                } => fatal_cb.store(true, Ordering::Relaxed),
                other => panic!("expected Failed(Fatal), got {other:?}"),
            },
        )
        .unwrap();
        let mut driver = Driver::new(&graph);

        let _ = graph.start(1, None, Some(0)).unwrap();
        driver.drain_ready();
        assert_eq!(graph.live(), 1);

        let gate = gate_consumer.poll().expect("stage held a gate");
        gate.fail(control_error);
        driver.drain_ready();

        assert!(fatal_seen.load(Ordering::Relaxed));
        assert_eq!(graph.live(), 0);
    }
}

#[test]
fn returning_yield_or_retry_at_after_hold_fails_quantum_with_fatal() {
    struct HoldThenBadAnswer {
        answer: StageError,
        gate: Producer<Gate, Multi>,
    }

    impl Stage<u64> for HoldThenBadAnswer {
        fn run(&self, _: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
            assert!(self.gate.offer(cx.hold()).is_ok());
            Err(self.answer.clone())
        }
    }

    let (runtime, _step_clock, _lane, _retries) = runtime_with_step_clock(Duration::from_secs(1));
    let now = runtime.clock.now();
    for bad_answer in [
        StageError::Yield,
        StageError::RetryAt(now + Duration::from_millis(10)),
    ] {
        let (_, gate_queue_producer, mut gate_consumer) =
            MpscQueue::<Gate>::bounded_with_handles(4);
        let mut spec = StageGraphSpec::new();
        spec.stage(StageSpec {
            name: "bad_holder",
            lanes: vec![],
        });
        let fatal_seen = Arc::new(AtomicBool::new(false));
        let fatal_cb = fatal_seen.clone();

        let graph = StageGraph::new_unattached(
            spec,
            vec![Arc::new(HoldThenBadAnswer {
                answer: bad_answer,
                gate: gate_queue_producer,
            }) as Arc<dyn Stage<u64>>],
            runtime.clone(),
            move |_, outcome| match outcome {
                QuantumOutcome::Failed {
                    stage: StageId(0),
                    error: StageError::Fatal(msg),
                } => {
                    assert!(msg.contains("did not answer Held"), "unexpected msg: {msg}");
                    fatal_cb.store(true, Ordering::Relaxed);
                }
                other => panic!("expected Failed(Fatal), got {other:?}"),
            },
        )
        .unwrap();
        let mut driver = Driver::new(&graph);

        let _ = graph.start(1, None, Some(0)).unwrap();
        driver.drain_ready();
        // Release the gate so its held live count drops and the quantum retires with the breach cause.
        let gate = gate_consumer.poll().expect("stage held a gate");
        gate.release();
        driver.drain_ready();

        assert!(fatal_seen.load(Ordering::Relaxed));
        assert_eq!(graph.live(), 0);
    }
}

#[test]
fn set_readiness_runs_on_request_emits_heterogeneous_frames_and_never_runs_on_pull() {
    struct DelayedStage {
        clock: Clock,
        runs: AtomicUsize,
    }

    impl Stage<u64> for DelayedStage {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            if self.runs.fetch_add(1, Ordering::Relaxed) == 0 {
                return Err(StageError::RetryAt(
                    self.clock.now() + Duration::from_millis(10),
                ));
            }
            Ok(Submitted::done())
        }
    }

    let (runtime, step_clock, _lane, _retries) = runtime_with_step_clock(Duration::from_secs(1));
    let clock = runtime.clock.clone();

    let calls = Arc::new(AtomicUsize::new(0));
    let last_partition = Arc::new(AtomicUsize::new(usize::MAX));
    let last_limit = Arc::new(AtomicU64::new(0));
    let ping_ran = Arc::new(AtomicUsize::new(0));
    let ping_sum = Arc::new(AtomicUsize::new(0));

    let calls_cb = calls.clone();
    let part_cb = last_partition.clone();
    let limit_cb = last_limit.clone();
    let ping_ran_cb = ping_ran.clone();
    let ping_sum_cb = ping_sum.clone();

    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "delayed",
        lanes: vec![],
    });
    spec.set_readiness(move |partition, limit, emit| {
        let call = calls_cb.fetch_add(1, Ordering::Relaxed);
        part_cb.store(partition, Ordering::Relaxed);
        limit_cb.store(limit, Ordering::Relaxed);
        if call == 0 {
            // Emit 2 heterogeneous PingFrames (up to limit).
            for tag in [3usize, 7] {
                if limit > 0 {
                    emit(FrameBox::new(
                        FrameHeader::new(0),
                        PingFrame {
                            tag,
                            ran: ping_ran_cb.clone(),
                            sum: ping_sum_cb.clone(),
                        },
                    ));
                }
            }
        }
    });

    let stage = Arc::new(DelayedStage {
        clock,
        runs: AtomicUsize::new(0),
    });
    let completed = Arc::new(AtomicUsize::new(0));
    let completed_cb = completed.clone();

    let graph = StageGraph::new_unattached(
        spec,
        vec![stage as Arc<dyn Stage<u64>>],
        runtime,
        move |_, outcome| {
            assert_eq!(outcome, QuantumOutcome::Completed);
            completed_cb.fetch_add(1, Ordering::Relaxed);
        },
    )
    .unwrap();
    let mut driver = Driver::new(&graph);

    // pull() must never invoke readiness.
    assert!(driver.pull_one().is_none());
    assert_eq!(calls.load(Ordering::Relaxed), 0);

    // request(3) invokes readiness with (0, 3, emit) and delivers the 2 PingFrames directly.
    let frames = driver.request(3);
    assert_eq!(calls.load(Ordering::Relaxed), 1);
    assert_eq!(last_partition.load(Ordering::Relaxed), 0);
    assert_eq!(last_limit.load(Ordering::Relaxed), 3);
    assert_eq!(frames.len(), 2);
    for frame in frames {
        DefaultExecutor::new().run(frame);
    }
    assert_eq!(ping_ran.load(Ordering::Relaxed), 2);
    assert_eq!(ping_sum.load(Ordering::Relaxed), 10);

    // Now park 1 RetryAt frame, advance the clock so deferred releases it, and call request(4):
    // readiness must receive exact remaining demand `4 - 1 = 3`.
    let _ = graph.start(1, None, Some(0)).unwrap();
    let first = driver.pull_one().expect("root ready on pull");
    DefaultExecutor::new().run(first);
    // Move RetryAt into deferred via pull (must not invoke readiness).
    assert!(driver.pull_one().is_none());
    assert_eq!(calls.load(Ordering::Relaxed), 1);

    step_clock.advance_by(Duration::from_millis(10));
    let batch = driver.request(4);
    assert_eq!(calls.load(Ordering::Relaxed), 2);
    assert_eq!(last_limit.load(Ordering::Relaxed), 3);
    assert_eq!(batch.len(), 1);
    for frame in batch {
        DefaultExecutor::new().run(frame);
    }
    assert_eq!(completed.load(Ordering::Relaxed), 1);
    assert_eq!(graph.live(), 0);
}

#[test]
fn set_readiness_composes_with_set_health_check_in_either_order() {
    struct Noop;
    impl Stage<u64> for Noop {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            Ok(Submitted::done())
        }
    }

    for health_first in [true, false] {
        let (runtime, _step_clock, _lane, _retries) =
            runtime_with_step_clock(Duration::from_secs(1));
        let step_seq = Arc::new(AtomicUsize::new(0));
        let health_order = Arc::new(AtomicUsize::new(0));
        let readiness_order = Arc::new(AtomicUsize::new(0));
        let ping_ran = Arc::new(AtomicUsize::new(0));
        let ping_sum = Arc::new(AtomicUsize::new(0));

        let s1 = step_seq.clone();
        let h_ord = health_order.clone();
        let health_check = move |partition: usize| {
            assert_eq!(partition, 0);
            let seq = s1.fetch_add(1, Ordering::Relaxed) + 1;
            h_ord.store(seq, Ordering::Relaxed);
        };

        let s2 = step_seq.clone();
        let r_ord = readiness_order.clone();
        let pr = ping_ran.clone();
        let ps = ping_sum.clone();
        let readiness = move |partition: usize, limit: u64, emit: &mut dyn FnMut(FrameBox)| {
            assert_eq!(partition, 0);
            assert_eq!(limit, 2);
            let seq = s2.fetch_add(1, Ordering::Relaxed) + 1;
            r_ord.store(seq, Ordering::Relaxed);
            emit(FrameBox::new(
                FrameHeader::new(0),
                PingFrame {
                    tag: 42,
                    ran: pr.clone(),
                    sum: ps.clone(),
                },
            ));
        };

        let mut spec = StageGraphSpec::new();
        spec.stage(StageSpec {
            name: "noop",
            lanes: vec![],
        });
        if health_first {
            spec.set_health_check(health_check);
            spec.set_readiness(readiness);
        } else {
            spec.set_readiness(readiness);
            spec.set_health_check(health_check);
        }

        let graph = StageGraph::new_unattached(
            spec,
            vec![Arc::new(Noop) as Arc<dyn Stage<u64>>],
            runtime,
            |_, _| {},
        )
        .unwrap();
        let mut driver = Driver::new(&graph);

        // Neither callback runs on pull().
        assert!(driver.pull_one().is_none());
        assert_eq!(step_seq.load(Ordering::Relaxed), 0);

        // On request(2), health_check runs first (seq 1), then readiness runs (seq 2) and emits.
        let frames = driver.request(2);
        assert_eq!(health_order.load(Ordering::Relaxed), 1);
        assert_eq!(readiness_order.load(Ordering::Relaxed), 2);
        assert_eq!(frames.len(), 1);
        for frame in frames {
            DefaultExecutor::new().run(frame);
        }
        assert_eq!(ping_ran.load(Ordering::Relaxed), 1);
        assert_eq!(ping_sum.load(Ordering::Relaxed), 42);
    }
}
