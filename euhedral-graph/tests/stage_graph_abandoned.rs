//! Deterministic tests pinning `Stage::abandoned` vs `QuantumRef` lifetime on killed quanta.

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use euhedral_core::frames::{Failure, FrameBox};
use euhedral_core::generics::{AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_graph::testing::{FakeTimeline, StepClock};
use euhedral_graph::{
    Clock, DEFAULT_RETRY_BACKSTOP, EdgeKind, GraphRuntime, LaneId, QuantumOutcome, RetryCounts,
    Stage, StageCx, StageError, StageGraph, StageGraphSpec, StageSpec, Submitted, Timeline,
};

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
        let queue = MpscQueue::<FrameBox>::bounded(1024);
        let frames = queue.consumer();
        source
            .clone()
            .add_downstream(Arc::new(Collect(queue.producer())));
        Self { source, frames }
    }

    fn next_frame(&mut self) -> Option<FrameBox> {
        let mut pulled = None;
        self.source
            .pull(&mut |f| pulled = Some(f), &mut |_| false, 1);
        if pulled.is_some() {
            return pulled;
        }
        self.source.request(1);
        self.frames.poll()
    }

    fn pump(&mut self) -> usize {
        let mut ran = 0;
        while let Some(frame) = self.next_frame() {
            DefaultExecutor::new().run(frame);
            ran += 1;
        }
        ran
    }
}

struct LaneSubmitStage {
    timeline: Arc<FakeTimeline>,
    cost: Duration,
    ran: Arc<AtomicUsize>,
    abandoned: Arc<AtomicUsize>,
}

impl Stage<u64> for LaneSubmitStage {
    fn run(&self, _quantum: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        self.ran.fetch_add(1, Ordering::AcqRel);
        let marker = self.timeline.submit(self.cost, cx.waits);
        Ok(Submitted::marker(marker))
    }

    fn abandoned(&self, _quantum: &u64, _home: Option<&dyn Timeline>) {
        self.abandoned.fetch_add(1, Ordering::AcqRel);
    }

    fn abandoned_may_enqueue(&self) -> bool {
        false
    }
}

struct HostTrackStage {
    ran: Arc<AtomicUsize>,
    abandoned: Arc<AtomicUsize>,
}

impl Stage<u64> for HostTrackStage {
    fn run(&self, _quantum: &u64, _cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        self.ran.fetch_add(1, Ordering::AcqRel);
        Ok(Submitted::done())
    }

    fn abandoned(&self, _quantum: &u64, _home: Option<&dyn Timeline>) {
        self.abandoned.fetch_add(1, Ordering::AcqRel);
    }
}

#[test]
fn held_quantum_ref_never_delays_abandoned_behind_completion_edge_only_retirement() {
    let clock = StepClock::new();
    let (lanes, timelines) = FakeTimeline::pool_stepped(&["lane0"], &clock);

    let mut spec = StageGraphSpec::new();
    let a = spec.stage(StageSpec {
        name: "A",
        lanes: vec![LaneId(0)],
    });
    let b = spec.stage(StageSpec {
        name: "B",
        lanes: vec![],
    });
    let c = spec.stage(StageSpec {
        name: "C",
        lanes: vec![],
    });
    spec.edge(a, b, EdgeKind::Completion).unwrap();
    spec.edge(b, c, EdgeKind::Submission).unwrap();

    let ran_a = Arc::new(AtomicUsize::new(0));
    let ran_b = Arc::new(AtomicUsize::new(0));
    let ran_c = Arc::new(AtomicUsize::new(0));
    let abandoned_a = Arc::new(AtomicUsize::new(0));
    let abandoned_b = Arc::new(AtomicUsize::new(0));
    let abandoned_c = Arc::new(AtomicUsize::new(0));

    let stages: Vec<Arc<dyn Stage<u64>>> = vec![
        Arc::new(LaneSubmitStage {
            timeline: Arc::clone(&timelines[0]),
            cost: Duration::from_millis(10),
            ran: Arc::clone(&ran_a),
            abandoned: Arc::clone(&abandoned_a),
        }),
        Arc::new(HostTrackStage {
            ran: Arc::clone(&ran_b),
            abandoned: Arc::clone(&abandoned_b),
        }),
        Arc::new(HostTrackStage {
            ran: Arc::clone(&ran_c),
            abandoned: Arc::clone(&abandoned_c),
        }),
    ];

    let retired_q = MpscQueue::<(u64, QuantumOutcome)>::bounded(8);
    let retired_tx = retired_q.producer();
    let mut retired_rx = retired_q.consumer();

    let runtime = GraphRuntime {
        lanes,
        clock: Clock::stepped(Arc::clone(&clock)),
        retries: Arc::new(RetryCounts::default()),
        retry_backstop: DEFAULT_RETRY_BACKSTOP,
    };
    let graph = StageGraph::new_unattached(spec, stages, runtime, move |q, outcome| {
        assert!(retired_tx.offer((q, outcome)).is_ok());
    })
    .expect("build unattached StageGraph");
    let mut driver = Driver::new(&graph);

    let qref = graph.start(1, Vec::new(), Some(0)).expect("start quantum");
    driver.pump();

    assert_eq!(ran_a.load(Ordering::Acquire), 1, "stage A submitted");
    assert_eq!(ran_b.load(Ordering::Acquire), 0, "stage B awaits A marker");
    assert_eq!(ran_c.load(Ordering::Acquire), 0);
    assert_eq!(graph.live(), 1);

    // Kill while A's marker is still unreached: neither B nor C is abandoned yet.
    graph.kill_all_and_complete();
    driver.pump();
    assert_eq!(abandoned_a.load(Ordering::Acquire), 0);
    assert_eq!(
        abandoned_b.load(Ordering::Acquire),
        0,
        "B must wait for A's marker to complete before abandoned runs"
    );
    assert_eq!(
        abandoned_c.load(Ordering::Acquire),
        0,
        "C must wait for A's marker to complete before abandoned runs"
    );
    assert_eq!(graph.live(), 1);
    assert!(retired_rx.poll().is_none());

    // Advance clock past A's marker while still holding QuantumRef: B and C abandon once each,
    // while retirement stays held by QuantumRef.
    clock.advance_by(Duration::from_millis(10));
    driver.pump();
    assert_eq!(ran_b.load(Ordering::Acquire), 0);
    assert_eq!(ran_c.load(Ordering::Acquire), 0);
    assert_eq!(abandoned_a.load(Ordering::Acquire), 0);
    assert_eq!(
        abandoned_b.load(Ordering::Acquire),
        1,
        "QuantumRef must not delay Stage::abandoned on B"
    );
    assert_eq!(
        abandoned_c.load(Ordering::Acquire),
        1,
        "QuantumRef must not delay Stage::abandoned on C"
    );
    assert_eq!(
        graph.live(),
        1,
        "quantum stays unretired while QuantumRef is held"
    );
    assert!(retired_rx.poll().is_none());

    // Dropping QuantumRef retires the quantum exactly once as Killed without re-running abandoned.
    drop(qref);
    driver.pump();
    assert_eq!(graph.live(), 0);
    assert_eq!(retired_rx.poll(), Some((1, QuantumOutcome::Killed)));
    assert!(retired_rx.poll().is_none());
    assert_eq!(abandoned_a.load(Ordering::Acquire), 0);
    assert_eq!(abandoned_b.load(Ordering::Acquire), 1);
    assert_eq!(abandoned_c.load(Ordering::Acquire), 1);
}

#[test]
fn held_quantum_ref_never_delays_abandoned_on_lane_less_graph_only_retirement() {
    let clock = StepClock::new();
    let (lanes, _timelines) = FakeTimeline::pool_stepped(&["lane0"], &clock);

    let mut spec = StageGraphSpec::new();
    let b = spec.stage(StageSpec {
        name: "B",
        lanes: vec![],
    });
    let c = spec.stage(StageSpec {
        name: "C",
        lanes: vec![],
    });
    spec.edge(b, c, EdgeKind::Submission).unwrap();

    let ran_b = Arc::new(AtomicUsize::new(0));
    let ran_c = Arc::new(AtomicUsize::new(0));
    let abandoned_b = Arc::new(AtomicUsize::new(0));
    let abandoned_c = Arc::new(AtomicUsize::new(0));

    let stages: Vec<Arc<dyn Stage<u64>>> = vec![
        Arc::new(HostTrackStage {
            ran: Arc::clone(&ran_b),
            abandoned: Arc::clone(&abandoned_b),
        }),
        Arc::new(HostTrackStage {
            ran: Arc::clone(&ran_c),
            abandoned: Arc::clone(&abandoned_c),
        }),
    ];

    let retired_q = MpscQueue::<(u64, QuantumOutcome)>::bounded(8);
    let retired_tx = retired_q.producer();
    let mut retired_rx = retired_q.consumer();

    let runtime = GraphRuntime {
        lanes,
        clock: Clock::stepped(clock),
        retries: Arc::new(RetryCounts::default()),
        retry_backstop: DEFAULT_RETRY_BACKSTOP,
    };
    let graph = StageGraph::new_unattached(spec, stages, runtime, move |q, outcome| {
        assert!(retired_tx.offer((q, outcome)).is_ok());
    })
    .expect("build unattached StageGraph");
    let mut driver = Driver::new(&graph);

    let qref = graph.start(2, Vec::new(), Some(0)).expect("start quantum");
    graph.kill_all_and_complete();
    driver.pump();

    assert_eq!(ran_b.load(Ordering::Acquire), 0);
    assert_eq!(ran_c.load(Ordering::Acquire), 0);
    assert_eq!(
        abandoned_b.load(Ordering::Acquire),
        1,
        "QuantumRef must not delay Stage::abandoned on B"
    );
    assert_eq!(
        abandoned_c.load(Ordering::Acquire),
        1,
        "QuantumRef must not delay Stage::abandoned on C"
    );
    assert_eq!(
        graph.live(),
        1,
        "quantum stays unretired while QuantumRef is held"
    );
    assert!(retired_rx.poll().is_none());

    drop(qref);
    driver.pump();
    assert_eq!(graph.live(), 0);
    assert_eq!(retired_rx.poll(), Some((2, QuantumOutcome::Killed)));
    assert!(retired_rx.poll().is_none());
    assert_eq!(abandoned_b.load(Ordering::Acquire), 1);
    assert_eq!(abandoned_c.load(Ordering::Acquire), 1);
}
