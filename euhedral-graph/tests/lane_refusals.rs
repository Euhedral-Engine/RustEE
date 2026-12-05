//! A bad lane id or builder misuse returns an error, leaves the pool or builder as it was, and a later good call works.

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use euhedral_graph::testing::{FakeTimeline, StageHarness};
use euhedral_graph::{
    Clock, ControlError, DEFAULT_RETRY_BACKSTOP, GraphError, GraphRuntime, LaneId, LanePool,
    LanePoolBuilder, QuantumOutcome, QueueId, Stage, StageCx, StageError, StageGraph,
    StageGraphSpec, StageSpec, Submitted, Timeline,
};

#[derive(Debug)]
struct IdleLane(QueueId);

impl Timeline for IdleLane {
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

struct HostStage;

impl Stage<u64> for HostStage {
    fn run(&self, _quantum: &u64, _cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        Ok(Submitted::done())
    }
}

fn idle() -> Arc<dyn Timeline> {
    Arc::new(IdleLane(QueueId::next()))
}

#[test]
fn a_pool_of_no_lanes_or_of_more_than_64_is_refused() {
    assert!(matches!(
        LanePool::new(Vec::new()),
        Err(ControlError::Invalid(_))
    ));
    assert!(matches!(
        LanePool::new((0..65).map(|_| idle()).collect()),
        Err(ControlError::Invalid(_))
    ));
    assert!(matches!(
        LanePool::<IdleLane>::typed(Vec::new()),
        Err(ControlError::Invalid(_))
    ));
    let full = LanePool::new((0..64).map(|_| idle()).collect()).unwrap();
    assert_eq!(full.len(), 64);
}

#[test]
fn a_lane_the_pool_lacks_is_refused_and_the_pool_still_serves_its_lanes() {
    let pool = LanePool::new(vec![idle(), idle()]).unwrap();
    assert!(matches!(
        pool.lane(LaneId(2)),
        Err(ControlError::Invalid(_))
    ));
    assert!(matches!(
        pool.lane(LaneId(u16::MAX)),
        Err(ControlError::Invalid(_))
    ));
    assert_eq!(pool.len(), 2);
    assert!(pool.lane(LaneId(1)).is_ok());
}

#[test]
fn reserving_past_64_lanes_is_refused_and_reserves_nothing() {
    let mut builder = LanePoolBuilder::new();
    assert_eq!(builder.reserve(60).unwrap(), LaneId(0));
    assert!(matches!(builder.reserve(5), Err(ControlError::Invalid(_))));
    assert!(matches!(
        builder.reserve(usize::MAX),
        Err(ControlError::Invalid(_))
    ));
    assert_eq!(builder.reserve(4).unwrap(), LaneId(60));
}

#[test]
fn setting_an_unreserved_or_a_set_lane_is_refused_and_keeps_the_first_queue() {
    let mut builder = LanePoolBuilder::new();
    let lane = builder.reserve(1).unwrap();
    assert!(matches!(
        builder.set(LaneId(1), idle()),
        Err(ControlError::Invalid(_))
    ));
    let first = idle();
    builder.set(lane, first.clone()).unwrap();
    assert!(matches!(
        builder.set(lane, idle()),
        Err(ControlError::Invalid(_))
    ));
    let pool = builder.build().unwrap();
    assert_eq!(pool.lane(lane).unwrap().id(), first.id());
}

#[test]
fn building_with_an_unset_lane_is_refused_and_the_builder_finishes_later() {
    let mut builder = LanePoolBuilder::new();
    assert!(matches!(builder.build(), Err(ControlError::Invalid(_))));
    let first = builder.reserve(2).unwrap();
    let held = idle();
    builder.set(first, held.clone()).unwrap();
    assert!(matches!(builder.build(), Err(ControlError::Invalid(_))));
    let second = idle();
    builder.set(LaneId(1), second.clone()).unwrap();
    let pool = builder.build().unwrap();
    assert_eq!(pool.len(), 2);
    assert_eq!(pool.lane(first).unwrap().id(), held.id());
    assert_eq!(pool.lane(LaneId(1)).unwrap().id(), second.id());
}

fn runtime(lanes: &Arc<LanePool>) -> GraphRuntime<dyn Timeline> {
    GraphRuntime {
        lanes: lanes.clone(),
        clock: Clock::wall(),
        retries: Arc::default(),
        retry_backstop: DEFAULT_RETRY_BACKSTOP,
    }
}

fn graph_on(
    lanes: &Arc<LanePool>,
    stage_lanes: Vec<LaneId>,
) -> Result<Arc<StageGraph<u64, dyn Timeline>>, GraphError> {
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "host",
        lanes: stage_lanes,
    });
    StageGraph::new_unattached(
        spec,
        vec![Arc::new(HostStage) as Arc<dyn Stage<u64>>],
        runtime(lanes),
        |_: u64, _: QuantumOutcome| {},
    )
}

#[test]
fn a_stage_on_a_lane_outside_the_pool_is_refused_and_the_pool_builds_a_good_graph() {
    let lanes = Arc::new(LanePool::new(vec![idle()]).unwrap());
    assert!(matches!(
        graph_on(&lanes, vec![LaneId(1)]),
        Err(GraphError::Lanes(_))
    ));
    assert!(graph_on(&lanes, vec![LaneId(0)]).is_ok());
}

#[test]
fn a_harness_lane_the_pool_lacks_is_refused_and_a_good_lane_still_runs() {
    let (lanes, _timelines) = FakeTimeline::pool(&["a"]);
    let harness = StageHarness::new(lanes);
    assert!(matches!(
        harness.on_lane(LaneId(9)),
        Err(ControlError::Invalid(_))
    ));
    let (lanes, _timelines) = FakeTimeline::pool(&["a"]);
    let harness = StageHarness::new(lanes).on_lane(LaneId(0)).unwrap();
    assert!(harness.run(&HostStage, &1).result.is_ok());
}

struct Counting(AtomicUsize);

impl Stage<u64> for Counting {
    fn run(&self, _quantum: &u64, _cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        Ok(Submitted::done())
    }

    fn abandoned(&self, _quantum: &u64, _home: Option<&dyn Timeline>) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }

    fn abandoned_may_enqueue(&self) -> bool {
        true
    }
}

#[test]
fn an_abandoned_home_lane_the_pool_lacks_is_refused_without_calling_the_hook() {
    let (lanes, _timelines) = FakeTimeline::pool(&["a"]);
    let harness = StageHarness::new(lanes).on_lane(LaneId(0)).unwrap();
    let stage = Counting(AtomicUsize::new(0));
    assert!(matches!(
        harness.abandoned(&stage, &1, LaneId(9)),
        Err(ControlError::Invalid(_))
    ));
    assert_eq!(stage.0.load(Ordering::Relaxed), 0);
    harness.abandoned(&stage, &1, LaneId(0)).unwrap();
    assert_eq!(stage.0.load(Ordering::Relaxed), 1);
}
