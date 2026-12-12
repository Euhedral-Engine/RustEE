//! A graph on a real lattice owns one source per partition: they attach when the graph is built, stay attached while
//! it idles, and a closed graph refuses to start a quantum.

#![cfg(target_os = "linux")]
#![allow(
    clippy::disallowed_methods,
    reason = "the test waits on a channel under a hang deadline"
)]

use std::num::NonZeroUsize;
use std::sync::Arc;
use std::sync::mpsc;
use std::time::Duration;

use euhedral_core::config::{FragmentConfig, IdlePolicy, LatticeConfig};
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::impls::{BaseCloneableObject, DefaultExecutor};
use euhedral_graph::{
    Clock, DEFAULT_RETRY_BACKSTOP, GraphError, GraphRuntime, LanePool, QuantumOutcome, QueueId,
    Stage, StageCx, StageError, StageGraph, StageGraphSpec, StageSpec, Submitted, Timeline,
};
use euhedral_hardware_utils::affinity;

const PARTITIONS: usize = 3;
const DEADLINE: Duration = Duration::from_secs(20);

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

fn start_lattice() -> Arc<ControlPlaneLattice> {
    let allowed = affinity::base_mask();
    let cpus: Vec<usize> = allowed.iter().take(2).collect();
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
    config.name = "stage-graph-pool-test".into();
    config.shard_name = "stage-graph-pool-test".into();
    config.allowed_cpus = cpus.iter().copied().collect();
    config.shutdown_timeout = Duration::from_secs(5);
    config.startup_timeout = Duration::from_secs(10);
    let lattice = ControlPlaneLattice::new(config).unwrap();
    lattice.start().unwrap();
    lattice
}

#[test]
fn a_graph_attaches_its_partitions_at_build_and_keeps_them_while_idle() {
    let lattice = start_lattice();
    let pool = Arc::new(
        LanePool::new(vec![
            Arc::new(IdleLane(QueueId::next())) as Arc<dyn Timeline>
        ])
        .unwrap(),
    );
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "host",
        lanes: Vec::new(),
    });
    let (retired, retirements) = mpsc::channel();
    let handles = lattice.registry().upstream_handle_count();
    let graph = StageGraph::new(
        spec,
        vec![Arc::new(HostStage) as Arc<dyn Stage<u64>>],
        GraphRuntime {
            lanes: pool,
            clock: Clock::wall(),
            retries: Arc::default(),
            retry_backstop: DEFAULT_RETRY_BACKSTOP,
        },
        &lattice,
        NonZeroUsize::new(PARTITIONS).unwrap(),
        move |quantum, outcome| {
            let _ = retired.send((quantum, outcome));
        },
    )
    .expect("a valid graph");
    assert_eq!(
        lattice.registry().upstream_handle_count(),
        handles + PARTITIONS as u64,
        "one source per partition attached at build"
    );
    for quantum in 0..2 {
        let _ = graph.start(quantum, Vec::new(), Some(0));
        let (done, outcome) = retirements
            .recv_timeout(DEADLINE)
            .expect("a worker ran the quantum");
        assert_eq!((done, outcome), (quantum, QuantumOutcome::Completed));
        assert_eq!(
            lattice.registry().upstream_handle_count(),
            handles + PARTITIONS as u64,
            "the sources stay attached while the graph idles"
        );
    }
    graph.complete();
    let refused = graph.start(9, Vec::new(), Some(0)).unwrap_err();
    assert_eq!((refused.quantum, refused.error), (9, GraphError::Closed));
    lattice.close().wait();
}

fn one_stage_spec() -> StageGraphSpec {
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "host",
        lanes: Vec::new(),
    });
    spec
}

fn build_graph(
    lattice: &ControlPlaneLattice,
    spec: StageGraphSpec,
    retire: impl Fn(u64, QuantumOutcome) + Send + Sync + 'static,
) -> Result<Arc<StageGraph<u64, dyn Timeline>>, GraphError> {
    let lanes = LanePool::new(vec![
        Arc::new(IdleLane(QueueId::next())) as Arc<dyn Timeline>
    ])
    .unwrap();
    StageGraph::new(
        spec,
        vec![Arc::new(HostStage) as Arc<dyn Stage<u64>>],
        GraphRuntime {
            lanes: Arc::new(lanes),
            clock: Clock::wall(),
            retries: Arc::default(),
            retry_backstop: DEFAULT_RETRY_BACKSTOP,
        },
        lattice,
        NonZeroUsize::new(PARTITIONS).unwrap(),
        retire,
    )
}

#[test]
fn a_graph_with_small_reuse_counts_and_a_small_chunk_runs_every_quantum() {
    let lattice = start_lattice();
    let mut spec = one_stage_spec();
    spec.set_pooled_runs(1)
        .set_pooled_frames(2)
        .set_chunk_size(2);
    let (retired, retirements) = mpsc::channel();
    let graph = build_graph(&lattice, spec, move |quantum, outcome| {
        let _ = retired.send((quantum, outcome));
    })
    .expect("a graph with small reuse counts and a small chunk");
    for quantum in 0..8 {
        let _ = graph.start(quantum, Vec::new(), Some(0));
        let (done, outcome) = retirements
            .recv_timeout(DEADLINE)
            .expect("a worker retired the quantum");
        assert_eq!((done, outcome), (quantum, QuantumOutcome::Completed));
    }
    graph.complete();
    lattice.close().wait();
}

#[test]
fn a_graph_with_reuse_off_builds_and_runs_every_quantum() {
    let lattice = start_lattice();
    let mut spec = one_stage_spec();
    spec.set_pooled_runs(0).set_pooled_frames(0);
    let (retired, retirements) = mpsc::channel();
    let graph = build_graph(&lattice, spec, move |quantum, outcome| {
        let _ = retired.send((quantum, outcome));
    })
    .expect("a graph with reuse off");
    for quantum in 0..8 {
        let _ = graph.start(quantum, Vec::new(), Some(0));
        let (done, outcome) = retirements
            .recv_timeout(DEADLINE)
            .expect("a worker retired the quantum");
        assert_eq!((done, outcome), (quantum, QuantumOutcome::Completed));
    }
    graph.complete();
    lattice.close().wait();
}

#[test]
fn a_graph_refuses_a_reuse_count_its_pool_cannot_hold_before_it_attaches_a_source() {
    let lattice = start_lattice();
    let handles = lattice.registry().upstream_handle_count();
    let mut too_many_runs = one_stage_spec();
    too_many_runs.set_pooled_runs(usize::MAX);
    let runs_max = build_graph(&lattice, too_many_runs, |_, _| {});
    assert!(matches!(runs_max, Err(GraphError::RunCapacity(_))));
    let mut too_many_frames = one_stage_spec();
    too_many_frames.set_pooled_frames(usize::MAX);
    let frames_max = build_graph(&lattice, too_many_frames, |_, _| {});
    assert!(matches!(frames_max, Err(GraphError::Pool(_))));
    let mut no_chunk = one_stage_spec();
    no_chunk.set_chunk_size(0);
    let chunk_zero = build_graph(&lattice, no_chunk, |_, _| {});
    assert!(matches!(chunk_zero, Err(GraphError::Pool(_))));
    assert_eq!(
        lattice.registry().upstream_handle_count(),
        handles,
        "a refused graph attaches no source"
    );
    lattice.close().wait();
}
