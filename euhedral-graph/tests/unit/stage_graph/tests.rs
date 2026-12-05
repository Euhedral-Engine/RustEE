
use euhedral_core::frames::FrameBox;
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicU32, AtomicU64};
use std::sync::{Barrier, Mutex, MutexGuard, OnceLock, PoisonError, Weak};

use euhedral_core::generics::{AbstractExecutor, LatticeSource};
use euhedral_core::impls::DefaultExecutor;

use euhedral_hardware_utils::affinity::AffinityCapability;
use euhedral_hardware_utils::topology::CpuInfo;

use super::*;
use crate::{ControlError, LaneControl, QueueId, Timeline};

pub(super) fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// A lane whose work completes when the test says so. With `controlled`, it also takes a retirement and a wait on
/// another lane's marker, as a backend's lane does; the retirement arrives at [`finish`](Self::finish).
#[derive(Debug)]
pub(super) struct HandLane {
    id: QueueId,
    submitted: AtomicU64,
    completed: AtomicU64,
    controlled: bool,
    /// The markers other lanes awaited on this one, in order.
    awaits: Mutex<Vec<Marker>>,
    /// The retirements armed and not yet arrived.
    slots: Mutex<Vec<Arc<RetireSlot>>>,
    armed: AtomicU32,
    /// The status the next arrivals carry.
    status: AtomicI32,
    /// Refuses the next arming (`Busy`).
    refuse: AtomicBool,
    /// Makes the next query of what the lane completed panic.
    panics: AtomicBool,
    /// Arrives each retirement as it is armed.
    retire_at_once: AtomicBool,
}

impl Default for HandLane {
    fn default() -> Self {
        Self::with(false)
    }
}

#[test]
fn a_completion_edge_whose_marker_query_panics_still_retires_its_quantum() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[], Act::Cpu)],
        &[(0, 1, Completion)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    // The stage ran, and its completion frame waits for the marker.
    h.pump();
    assert_eq!(h.ran(1), [0]);
    // The query panics while the work is not done: the wait holds.
    h.hands[0].panics.store(true, Ordering::Release);
    h.pump();
    assert_eq!(h.ran(1).len(), 1, "nothing ran on unfinished timeline work");
    assert!(h.retired(1).is_empty(), "the quantum waits for the marker");
    h.finish_lanes();
    h.pump();
    assert!(
        !h.retired(1).is_empty(),
        "the quantum never retired: live = {}",
        graph.live()
    );
    assert_eq!(graph.live(), 0);
}

#[test]
fn a_boundary_wait_whose_marker_query_panics_still_retires_its_quantum() {
    let h = Harness::new(1);
    let graph = h.graph(&[(&[0], Act::Submit)], &[]);
    let _ = graph.start(1, Vec::new(), Some(0));
    // The stage ran, and the quantum's boundary waits for the lane's marker.
    h.pump();
    assert_eq!(h.ran(1), [0]);
    // The query panics while the work is not done: the wait holds.
    h.hands[0].panics.store(true, Ordering::Release);
    h.pump();
    assert_eq!(h.ran(1).len(), 1, "nothing ran on unfinished timeline work");
    assert!(h.retired(1).is_empty(), "the quantum waits for the marker");
    h.finish_lanes();
    h.pump();
    assert!(
        !h.retired(1).is_empty(),
        "the quantum never retired: live = {}",
        graph.live()
    );
    assert_eq!(graph.live(), 0);
}

impl HandLane {
    fn with(controlled: bool) -> Self {
        Self {
            id: QueueId::next(),
            submitted: AtomicU64::new(0),
            completed: AtomicU64::new(0),
            controlled,
            awaits: Mutex::default(),
            slots: Mutex::default(),
            armed: AtomicU32::new(0),
            status: AtomicI32::new(0),
            refuse: AtomicBool::new(false),
            panics: AtomicBool::new(false),
            retire_at_once: AtomicBool::new(false),
        }
    }

    pub(super) fn submit(&self) -> u64 {
        self.submitted.fetch_add(1, Ordering::AcqRel) + 1
    }

    /// Completes what was submitted, and tells every retirement armed so far.
    pub(super) fn finish(&self) {
        self.completed
            .store(self.submitted.load(Ordering::Acquire), Ordering::Release);
        let status = self.status.load(Ordering::Acquire);
        let slots: Vec<_> = lock(&self.slots).drain(..).collect();
        for slot in slots {
            slot.arrive(status);
        }
    }

    /// Arrives each retirement as it is armed.
    pub(super) fn retire_at_once(&self) {
        self.retire_at_once.store(true, Ordering::Release);
    }

    pub(super) fn armed(&self) -> u32 {
        self.armed.load(Ordering::Acquire)
    }

    /// The retirements armed and not yet arrived.
    pub(super) fn slots(&self) -> Vec<Arc<RetireSlot>> {
        lock(&self.slots).clone()
    }

    /// Completes the work up to marker `value` only (no retirement is told: for a query-only lane).
    pub(super) fn reach(&self, value: u64) {
        self.completed.store(value, Ordering::Release);
    }
}

impl Timeline for HandLane {
    fn id(&self) -> QueueId {
        self.id
    }

    fn completed(&self) -> u64 {
        assert!(
            !self.panics.swap(false, Ordering::AcqRel),
            "the lane's query panics"
        );
        self.completed.load(Ordering::Acquire)
    }

    fn name(&self) -> &str {
        "hand"
    }

    fn control(&self) -> Option<&dyn LaneControl> {
        self.controlled.then_some(self as &dyn LaneControl)
    }
}

impl LaneControl for HandLane {
    fn await_marker(&self, marker: Marker) -> Result<(), ControlError> {
        lock(&self.awaits).push(marker);
        Ok(())
    }

    fn notify_retired(&self, slot: &Arc<RetireSlot>) -> Result<(), ControlError> {
        if self.refuse.swap(false, Ordering::AcqRel) {
            return Err(ControlError::Busy);
        }
        self.armed.fetch_add(1, Ordering::AcqRel);
        lock(&self.slots).push(slot.clone());
        if self.retire_at_once.load(Ordering::Acquire) {
            self.finish();
        }
        Ok(())
    }

    fn confirm_retired(&self, status: i32) -> Option<ControlError> {
        (status != 0).then(|| ControlError::Failed(format!("timeline status {status}")))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Event {
    Ran {
        q: u64,
        stage: usize,
        lane: Option<u16>,
        waits: Vec<(u16, u64)>,
    },
    Abandoned {
        q: u64,
        stage: usize,
    },
    Retired {
        q: u64,
        outcome: QuantumOutcome,
    },
    /// A stage's gate was asked.
    Gated {
        q: u64,
        stage: usize,
    },
    /// A stage's `abandoned` hook ran, with this many lane joins awaited on the home lane and retirements armed there.
    AbandonedAt {
        q: u64,
        stage: usize,
        awaited: usize,
        armed: u32,
    },
    /// A stage's `retired` hook.
    Hook {
        q: u64,
        stage: usize,
        committed: bool,
    },
}

type Log = Arc<Mutex<Vec<Event>>>;
/// The lane a stage ran on and its waits, as (lane, value).
pub(super) type RanWith = (Option<u16>, Vec<(u16, u64)>);

/// The host work of a stage: `fire` finishes it, now or when a quantum's stage gets to run (one token serves
/// every quantum of its stage).
#[derive(Clone, Default)]
pub(super) struct Token(Arc<Mutex<(bool, Vec<Option<HostFire>>)>>);

impl Token {
    /// A completion for a stage's run to return; its fire is kept, or fired at once if the token already is.
    fn completion(&self) -> HostCompletion {
        let (completion, fire) = HostCompletion::new();
        let mut state = lock(&self.0);
        if state.0 {
            drop(state);
            fire.fire();
        } else {
            state.1.push(Some(fire));
        }
        completion
    }

    /// Finishes the host work of every run so far and of the runs to come.
    pub(super) fn fire(&self) {
        let fires = {
            let mut state = lock(&self.0);
            state.0 = true;
            mem::take(&mut state.1)
        };
        for fire in fires.into_iter().flatten() {
            fire.fire();
        }
    }

    /// Finishes the host work of the `run`th stage run only.
    pub(super) fn fire_run(&self, run: usize) {
        let fire = lock(&self.0).1[run].take();
        fire.expect("the run's host work is not finished yet")
            .fire();
    }

    /// Drops the handles of the runs so far without firing them.
    pub(super) fn drop_unfired(&self) {
        drop(mem::take(&mut lock(&self.0).1));
    }
}

#[derive(Clone)]
pub(super) enum Act {
    Submit,
    Cpu,
    Fail,
    Panic,
    Host(Token),
    /// Hands its host work's handle back dropped, unfired.
    HostLost,
    /// Answers `Retry` while the count is above 0 (counting down), then submits.
    Retry(Arc<AtomicU32>),
    /// Runs the hook, then submits.
    Hook(Arc<dyn Fn() + Send + Sync>),
    /// Calls the check with the quantum's id, then finishes on the host.
    Check(Arc<dyn Fn(u64) + Send + Sync>),
}

/// What a probe does at its gate.
#[derive(Clone)]
pub(super) enum GateAct {
    Pass,
    /// Holds the stage: the gate goes to the list, for the test to release.
    Hold(Arc<Mutex<Vec<Gate>>>),
    /// Panics.
    Panic,
    /// Answers `false` without taking a gate.
    HoldNothing,
    /// Takes a gate and drops it unreleased.
    DropIt,
    /// Passes, noting how many retirements lane 0 had armed.
    SeesArmed(Arc<Mutex<Vec<u32>>>),
}

struct Probe {
    act: Act,
    gate: GateAct,
    log: Log,
    hands: Vec<Arc<HandLane>>,
}

impl Stage<u64> for Probe {
    fn run(&self, q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        let waits = cx.waits.iter().map(|m| (m.lane.0, m.value)).collect();
        lock(&self.log).push(Event::Ran {
            q: *q,
            stage: cx.stage.0,
            lane: cx.lane.map(|l| l.0),
            waits,
        });
        if let Act::Retry(left) = &self.act
            && left
                .try_update(Ordering::AcqRel, Ordering::Acquire, |n| n.checked_sub(1))
                .is_ok()
        {
            return Err(StageError::Retry);
        }
        let marker = cx.lane.map(|lane| {
            let hand = &self.hands[usize::from(lane.0)];
            Marker::new(hand.id, lane, hand.submit())
        });
        if let Act::Hook(hook) = &self.act {
            hook();
        }
        match &self.act {
            Act::Submit | Act::Retry(_) | Act::Hook(_) => Ok(Submitted {
                marker,
                completion: None,
            }),
            Act::Cpu => Ok(Submitted::done()),
            Act::Check(check) => {
                check(*q);
                Ok(Submitted::done())
            }
            Act::Fail => Err(StageError::Corrupt("a bad packet".into())),
            Act::Panic => panic!("the stage broke"),
            Act::Host(token) => Ok(Submitted {
                marker,
                completion: Some(token.completion()),
            }),
            Act::HostLost => Ok(Submitted {
                marker,
                completion: Some(HostCompletion::new().0),
            }),
        }
    }
}

/// A probe that knows its own id, for `abandoned`.
struct Named(usize, Probe);

impl Stage<u64> for Named {
    fn run(&self, q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        self.1.run(q, cx)
    }

    fn pass_gate(&self, q: &u64, gate: GateRef<'_>) -> bool {
        lock(&self.1.log).push(Event::Gated {
            q: *q,
            stage: self.0,
        });
        match &self.1.gate {
            GateAct::Pass => true,
            GateAct::Hold(gates) => {
                lock(gates).push(gate.hold());
                false
            }
            GateAct::Panic => panic!("the gate broke"),
            GateAct::HoldNothing => false,
            GateAct::DropIt => {
                drop(gate.hold());
                false
            }
            GateAct::SeesArmed(seen) => {
                lock(seen).push(self.1.hands[0].armed.load(Ordering::Acquire));
                true
            }
        }
    }

    fn abandoned(&self, q: &u64, _home: Option<&dyn Timeline>) {
        lock(&self.1.log).push(Event::Abandoned {
            q: *q,
            stage: self.0,
        });
        // What the home lane had seen when the hook ran: the joins awaited, the retirements armed.
        if let Some(home) = self.1.hands.first()
            && home.controlled
        {
            lock(&self.1.log).push(Event::AbandonedAt {
                q: *q,
                stage: self.0,
                awaited: lock(&home.awaits).len(),
                armed: home.armed(),
            });
        }
    }

    fn retired(&self, q: &u64, committed: bool) {
        lock(&self.1.log).push(Event::Hook {
            q: *q,
            stage: self.0,
            committed,
        });
    }
}

/// The receiver of every graph's source: it keeps the frames a `request` delivers, for the harness to run.
#[derive(Default)]
pub(super) struct Collect(pub(super) Mutex<VecDeque<FrameBox>>);

impl euhedral_core::generics::LatticeTerminal for Collect {
    fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
}

impl euhedral_core::generics::LatticeReceiver for Collect {
    fn push(&self, frame: FrameBox) {
        lock(&self.0).push_back(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _: euhedral_core::frames::Failure) {}
}

/// The source of each graph made through `Harness::unattached`, and how many items it queues.
pub(super) type Graphs = Mutex<Vec<Arc<dyn LatticeSource>>>;

pub(super) struct Harness {
    pub(super) runtime: GraphRuntime,
    /// The frames the graphs' sources delivered.
    pub(super) delivered: Arc<Collect>,
    /// The source of each graph made through `unattached`, and how many items it queues.
    pub(super) graphs: Arc<Graphs>,
    pub(super) hands: Vec<Arc<HandLane>>,
    /// The placement of the specs made by `spec`.
    placement: crate::Placement,
    /// The lanes the specs made by `spec` reserve.
    reserved: Vec<LaneId>,
    /// What the graphs' health check reads: whether the test's timeline has failed.
    failed: Arc<AtomicBool>,
    log: Log,
}

impl Harness {
    pub(super) fn new(lanes: usize) -> Self {
        Self::with_backstop(lanes, DEFAULT_RETRY_BACKSTOP)
    }

    /// A harness with `Placement::Fixed`: every stage takes `allowed[lane_of(stage) % allowed.len()]`, whatever lane it
    /// continues.
    pub(super) fn fixed(lanes: usize, lane_of: fn(usize) -> usize) -> Self {
        Self::build_with(
            lanes,
            DEFAULT_RETRY_BACKSTOP,
            crate::Placement::Fixed(lane_of),
            false,
        )
    }

    pub(super) fn with_backstop(lanes: usize, retry_backstop: Duration) -> Self {
        Self::build_with(lanes, retry_backstop, crate::Placement::Random, false)
    }

    /// A harness whose lanes take retirements and waits (a lane of a backend's lane), with `lane_of` placement.
    pub(super) fn controlled(lanes: usize, lane_of: fn(usize) -> usize) -> Self {
        Self::build_with(
            lanes,
            DEFAULT_RETRY_BACKSTOP,
            crate::Placement::Fixed(lane_of),
            true,
        )
    }

    fn build_with(
        lanes: usize,
        retry_backstop: Duration,
        placement: crate::Placement,
        controlled: bool,
    ) -> Self {
        let hands: Vec<Arc<HandLane>> = (0..lanes)
            .map(|_| Arc::new(HandLane::with(controlled)))
            .collect();
        // Fixed placement: the tests below name the lanes stages take (Java's `fixed` placement).
        let pool = Arc::new(
            LanePool::new(
                hands
                    .iter()
                    .map(|h| h.clone() as Arc<dyn Timeline>)
                    .collect(),
            )
            .unwrap(),
        );
        Self {
            runtime: GraphRuntime {
                lanes: pool,
                clock: Clock::wall(),
                retries: Arc::default(),
                retry_backstop,
            },
            delivered: Arc::default(),
            graphs: Arc::default(),
            hands,
            placement,
            reserved: Vec::new(),
            failed: Arc::default(),
            log: Arc::default(),
        }
    }

    /// The test's timeline fails: the next worker request of a graph's source makes its health check declare the
    /// lanes dead.
    pub(super) fn fail_timeline(&self) {
        self.failed.store(true, Ordering::Release);
    }

    /// A spec with this harness's placement.
    pub(super) fn spec(&self) -> StageGraphSpec {
        let mut spec = StageGraphSpec::new();
        spec.set_placement(self.placement)
            .set_reserved_lanes(&self.reserved);
        spec
    }

    /// This harness with `lanes` reserved in its specs.
    pub(super) fn with_reserved(mut self, lanes: &[u16]) -> Self {
        self.reserved = lanes.iter().map(|&l| LaneId(l)).collect();
        self
    }

    /// A graph of `stages` (lanes, act) and `edges`.
    pub(super) fn graph(
        &self,
        stages: &[(&[u16], Act)],
        edges: &[(usize, usize, EdgeKind)],
    ) -> Arc<StageGraph<u64>> {
        self.gated_graph(stages, edges, &[])
    }

    /// As `graph`, stage `i` passing its gate as `gates[i]` (`Pass` past the end).
    pub(super) fn gated_graph(
        &self,
        stages: &[(&[u16], Act)],
        edges: &[(usize, usize, EdgeKind)],
        gates: &[GateAct],
    ) -> Arc<StageGraph<u64>> {
        let mut spec = self.spec();
        let mut impls: Vec<Arc<dyn Stage<u64>>> = Vec::new();
        for (i, (lanes, act)) in stages.iter().enumerate() {
            spec.stage(StageSpec {
                name: "probe",
                lanes: lanes.iter().map(|&l| LaneId(l)).collect(),
            });
            let probe = Probe {
                act: act.clone(),
                gate: gates.get(i).cloned().unwrap_or(GateAct::Pass),
                log: self.log.clone(),
                hands: self.hands.clone(),
            };
            impls.push(Arc::new(Named(i, probe)));
        }
        for &(from, to, kind) in edges {
            spec.edge(StageId(from), StageId(to), kind).unwrap();
        }
        let (failed, lanes) = (self.failed.clone(), self.runtime.lanes.clone());
        spec.set_health_check(move |_| {
            if failed.load(Ordering::Acquire) {
                lanes.declare_dead();
            }
        });
        let log = self.log.clone();
        self.unattached(spec, impls, self.runtime.clone(), move |q, outcome| {
            lock(&log).push(Event::Retired { q, outcome });
        })
        .unwrap()
    }

    /// As `gated_graph`, with `retire` after the log entry of each retired quantum.
    fn graph_with_retire(
        &self,
        stages: &[(&[u16], Act)],
        edges: &[(usize, usize, EdgeKind)],
        gates: &[GateAct],
        retire: impl Fn(u64) + Send + Sync + 'static,
    ) -> Arc<StageGraph<u64>> {
        let mut spec = self.spec();
        let mut impls: Vec<Arc<dyn Stage<u64>>> = Vec::new();
        for (i, (lanes, act)) in stages.iter().enumerate() {
            spec.stage(StageSpec {
                name: "probe",
                lanes: lanes.iter().map(|&l| LaneId(l)).collect(),
            });
            let probe = Probe {
                act: act.clone(),
                gate: gates.get(i).cloned().unwrap_or(GateAct::Pass),
                log: self.log.clone(),
                hands: self.hands.clone(),
            };
            impls.push(Arc::new(Named(i, probe)));
        }
        for &(from, to, kind) in edges {
            spec.edge(StageId(from), StageId(to), kind).unwrap();
        }
        let log = self.log.clone();
        self.unattached(spec, impls, self.runtime.clone(), move |q, outcome| {
            lock(&log).push(Event::Retired { q, outcome });
            retire(q);
        })
        .unwrap()
    }

    /// Builds a graph whose source this harness runs frames from.
    fn unattached<Q: Send + Sync + 'static>(
        &self,
        spec: StageGraphSpec,
        stages: Vec<Arc<dyn Stage<Q>>>,
        runtime: GraphRuntime,
        retire: impl Fn(Q, QuantumOutcome) + Send + Sync + 'static,
    ) -> Result<Arc<StageGraph<Q>>, GraphError> {
        let graph = StageGraph::new_unattached(spec, stages, runtime, retire)?;
        let source = graph.source().expect("an unattached graph has a source");
        source.clone().add_downstream(self.delivered.clone());
        lock(&self.graphs).push(source);
        Ok(graph)
    }

    /// How many items wait for a frame, and how many frames wait to run, in the graphs' sources.
    fn queued(&self) -> u64 {
        (self.queue_view())()
    }

    /// `queued`, for a stage to ask from inside a run.
    fn queue_view(&self) -> Arc<dyn Fn() -> u64 + Send + Sync> {
        let (graphs, delivered) = (self.graphs.clone(), self.delivered.clone());
        Arc::new(move || {
            // What a source holds, ready or queued, is made frames among the delivered ones.
            let sources = lock(&graphs).clone();
            for source in &sources {
                source.request(u64::MAX);
            }
            lock(&delivered.0).len() as u64
        })
    }

    /// The next frame to run: one a graph's source holds, else one a graph's
    /// queued work makes.
    pub(super) fn next_frame(&self) -> Option<FrameBox> {
        let mut frame = lock(&self.delivered.0).pop_front();
        if frame.is_none() {
            for source in lock(&self.graphs).iter() {
                source.pull(&mut |f| frame = Some(f), &mut |_| false, 1);
                if frame.is_some() {
                    break;
                }
            }
        }
        if frame.is_none() {
            for source in lock(&self.graphs).iter() {
                source.request(1);
                frame = lock(&self.delivered.0).pop_front();
                if frame.is_some() {
                    break;
                }
            }
        }
        frame
    }

    /// Runs one frame, as an executor does.
    fn pump_once(&self) -> bool {
        let Some(frame) = self.next_frame() else {
            return false;
        };
        run_frame(frame);
        true
    }

    pub(super) fn pump(&self) -> usize {
        let mut ran = 0;
        while self.pump_once() {
            ran += 1;
            assert!(
                ran < 10_000_000,
                "the frames never ran out: a frame keeps publishing another one"
            );
        }
        ran
    }

    pub(super) fn finish_lanes(&self) {
        self.hands.iter().for_each(|h| h.finish());
    }

    pub(super) fn events(&self) -> Vec<Event> {
        lock(&self.log).clone()
    }

    pub(super) fn ran(&self, q: u64) -> Vec<usize> {
        self.events()
            .into_iter()
            .filter_map(|e| match e {
                Event::Ran { q: eq, stage, .. } if eq == q => Some(stage),
                _ => None,
            })
            .collect()
    }

    pub(super) fn ran_with(&self, q: u64, stage: usize) -> Option<RanWith> {
        self.events().into_iter().find_map(|e| match e {
            Event::Ran {
                q: eq,
                stage: s,
                lane,
                waits,
            } if eq == q && s == stage => Some((lane, waits)),
            _ => None,
        })
    }

    pub(super) fn abandoned(&self, q: u64) -> Vec<usize> {
        self.events()
            .into_iter()
            .filter_map(|e| match e {
                Event::Abandoned { q: eq, stage } if eq == q => Some(stage),
                _ => None,
            })
            .collect()
    }

    pub(super) fn retired(&self, q: u64) -> Vec<QuantumOutcome> {
        self.events()
            .into_iter()
            .filter_map(|e| match e {
                Event::Retired { q: eq, outcome } if eq == q => Some(outcome),
                _ => None,
            })
            .collect()
    }
}

pub(super) fn run_frame(frame: FrameBox) {
    DefaultExecutor::new().run(frame);
}

/// A stage's handle on its graph's kill switch, set once the graph exists.
pub(super) type KillSlot = Arc<OnceLock<Arc<AtomicBool>>>;

pub(super) fn fire(slot: &KillSlot) {
    slot.get()
        .expect("the slot is bound before a stage runs")
        .store(true, Ordering::Release);
}

use EdgeKind::{Completion, Submission};

#[test]
fn the_topology_rejects_cycles_unknown_stages_and_mismatched_stage_counts() {
    let mut spec = StageGraphSpec::new();
    let ids: Vec<StageId> = (0..3)
        .map(|_| {
            spec.stage(StageSpec {
                name: "s",
                lanes: vec![],
            })
        })
        .collect();
    spec.edge(ids[0], ids[1], Submission)
        .unwrap()
        .edge(ids[1], ids[2], Submission)
        .unwrap();
    assert_eq!(spec.validate(), Ok(()));
    let mut cyclic = spec.clone();
    cyclic.edge(ids[2], ids[1], Completion).unwrap();
    assert_eq!(
        cyclic.validate(),
        Err(GraphError::Cycle(vec![ids[1], ids[2]]))
    );
    let mut looped = spec.clone();
    looped.edge(ids[0], ids[0], Submission).unwrap();
    assert_eq!(looped.validate(), Err(GraphError::Cycle(vec![ids[0]])));
    let mut unknown = spec.clone();
    assert_eq!(
        unknown.edge(ids[0], StageId(9), Submission).unwrap_err(),
        GraphError::UnknownStage(StageId(9))
    );
    assert_eq!(
        unknown.edge(StageId(9), ids[0], Submission).unwrap_err(),
        GraphError::UnknownStage(StageId(9))
    );
    assert_eq!(unknown.edges(), spec.edges(), "refused edges are not added");
    let harness = Harness::new(1);
    let result =
        StageGraph::<u64>::new_unattached(spec, Vec::new(), harness.runtime.clone(), |_, _| {});
    assert_eq!(
        result.err(),
        Some(GraphError::StageCount { spec: 3, given: 0 })
    );
}

/// StageGraphTest.linearGraphExposesOnlyTheRootAndEachSubmissionPublishesOnlyItsSuccessor
#[test]
fn a_linear_graph_publishes_only_its_root_and_each_submission_publishes_only_its_successor() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[
            (&[0], Act::Submit),
            (&[0], Act::Submit),
            (&[0], Act::Submit),
        ],
        &[(0, 1, Submission), (1, 2, Submission)],
    );
    let _ = graph.start(7, Vec::new(), Some(0));
    assert_eq!(h.queued(), 1, "only the root is published");
    for expected in [vec![0], vec![0, 1], vec![0, 1, 2]] {
        assert!(h.pump_once());
        assert_eq!(h.ran(7), expected);
    }
    assert_eq!(
        h.ran_with(7, 1),
        Some((Some(0), vec![])),
        "one lane: no waits"
    );
    assert_eq!(graph.live(), 1);
    assert!(h.retired(7).is_empty(), "the boundary is not reached");
}

/// StageGraphTest.fanOutPublishesBothBranchesAndFanInPublishesTheJoinExactlyOnce and
/// placementKeepsTheLongestChainOnTheHomeLaneWhicheverBranchRunsFirst
#[test]
fn fan_out_runs_both_branches_and_fan_in_runs_the_join_once_behind_the_other_lane() {
    let h = Harness::new(2);
    let both: &[u16] = &[0, 1];
    // 0 -> 1 -> 3 -> 4 is the longest path; 0 -> 2 -> 4 is the side branch, which only the other lane allows.
    let graph = h.graph(
        &[
            (both, Act::Submit),
            (both, Act::Submit),
            (&[1], Act::Submit),
            (both, Act::Submit),
            (both, Act::Submit),
        ],
        &[
            (0, 1, Submission),
            (1, 3, Submission),
            (3, 4, Submission),
            (0, 2, Submission),
            (2, 4, Submission),
        ],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    let mut ran = h.ran(1);
    ran.sort_unstable();
    assert_eq!(ran, [0, 1, 2, 3, 4], "each stage ran once");
    let lane = |s| h.ran_with(1, s).unwrap().0.unwrap();
    assert_eq!(lane(1), lane(0), "the long chain keeps its root's lane");
    assert_eq!(lane(3), lane(0));
    assert_ne!(lane(2), lane(0), "the side branch takes the other lane");
    assert_eq!(lane(4), lane(3), "the join continues the chain's lane");
    let (_, waits) = h.ran_with(1, 4).unwrap();
    assert_eq!(waits.len(), 1, "the join waits for the side branch only");
    assert_eq!(waits[0].0, lane(2));
}

/// Java `fixed` placement overrides everything: a stage takes its fixed lane although it is the critical successor of
/// a predecessor on another one.
#[test]
fn a_fixed_placement_overrides_the_lane_a_stage_would_continue() {
    let h = Harness::fixed(2, usize::from);
    // 0 -> 1: stage 1 would continue stage 0's lane (0), but its fixed lane is 1.
    let graph = open_graph(&h, 2, 2, &[(0, 1, Submission)]);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(lanes_of(&h, 2), [0, 1]);
    let (_, waits) = h.ran_with(1, 1).unwrap();
    assert_eq!(waits.len(), 1, "it waits on the predecessor's marker");
}

/// The lane each stage of a graph ran on, after one quantum ran to its end.
fn lanes_of(h: &Harness, stages: usize) -> Vec<u16> {
    (0..stages)
        .map(|s| h.ran_with(1, s).unwrap().0.unwrap())
        .collect()
}

/// A graph of `stages` stages that may run on any of the harness's `lanes`.
fn open_graph(
    h: &Harness,
    lanes: u16,
    stages: usize,
    edges: &[(usize, usize, EdgeKind)],
) -> Arc<StageGraph<u64>> {
    let allowed: Vec<u16> = (0..lanes).collect();
    let stages: Vec<(&[u16], Act)> = (0..stages)
        .map(|_| (allowed.as_slice(), Act::Submit))
        .collect();
    h.graph(&stages, edges)
}

/// A graph whose stage `i` may run on the lanes `allowed[i]`.
fn graph_allowed(
    h: &Harness,
    allowed: &[&[u16]],
    edges: &[(usize, usize, EdgeKind)],
) -> Arc<StageGraph<u64>> {
    let stages: Vec<(&[u16], Act)> = allowed.iter().map(|lanes| (*lanes, Act::Submit)).collect();
    h.graph(&stages, edges)
}

#[test]
fn a_fan_out_spreads_its_branches_over_the_lanes_and_the_join_waits_for_the_other_branch() {
    let h = Harness::new(2);
    // 0 -> {1, 2} -> 3. The branches tie; the first listed, 1, continues the root's lane; 2 is allowed on the
    // other lane only.
    let graph = graph_allowed(
        &h,
        &[&[0, 1], &[0, 1], &[1], &[0, 1]],
        &[
            (0, 1, Submission),
            (0, 2, Submission),
            (1, 3, Submission),
            (2, 3, Submission),
        ],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    let lane = lanes_of(&h, 4);
    assert_eq!(
        lane[1], lane[0],
        "the critical branch continues the root's lane"
    );
    assert_ne!(lane[2], lane[1], "the other branch takes the other lane");
    // Both branches are critical successors of the join; the one visited last (2) is continued.
    assert_eq!(lane[3], lane[2], "the join continues a branch's lane");
    let (_, waits) = h.ran_with(1, 3).unwrap();
    assert_eq!(
        waits,
        [(lane[1], 2)],
        "the join waits on the marker of the branch it did not continue"
    );
}

#[test]
fn a_chain_keeps_one_lane() {
    let h = Harness::new(3);
    let graph = open_graph(
        &h,
        3,
        4,
        &[(0, 1, Submission), (1, 2, Submission), (2, 3, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    let lane = lanes_of(&h, 4);
    assert!(lane.iter().all(|&l| l == lane[0]), "{lane:?}");
    let (_, waits) = h.ran_with(1, 3).unwrap();
    assert!(waits.is_empty(), "one lane: no waits");
}

#[test]
fn a_wider_fan_out_uses_every_lane() {
    let h = Harness::new(3);
    // The first listed branch continues the root; the others are allowed on one other lane each.
    let graph = graph_allowed(
        &h,
        &[&[0, 1, 2], &[0, 1, 2], &[1], &[2]],
        &[(0, 1, Submission), (0, 2, Submission), (0, 3, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    let lane = lanes_of(&h, 4);
    assert_eq!(
        lane[1], lane[0],
        "the first listed branch continues the root"
    );
    let mut branches = lane[1..].to_vec();
    branches.sort_unstable();
    assert_eq!(
        branches,
        [0, 1, 2],
        "three branches on three lanes: {lane:?}"
    );
}

#[test]
fn a_longer_branch_continues_the_lane_whatever_its_place_in_the_edge_order() {
    let h = Harness::new(2);
    // 0 -> 1 (a sink, allowed on the other lane only) and 0 -> 2 -> 3: 2 has the greater height although 1 is listed
    // first.
    let graph = graph_allowed(
        &h,
        &[&[0, 1], &[1], &[0, 1], &[0, 1]],
        &[(0, 1, Submission), (0, 2, Submission), (2, 3, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    let lane = lanes_of(&h, 4);
    assert_eq!(lane[2], lane[0]);
    assert_eq!(lane[3], lane[0]);
    assert_ne!(lane[1], lane[0]);
}

/// The stage each stage continues, by `markPaths`' rule, for `edges` over `stages` stages.
fn continues(stages: usize, edges: &[(usize, usize, EdgeKind)]) -> Vec<Option<usize>> {
    let mut spec = StageGraphSpec::new();
    for _ in 0..stages {
        spec.stage(StageSpec {
            name: "s",
            lanes: vec![LaneId(0)],
        });
    }
    for &(from, to, kind) in edges {
        spec.edge(StageId(from), StageId(to), kind).unwrap();
    }
    Topology::of(&spec)
        .unwrap()
        .path_predecessor
        .iter()
        .map(|p| p.map(|p| p.0))
        .collect()
}

#[test]
fn of_equal_heights_the_first_listed_successor_continues() {
    assert_eq!(
        continues(3, &[(0, 1, Submission), (0, 2, Submission)]),
        [None, Some(0), None]
    );
    assert_eq!(
        continues(3, &[(0, 2, Submission), (0, 1, Submission)]),
        [None, None, Some(0)]
    );
}

#[test]
fn a_strictly_greater_height_beats_an_earlier_successor() {
    // 1 is a sink listed first; 2 leads on to 3.
    assert_eq!(
        continues(
            4,
            &[(0, 1, Submission), (0, 2, Submission), (2, 3, Submission)]
        ),
        [None, None, Some(0), Some(2)]
    );
}

#[test]
fn a_join_continues_the_last_visited_of_the_predecessors_it_is_critical_for() {
    // 0 -> 1 -> 3 -> 4 and 0 -> 2 -> 4: sinks first, 4's predecessors are visited in stage
    // order (2, then 3), so 3 continues into 4 and the side branch 2 continues nothing.
    let edges = [
        (0, 1, Submission),
        (1, 3, Submission),
        (3, 4, Submission),
        (0, 2, Submission),
        (2, 4, Submission),
    ];
    assert_eq!(
        continues(5, &edges),
        [None, Some(0), None, Some(1), Some(3)]
    );
    // The same graph with the branches' stage indexes swapped visits the chain first.
    let swapped = [
        (0, 1, Submission),
        (1, 2, Submission),
        (2, 4, Submission),
        (0, 3, Submission),
        (3, 4, Submission),
    ];
    assert_eq!(
        continues(5, &swapped),
        [None, Some(0), Some(1), None, Some(3)]
    );
}

#[test]
fn a_join_continues_only_the_predecessor_it_is_the_critical_successor_of() {
    // 0 -> {2, 3}, 1 -> 2; 3 -> 4 -> 5. 0's critical successor is 3 (taller), and 1's is 2,
    // so 2 continues 1; it is not the critical successor of 0.
    assert_eq!(
        continues(
            6,
            &[
                (0, 2, Submission),
                (0, 3, Submission),
                (1, 2, Submission),
                (3, 4, Submission),
                (4, 5, Submission),
            ]
        ),
        [None, None, Some(1), Some(0), Some(3), Some(4)]
    );
}

#[test]
fn a_completion_edge_never_carries_a_lane() {
    assert_eq!(
        continues(3, &[(0, 1, Completion), (1, 2, Submission)]),
        [None, None, Some(1)]
    );
}

/// StageGraphTest.crossLaneDependenciesAreOrderedByMarkersAndUsedLanesJoinTheHomeLaneBeforeRetirement
#[test]
fn cross_lane_dependencies_wait_on_markers_and_retirement_waits_for_every_lane_used() {
    let h = Harness::new(2);
    let graph = h.graph(
        &[
            (&[0], Act::Submit),
            (&[1], Act::Submit),
            (&[1], Act::Submit),
        ],
        &[(0, 1, Submission), (1, 2, Submission)],
    );
    let _ = graph.start(3, Vec::new(), Some(0));
    h.pump();
    assert_eq!(
        h.ran_with(3, 1),
        Some((Some(1), vec![(0, 1)])),
        "the compute waits for the parse on the timeline"
    );
    assert_eq!(
        h.ran_with(3, 2),
        Some((Some(1), vec![])),
        "same lane: its order suffices"
    );
    assert!(h.retired(3).is_empty());
    h.hands[1].finish();
    h.pump();
    assert!(h.retired(3).is_empty(), "lane 0 has not reached the parse");
    h.hands[0].finish();
    h.pump();
    assert_eq!(h.retired(3), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
    assert!(
        h.abandoned(3).is_empty(),
        "a quantum whose stages all ran abandons nothing"
    );
}

/// StageGraphTest.submissionEdgeReleasesTheSuccessorBeforeTheProducersTimelineWorkRetires and
/// timelineCompletionEdgeWaitsForTheProducersRetirement
#[test]
fn a_completion_edge_waits_for_the_producers_work_and_a_submission_edge_does_not() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[], Act::Cpu), (&[], Act::Cpu)],
        &[(0, 1, Completion), (0, 2, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(
        h.ran(1),
        [0, 2],
        "the submission successor ran; the completion successor waits"
    );
    h.finish_lanes();
    h.pump();
    assert_eq!(h.ran(1), [0, 2, 1]);
    assert_eq!(
        h.ran_with(1, 1),
        Some((None, vec![])),
        "a completed predecessor needs no timeline wait"
    );
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
}

/// StageGraphHostStageTest.aDeferredStageReleasesItsSuccessorsOnlyWhenItsWorkCompletes
#[test]
fn a_host_completion_gates_its_completion_edges_and_otherwise_the_boundary() {
    let h = Harness::new(1);
    let (gated, unconsumed) = (Token::default(), Token::default());
    let graph = h.graph(
        &[
            (&[], Act::Host(gated.clone())),
            (&[], Act::Cpu),
            (&[], Act::Host(unconsumed.clone())),
        ],
        &[(0, 1, Completion)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0, 2]);
    gated.fire();
    h.pump();
    assert_eq!(h.ran(1), [0, 2, 1]);
    assert!(
        h.retired(1).is_empty(),
        "the unconsumed host completion is in the boundary"
    );
    unconsumed.fire();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
}

/// StageGraphHostStageTest.aSkippedStageStillJoinsTheTimelineOrderOfItsPredecessors
#[test]
fn a_cpu_stage_passes_its_predecessors_timeline_order_on() {
    let h = Harness::new(2);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[], Act::Cpu), (&[1], Act::Submit)],
        &[(0, 1, Submission), (1, 2, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran_with(1, 1), Some((None, vec![(0, 1)])));
    assert_eq!(
        h.ran_with(1, 2),
        Some((Some(1), vec![(0, 1)])),
        "the second stage still waits for the parse"
    );
}

/// StageGraphTest.failedSubmissionReleasesNoDescendantAndRetiresSubmittedWorkOnce and
/// stagesThatNeverSubmittedAreAbandonedInOrderBeforeTheBoundary
#[test]
fn a_failure_part_way_releases_no_descendant_and_retires_the_submitted_work_once() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[
            (&[0], Act::Submit),
            (&[0], Act::Fail),
            (&[0], Act::Submit),
            (&[0], Act::Submit),
        ],
        &[(0, 1, Submission), (1, 2, Submission), (2, 3, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0, 1]);
    assert_eq!(
        h.abandoned(1),
        [1, 2, 3],
        "the stages that never submitted are abandoned, in order: the one that failed, and those behind it"
    );
    assert!(
        h.retired(1).is_empty(),
        "the root's submitted work is still covered by the boundary"
    );
    h.finish_lanes();
    h.pump();
    let failed = QuantumOutcome::Failed {
        stage: StageId(1),
        error: StageError::Corrupt("a bad packet".into()),
    };
    assert_eq!(h.retired(1), [failed]);
    assert_eq!(graph.live(), 0);
}

/// StageGraphTest.stageErrorIsRecordedAndNeverEscapesIntoEuhedral
#[test]
fn a_panicking_stage_is_a_fatal_failure_and_the_quantum_still_retires() {
    let h = Harness::new(1);
    let graph = h.graph(&[(&[], Act::Panic), (&[], Act::Cpu)], &[(0, 1, Submission)]);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    let retired = h.retired(1);
    assert!(
        matches!(
            &retired[..],
            [QuantumOutcome::Failed {
                stage: StageId(0),
                error: StageError::Fatal(_)
            }]
        ),
        "{retired:?}"
    );
    assert_eq!(
        h.abandoned(1),
        [0, 1],
        "a stage that panicked never submitted: it is abandoned with its successor"
    );
}

/// StageGraphTest.failedBranchKeepsTheJoinUnreadyEvenWhenTheOtherBranchSucceedsLater
#[test]
fn a_failed_branch_keeps_the_join_from_running_when_the_other_branch_succeeds() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[
            (&[], Act::Cpu),
            (&[], Act::Fail),
            (&[], Act::Cpu),
            (&[], Act::Cpu),
        ],
        &[
            (0, 2, Submission),
            (0, 1, Submission),
            (1, 3, Submission),
            (2, 3, Submission),
        ],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert!(!h.ran(1).contains(&3), "the join never runs");
    // The failure stops the quantum: the failed stage, and the other branch, queued behind it and not yet run, are
    // abandoned (Java abandons every stage that never submitted).
    assert_eq!(h.abandoned(1), [1, 2, 3]);
    assert_eq!(h.retired(1).len(), 1);
}

/// Spins for `span` (test only: the library never waits).
fn spin_for(span: Duration) {
    let until = Instant::now() + span;
    while Instant::now() < until {}
}

/// Spins past the default retry backstop.
fn past_the_backstop() {
    spin_for(DEFAULT_RETRY_BACKSTOP + Duration::from_millis(1));
}

#[test]
fn a_retry_runs_the_stage_again_on_a_lanes_progress_and_never_fails_the_quantum() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[
            (&[0], Act::Submit),
            (&[0], Act::Retry(Arc::new(AtomicU32::new(2)))),
            (&[0], Act::Submit),
        ],
        &[(0, 1, Submission), (1, 2, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(
        h.ran(1),
        [0, 1],
        "the retried stage waits; its successor is not released"
    );
    assert!(h.abandoned(1).is_empty());
    // The root's work completes: the retry wakes, answers Retry once more, and waits for the
    // next progress.
    h.finish_lanes();
    h.pump();
    assert_eq!(h.ran(1), [0, 1, 1]);
    assert_eq!(h.runtime.retries.retries(), 2);
    assert_eq!(h.runtime.retries.progress(), 1);
    // No lane progresses now: the backstop runs it again (the busy resource could be outside
    // the pool).
    past_the_backstop();
    h.pump();
    assert_eq!(h.ran(1), [0, 1, 1, 1, 2]);
    assert_eq!(h.runtime.retries.backstops(), 1);
    h.finish_lanes();
    h.pump();
    assert_eq!(
        h.retired(1),
        [QuantumOutcome::Completed],
        "a retry is never a failure"
    );
    assert!(h.abandoned(1).is_empty());
    assert_eq!(graph.live(), 0);
}

#[test]
fn the_retry_backstop_setting_decides_when_a_retried_stage_runs_again() {
    // One retry, with the root's work never finishing, so only the backstop can wake the stage.
    let ran_after = |backstop: Duration, wait: Duration| {
        let h = Harness::with_backstop(1, backstop);
        let graph = h.graph(
            &[
                (&[0], Act::Submit),
                (&[0], Act::Retry(Arc::new(AtomicU32::new(1)))),
            ],
            &[(0, 1, Submission)],
        );
        let _ = graph.start(1, Vec::new(), Some(0));
        h.pump();
        assert_eq!(h.ran(1), [0, 1], "the retried stage waits");
        spin_for(wait);
        h.pump();
        (h.ran(1), h.runtime.retries.backstops())
    };
    // A short backstop fires well before the default of 20 ms.
    let (ran, backstops) = ran_after(Duration::from_millis(2), Duration::from_millis(4));
    assert_eq!(
        (ran, backstops),
        (vec![0, 1, 1], 1),
        "the configured backstop ran the stage again"
    );
    // A long one does not fire at the default's deadline: the setting is read, not the
    // constant.
    let (ran, backstops) = ran_after(
        Duration::from_millis(200),
        DEFAULT_RETRY_BACKSTOP + Duration::from_millis(5),
    );
    assert_eq!(
        (ran, backstops),
        (vec![0, 1], 0),
        "20 ms is not the backstop any more"
    );
}

/// Each retry prepares its stage's wake-up again and registers it; it fires once, by a lane's progress or by the
/// backstop, and `RetryCounts` say which, exactly. Nothing here depends on the clock (an hour away, or already past),
/// so it also runs under Miri.
#[test]
fn a_retry_wake_is_prepared_again_by_each_retry_and_fires_once_by_progress_or_by_the_backstop() {
    // Progress only: the backstop is an hour away.
    let h = Harness::with_backstop(1, Duration::from_secs(3600));
    let graph = h.graph(
        &[
            (&[], Act::Cpu),
            (&[], Act::Retry(Arc::new(AtomicU32::new(3)))),
        ],
        &[],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0, 1], "the retried stage waits");
    for round in 1..=3u64 {
        let counts = &h.runtime.retries;
        assert_eq!((counts.retries(), counts.progress()), (round, round - 1));
        h.hands[0].submit();
        h.finish_lanes();
        h.pump();
        assert_eq!(counts.progress(), round, "woken by the lane's progress");
    }
    let counts = &h.runtime.retries;
    assert_eq!(
        (counts.retries(), counts.progress(), counts.backstops()),
        (3, 3, 0)
    );
    assert_eq!(h.ran(1), [0, 1, 1, 1, 1]);
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);

    // Backstop only: it is already due, and no lane moves.
    let h = Harness::with_backstop(1, Duration::ZERO);
    let graph = h.graph(&[(&[], Act::Retry(Arc::new(AtomicU32::new(3))))], &[]);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    let counts = &h.runtime.retries;
    assert_eq!(
        (counts.retries(), counts.progress(), counts.backstops()),
        (3, 0, 3)
    );
    assert_eq!(h.ran(1), [0, 0, 0, 0]);
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
}

#[test]
fn a_kill_while_a_retry_waits_abandons_the_stage_and_retires_killed() {
    // Progress only: the backstop is an hour away, so the clock cannot wake the retry before the kill.
    let h = Harness::with_backstop(1, Duration::from_secs(3600));
    let graph = h.graph(
        &[
            (&[0], Act::Submit),
            (&[0], Act::Retry(Arc::new(AtomicU32::new(5)))),
            (&[0], Act::Submit),
        ],
        &[(0, 1, Submission), (1, 2, Submission)],
    );
    let kill = graph.core.kill.clone();
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0, 1]);
    kill.store(true, Ordering::Release);
    h.finish_lanes();
    h.pump();
    assert_eq!(h.ran(1), [0, 1], "a killed retry does not run again");
    assert_eq!(
        h.abandoned(1),
        [1, 2],
        "the retried stage never ran to its end: abandoned with the rest"
    );
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

/// StageGraphTest.cancellationStopsUnsentDescendantsButRetiresSubmittedWorkBeforeRecycling
#[test]
fn a_kill_stops_the_unrun_stages_but_retires_the_submitted_work() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[
            (&[0], Act::Submit),
            (&[0], Act::Submit),
            (&[0], Act::Submit),
        ],
        &[(0, 1, Submission), (1, 2, Submission)],
    );
    let kill = graph.core.kill.clone();
    let _ = graph.start(1, Vec::new(), Some(0));
    assert!(h.pump_once());
    kill.store(true, Ordering::Release);
    h.pump();
    assert_eq!(h.ran(1), [0]);
    assert_eq!(
        h.abandoned(1),
        [],
        "the root's marker is not reached: nothing it holds is let go under its work"
    );
    assert!(h.retired(1).is_empty());
    h.finish_lanes();
    h.pump();
    assert_eq!(h.abandoned(1), [1, 2], "abandoned once the work is reached");
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn a_quantum_killed_before_it_ran_abandons_every_stage_and_retires_killed() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[0], Act::Submit)],
        &[(0, 1, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    graph.kill_all_and_complete();
    h.pump();
    assert!(h.ran(1).is_empty());
    assert_eq!(h.abandoned(1), [0, 1]);
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
}

/// StageGraphTest.concurrentIncomingEdgesPublishTheJoinExactlyOnce
#[test]
#[allow(clippy::disallowed_methods)] // The test's own threads run frames, as lattice workers do.
fn concurrent_incoming_edges_publish_the_join_exactly_once() {
    let h = Arc::new(Harness::new(4));
    let branches = 32usize;
    let mut stages: Vec<(&[u16], Act)> = vec![(&[], Act::Cpu)];
    let lanes: &[u16] = &[0, 1, 2, 3];
    stages.extend((0..branches).map(|_| (lanes, Act::Submit)));
    stages.push((lanes, Act::Submit));
    let mut edges = Vec::new();
    for b in 1..=branches {
        edges.push((0, b, Submission));
        edges.push((b, branches + 1, Submission));
    }
    let graph = h.graph(&stages, &edges);
    let pull = Arc::new(Mutex::new(()));
    for round in 0..if cfg!(miri) { 2 } else { 20 } {
        let _ = graph.start(round, Vec::new(), Some(0));
        let threads: Vec<_> = (0..4)
            .map(|_| {
                let (h, pull) = (h.clone(), pull.clone());
                std::thread::spawn(move || {
                    loop {
                        let frame = {
                            let _one = lock(&pull);
                            h.next_frame()
                        };
                        let Some(frame) = frame else { return };
                        run_frame(frame);
                    }
                })
            })
            .collect();
        for thread in threads {
            thread.join().unwrap();
        }
        h.pump();
        assert_eq!(
            h.ran(round).iter().filter(|&&s| s == branches + 1).count(),
            1
        );
        assert_eq!(h.ran(round).len(), branches + 2);
        let (_, waits) = h.ran_with(round, branches + 1).unwrap();
        assert!(
            waits.len() <= 3,
            "the latest marker per other lane: {waits:?}"
        );
    }
    h.finish_lanes();
    h.pump();
    assert_eq!(graph.live(), 0);
}

/// A graph of two stages on two lanes: stage 0 on lane 1, stage 1 on lane 0.
fn crossed(h: &Harness, kind_out: Act) -> Arc<StageGraph<u64>> {
    h.graph(
        &[(&[1], Act::Submit), (&[0], kind_out)],
        &[(0, 1, Submission)],
    )
}

/// CrossGraphEdgesTest.aSecondGraphsFirstAccessorWaitsForTheFirstGraphsLastAccessor and
/// aGraphCannotRetireBeforeItsExternalArrivals
#[test]
fn a_later_quantums_stage_waits_for_the_earlier_quantums_stage_on_the_timeline() {
    let h = Harness::new(2);
    let graph = crossed(&h, Act::Submit);
    let a = graph.start(1, Vec::new(), Some(0)).unwrap();
    let edge = ExternalEdge {
        from: a.clone(),
        from_stage: StageId(1),
        to_stage: StageId(0),
        kind: Submission,
    };
    let _ = graph.start(2, vec![edge], Some(0)).unwrap();
    assert_eq!(
        h.queued(),
        1,
        "only the earlier quantum's root is published"
    );
    drop(a);
    h.pump();
    assert_eq!(h.ran(2), [0, 1]);
    let (_, waits) = h.ran_with(2, 0).unwrap();
    assert_eq!(
        waits,
        [(0, 1)],
        "the later root waits for the earlier quantum's stage 1 (lane 0, value 1)"
    );
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
}

/// The pin: a held QuantumRef keeps its quantum from retiring, and an external edge keeps it
/// until the later stage submitted, whose marker then joins the earlier quantum's boundary.
#[test]
fn an_earlier_quantum_retires_only_after_its_refs_are_dropped_and_the_later_stage_used_it() {
    let h = Harness::new(2);
    let graph = crossed(&h, Act::Submit);
    let a = graph.start(1, Vec::new(), Some(0)).unwrap();
    h.pump();
    h.finish_lanes();
    h.pump();
    assert!(h.retired(1).is_empty(), "its ref is held");
    // A later quantum whose root uses stage 1 of the first.
    let edge = ExternalEdge {
        from: a.clone(),
        from_stage: StageId(1),
        to_stage: StageId(0),
        kind: Submission,
    };
    drop(a);
    let b = graph.start(2, vec![edge], Some(0)).unwrap();
    drop(b);
    h.pump();
    assert_eq!(h.ran(2), [0, 1]);
    assert!(
        h.retired(1).is_empty(),
        "the later stage's work (lane 1) is in the earlier boundary"
    );
    h.hands[1].finish();
    h.pump();
    assert_eq!(
        h.retired(1),
        [QuantumOutcome::Completed],
        "the later stage's work reached: the earlier retires"
    );
    assert!(
        h.retired(2).is_empty(),
        "the later quantum's stage 1 (lane 0) is still running"
    );
    h.hands[0].finish();
    h.pump();
    assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn a_quantum_that_used_no_lane_at_quiesce_retires_on_the_lane_a_later_cover_added() {
    let h = Harness::controlled(2, usize::from);
    // The earlier quantum (home lane 0) runs one CPU stage; the later one (home lane 1) a stage on lane 1 that waits
    // for it, and submits after the earlier quantum quiesced.
    let earlier = h.graph(&[(&[], Act::Cpu)], &[]);
    let later = h.graph(&[(&[1], Act::Submit)], &[]);
    let a = earlier.start(1, Vec::new(), Some(0)).unwrap();
    let edge = ExternalEdge {
        from: a,
        from_stage: StageId(0),
        to_stage: StageId(0),
        kind: Submission,
    };
    let _ = later.start(2, vec![edge], Some(0)).unwrap();
    h.pump();
    assert_eq!(h.ran_with(2, 0).unwrap().0, Some(1));
    assert_eq!(
        h.hands[0].armed(),
        0,
        "nothing waits on the earlier quantum's unused home lane"
    );
    assert_eq!(h.hands[1].armed(), 2, "both retirements are on lane 1");
    assert!(h.retired(1).is_empty(), "held by the later stage's work");
    h.hands[1].finish();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
}

#[test]
fn the_boundary_covers_the_later_stage_that_used_the_quantum() {
    let h = Harness::new(2);
    // The earlier quantum submits on lane 0 only; the later one's root on lane 1.
    let earlier = h.graph(&[(&[0], Act::Submit)], &[]);
    let later = h.graph(&[(&[1], Act::Submit)], &[]);
    let a = earlier.start(1, Vec::new(), Some(0)).unwrap();
    let edge = ExternalEdge {
        from: a,
        from_stage: StageId(0),
        to_stage: StageId(0),
        kind: Submission,
    };
    let _ = later.start(2, vec![edge], Some(0)).unwrap();
    h.pump();
    h.hands[0].finish();
    h.pump();
    assert!(
        h.retired(1).is_empty(),
        "the later stage on lane 1 still reads the earlier results"
    );
    h.hands[1].finish();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
}

/// CrossGraphEdgesTest.aCancelledPredecessorThatNeverRanItsStagesReleasesThemAtQuiesce and
/// aFailedPredecessorStillReleasesItsBuffers
#[test]
fn an_edge_on_a_stage_that_never_runs_still_arrives_with_what_its_quantum_submitted() {
    let h = Harness::new(2);
    // The earlier quantum submits on lane 0, then fails; the later one's root runs on lane 1.
    let failing = h.graph(
        &[(&[0], Act::Submit), (&[0], Act::Fail)],
        &[(0, 1, Submission)],
    );
    let later = h.graph(&[(&[1], Act::Submit)], &[]);
    let a = failing.start(1, Vec::new(), Some(0)).unwrap();
    let edge = ExternalEdge {
        from: a,
        from_stage: StageId(1),
        to_stage: StageId(0),
        kind: Submission,
    };
    let _ = later.start(2, vec![edge], Some(0)).unwrap();
    h.pump();
    assert_eq!(h.ran(2), [0], "the later quantum still runs");
    assert_eq!(
        h.ran_with(2, 0).unwrap().1,
        [(0, 1)],
        "behind the earlier quantum's submitted work"
    );
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1).len(), 1);
    assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
    let graph = crossed(&h, Act::Submit);
    let survivor = crossed(&h, Act::Submit);

    // Killed before it ran anything: the edge arrives with nothing to wait for.
    let killed = graph.start(3, Vec::new(), Some(0)).unwrap();
    graph.kill_all_and_complete();
    let edge = ExternalEdge {
        from: killed,
        from_stage: StageId(1),
        to_stage: StageId(0),
        kind: Submission,
    };
    let _ = survivor.start(4, vec![edge], Some(0)).unwrap();
    h.pump();
    assert_eq!(h.ran(4), [0, 1], "the later quantum still runs");
    assert_eq!(
        h.ran_with(4, 0).unwrap().1,
        [],
        "nothing to wait for behind the killed quantum"
    );
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(3), [QuantumOutcome::Killed]);
    assert_eq!(h.retired(4), [QuantumOutcome::Completed]);
    assert_eq!((graph.live(), survivor.live()), (0, 0));
}

#[test]
fn an_external_completion_edge_waits_until_the_earlier_stages_work_completed() {
    let h = Harness::new(2);
    let graph = crossed(&h, Act::Submit);
    let a = graph.start(1, Vec::new(), Some(0)).unwrap();
    let edge = ExternalEdge {
        from: a,
        from_stage: StageId(1),
        to_stage: StageId(0),
        kind: Completion,
    };
    let _ = graph.start(2, vec![edge], Some(0)).unwrap();
    h.pump();
    assert!(
        h.ran(2).is_empty(),
        "lane 0 has not completed the earlier stage"
    );
    h.hands[0].finish();
    h.pump();
    assert_eq!(h.ran(2), [0, 1]);
    assert_eq!(
        h.ran_with(2, 0).unwrap().1,
        [],
        "completed work needs no timeline wait"
    );
    h.finish_lanes();
    h.pump();
    assert_eq!(graph.live(), 0);
}

#[test]
fn live_counts_the_quanta_started_and_not_retired() {
    let h = Harness::new(1);
    let graph = h.graph(&[(&[0], Act::Submit)], &[]);
    for q in 0..5 {
        let _ = graph.start(q, Vec::new(), Some(0));
    }
    assert_eq!(graph.live(), 5);
    h.pump();
    assert_eq!(graph.live(), 5, "every boundary is still ahead");
    h.finish_lanes();
    h.pump();
    assert_eq!(graph.live(), 0);
    assert!((0..5).all(|q| h.retired(q) == [QuantumOutcome::Completed]));
}

/// Runs frames from the harness's sink on `workers` threads until `stop` says so.
#[allow(clippy::disallowed_methods)] // The test's own threads run frames, as lattice workers do.
fn drive(h: &Arc<Harness>, workers: usize, stop: impl Fn() -> bool + Send + Sync + 'static) {
    let pull = Arc::new(Mutex::new(()));
    let stop = Arc::new(stop);
    let deadline = Instant::now() + Duration::from_secs(60);
    let threads: Vec<_> = (0..workers)
        .map(|_| {
            let (h, pull, stop) = (h.clone(), pull.clone(), stop.clone());
            std::thread::spawn(move || {
                while !stop() {
                    assert!(Instant::now() < deadline, "the workers did not finish");
                    let frame = {
                        let _one = lock(&pull);
                        h.next_frame()
                    };
                    match frame {
                        Some(frame) => run_frame(frame),
                        None => {
                            h.finish_lanes();
                            std::thread::yield_now();
                        }
                    }
                }
            })
        })
        .collect();
    for thread in threads {
        thread.join().unwrap();
    }
}

/// A graph over a typed pool: a stage reaches the lane it was given through its context, and a CPU stage has none.
#[test]
fn a_stage_reaches_its_lane_through_a_typed_pool() {
    type Seen = Arc<Mutex<Vec<(usize, Option<usize>)>>>;
    struct Submits(Seen);
    impl Stage<u64, HandLane> for Submits {
        fn run(&self, _: &u64, cx: &StageCx<'_, HandLane>) -> Result<Submitted, StageError> {
            let handle = cx.lane_handle();
            lock(&self.0).push((cx.stage.0, handle.map(|h| Arc::as_ptr(h) as usize)));
            Ok(match (cx.lane, handle) {
                (Some(lane), Some(hand)) => {
                    Submitted::marker(Marker::new(hand.id, lane, hand.submit()))
                }
                _ => Submitted::done(),
            })
        }
    }
    let hands: Vec<Arc<HandLane>> = (0..2).map(|_| Arc::new(HandLane::default())).collect();
    let pool = Arc::new(LanePool::typed(hands.clone()).unwrap());
    let mut spec = StageGraphSpec::new();
    let on_lane_one = spec.stage(StageSpec {
        name: "timeline",
        lanes: vec![LaneId(1)],
    });
    let cpu = spec.stage(StageSpec {
        name: "cpu",
        lanes: vec![],
    });
    spec.edge(on_lane_one, cpu, Submission).unwrap();
    let seen = Arc::new(Mutex::new(Vec::new()));
    let retired = Arc::new(Mutex::new(Vec::new()));
    let log = retired.clone();
    let graph = StageGraph::new_unattached(
        spec,
        vec![
            Arc::new(Submits(seen.clone())) as Arc<dyn Stage<u64, HandLane>>,
            Arc::new(Submits(seen.clone())),
        ],
        GraphRuntime {
            lanes: pool,
            clock: Clock::wall(),
            retries: Arc::default(),
            retry_backstop: DEFAULT_RETRY_BACKSTOP,
        },
        move |q, outcome| lock(&log).push((q, outcome)),
    )
    .unwrap();
    let _ = graph.start(1, Vec::new(), Some(0));
    let source = graph.source().expect("an unattached graph has a source");
    let delivered = Arc::new(Collect::default());
    source.clone().add_downstream(delivered.clone());
    let pump = || loop {
        let mut frame = lock(&delivered.0).pop_front();
        if frame.is_none() {
            source.pull(&mut |f| frame = Some(f), &mut |_| false, 1);
        }
        if frame.is_none() {
            source.request(1);
            frame = lock(&delivered.0).pop_front();
        }
        match frame {
            Some(frame) => run_frame(frame),
            None => return,
        }
    };
    pump();
    assert_eq!(
        *lock(&seen),
        [(0, Some(Arc::as_ptr(&hands[1]) as usize)), (1, None)],
        "the stage got lane 1's own handle; the CPU stage none"
    );
    assert!(
        lock(&retired).is_empty(),
        "lane 1 has not completed its work"
    );
    hands[1].finish();
    pump();
    assert_eq!(*lock(&retired), [(1, QuantumOutcome::Completed)]);
}

/// A root continues the lane its quantum's hash picks, and its chain follows.
#[test]
fn a_root_continues_the_lane_its_quantums_hash_picks() {
    let h = Harness::new(2);
    let graph = h.graph(
        &[(&[0, 1], Act::Submit), (&[0, 1], Act::Submit)],
        &[(0, 1, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    let _ = graph.start(2, Vec::new(), Some(u64::MAX));
    h.pump();
    h.finish_lanes();
    h.pump();
    let lane = |q, s| h.ran_with(q, s).unwrap().0.unwrap();
    assert_eq!(lane(1, 0), 0, "hash 0 picks the first lane");
    assert_eq!(lane(1, 1), 0, "its chain continues the root's lane");
    assert_eq!(lane(2, 0), 1, "the top hash picks the last");
    assert_eq!(lane(2, 1), 1);
}

/// Java `AbstractQuantum.failure.compareAndSet(null, cause)`: the first cause stands.
#[test]
fn the_first_failure_wins_among_8_failing_stages() {
    let h = Arc::new(Harness::new(1));
    let stages: Vec<(&[u16], Act)> = (0..8).map(|_| (&[][..], Act::Fail)).collect();
    let graph = h.graph(&stages, &[]);
    for q in 0..if cfg!(miri) { 3 } else { 50 } {
        let _ = graph.start(q, Vec::new(), Some(0));
        let g = graph.clone();
        drive(&h, 4, move || g.live() == 0);
        let retired = h.retired(q);
        assert!(
            matches!(
                &retired[..],
                [QuantumOutcome::Failed {
                    error: StageError::Corrupt(_),
                    ..
                }]
            ),
            "one outcome, the first failure: {retired:?}"
        );
    }
}

/// A failure then a kill (and a kill then a failure) keep the first cause.
#[test]
fn a_kill_after_a_failure_keeps_the_failure_and_a_failure_after_a_kill_keeps_the_kill() {
    let h = Harness::new(1);
    let graph = h.graph(&[(&[], Act::Fail), (&[], Act::Cpu)], &[(0, 1, Submission)]);
    let kill = graph.core.kill.clone();
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump_once();
    kill.store(true, Ordering::Release);
    h.pump();
    assert!(matches!(
        &h.retired(1)[..],
        [QuantumOutcome::Failed {
            stage: StageId(0),
            ..
        }]
    ));
    let run = h.graph(&[(&[], Act::Cpu), (&[], Act::Fail)], &[(0, 1, Submission)]);
    let kill = run.core.kill.clone();
    let _ = run.start(2, Vec::new(), Some(0));
    kill.store(true, Ordering::Release);
    h.pump();
    assert_eq!(h.retired(2), [QuantumOutcome::Killed]);
}

/// A diamond whose branches run on other lanes, on 8 workers: the join always sees both branches' markers.
#[test]
fn a_diamond_on_8_workers_runs_the_join_with_every_input() {
    let h = Arc::new(Harness::new(4));
    let graph = h.graph(
        &[
            (&[0], Act::Submit),
            (&[1], Act::Submit),
            (&[2], Act::Submit),
            (&[3], Act::Submit),
        ],
        &[
            (0, 1, Submission),
            (0, 2, Submission),
            (1, 3, Submission),
            (2, 3, Submission),
        ],
    );
    let total = if cfg!(miri) { 6 } else { 300 };
    for q in 0..total {
        let _ = graph.start(q, Vec::new(), Some(0));
    }
    let g = graph.clone();
    drive(&h, 8, move || g.live() == 0);
    let events = h.events();
    for q in 0..total {
        let mut joins = events.iter().filter_map(|e| match e {
            Event::Ran {
                q: eq,
                stage: 3,
                waits,
                ..
            } if *eq == q => Some(waits.clone()),
            _ => None,
        });
        let mut waits = joins.next().expect("the join ran");
        assert!(joins.next().is_none(), "the join ran once");
        waits.sort_unstable();
        assert_eq!(
            waits.iter().map(|w| w.0).collect::<Vec<_>>(),
            [1, 2],
            "the join waits for both branches: {waits:?}"
        );
        assert_eq!(h.retired(q), [QuantumOutcome::Completed]);
    }
}

/// Java `StageFrame.externals`: an edge registered before the stage submitted, one registered while another waits,
/// and one registered after, each arrive once with the stage's marker.
#[test]
fn subscriptions_before_during_and_after_publication_each_arrive_once() {
    let h = Harness::new(2);
    let graph = crossed(&h, Act::Submit);
    let edge = |from: &QuantumRef| ExternalEdge {
        from: from.clone(),
        from_stage: StageId(1),
        to_stage: StageId(0),
        kind: Submission,
    };
    let a = graph.start(1, Vec::new(), Some(0)).unwrap();
    let _ = graph.start(2, vec![edge(&a)], Some(0)).unwrap();
    assert!(h.pump_once(), "the earlier quantum's root");
    let _ = graph.start(3, vec![edge(&a)], Some(0)).unwrap();
    assert!(
        h.pump_once(),
        "the earlier quantum's stage 1 seals its stack"
    );
    let _ = graph.start(4, vec![edge(&a)], Some(0)).unwrap();
    drop(a);
    h.pump();
    for q in 2..=4 {
        assert_eq!(h.ran(q), [0, 1], "quantum {q}");
        assert_eq!(h.ran_with(q, 0).unwrap().1, [(0, 1)], "quantum {q}");
    }
    h.finish_lanes();
    h.pump();
    for q in 1..=4 {
        assert_eq!(h.retired(q), [QuantumOutcome::Completed], "quantum {q}");
    }
    assert_eq!(graph.live(), 0);
}

/// Java `CrossGraphEdgesTest`: pins are released once, whether the stage that used the quantum ran or was swept.
#[test]
fn external_pins_are_released_once_whether_the_stage_runs_or_is_swept() {
    let h = Harness::new(2);
    let graph = crossed(&h, Act::Submit);
    let a = graph.start(1, Vec::new(), Some(0)).unwrap();
    let edge = |from: &QuantumRef| ExternalEdge {
        from: from.clone(),
        from_stage: StageId(1),
        to_stage: StageId(0),
        kind: Submission,
    };
    let _ = graph.start(2, vec![edge(&a)], Some(0)).unwrap();
    h.pump();
    h.finish_lanes();
    h.pump();
    let _ = graph.start(3, vec![edge(&a)], Some(0)).unwrap();
    graph.kill_all_and_complete();
    drop(a);
    h.pump();
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
    assert_eq!(h.retired(3), [QuantumOutcome::Killed]);
    assert_eq!(h.abandoned(3), [0, 1]);
    assert_eq!(graph.live(), 0);
}

/// Java `CrossGraphEdgesTest.aCancelledGraphBetweenTwoOthersPassesTheEarlierOnesOrderOn`: a quantum killed before
/// its stage ran passes on the order of what its external edge named.
#[test]
fn a_cancelled_quantum_between_two_others_passes_the_earlier_ones_order_on() {
    let h = Harness::new(2);
    let first = h.graph(&[(&[0], Act::Submit)], &[]);
    let middle = h.graph(&[(&[1], Act::Submit)], &[]);
    let last = h.graph(&[(&[1], Act::Submit)], &[]);
    let a = first.start(1, Vec::new(), Some(0)).unwrap();
    let edge = |from: QuantumRef| ExternalEdge {
        from,
        from_stage: StageId(0),
        to_stage: StageId(0),
        kind: Submission,
    };
    let b = middle.start(2, vec![edge(a)], Some(0)).unwrap();
    middle.kill_all_and_complete();
    let _ = last.start(3, vec![edge(b)], Some(0)).unwrap();
    h.pump();
    assert!(h.ran(2).is_empty(), "the middle quantum was killed");
    assert_eq!(
        h.ran_with(3, 0).unwrap().1,
        [(0, 1)],
        "the last follows the first through the middle"
    );
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(2), [QuantumOutcome::Killed]);
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(h.retired(3), [QuantumOutcome::Completed]);
}

/// An external edge from a stage that a kill swept arrives with every marker its quantum submitted, not only the
/// upstream frontier: the first stage submits on lane 0, the second is held at its gate until the kill.
#[test]
fn an_edge_from_a_killed_stage_arrives_with_every_marker_its_quantum_submitted() {
    let h = Harness::new(2);
    let held = gates();
    let up = h.gated_graph(
        &[(&[0], Act::Submit), (&[0], Act::Cpu)],
        &[(0, 1, Submission)],
        &[GateAct::Pass, GateAct::Hold(held.clone())],
    );
    let down = h.graph(&[(&[1], Act::Cpu)], &[]);
    let a = up.start(1, Vec::new(), Some(0)).unwrap();
    h.pump();
    assert_eq!(h.ran(1), [0], "the held stage has not run");
    let edge = ExternalEdge {
        from: a.clone(),
        from_stage: StageId(1),
        to_stage: StageId(0),
        kind: Submission,
    };
    let _ = down.start(2, vec![edge], Some(0)).unwrap();
    up.kill_all_and_complete();
    drop(lock(&held).pop().expect("a gate was taken"));
    h.pump();
    assert_eq!(h.ran(1), [0], "the killed stage never ran");
    drop(a);
    h.finish_lanes();
    h.pump();
    assert_eq!(
        h.ran_with(2, 0).unwrap().1,
        [(0, 1)],
        "the edge carries the marker the killed quantum submitted on lane 0"
    );
    assert_eq!(h.abandoned(1), [1]);
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
    assert_eq!(down.live(), 0);
}

/// Java `StageGraphHostStageTest.aFailedQuantumStillWaitsForADeferredStageAndNeverPublishesPastIt`.
#[test]
fn a_failed_quantum_still_waits_for_a_host_completion_and_publishes_nothing_past_it() {
    let h = Harness::new(1);
    let token = Token::default();
    let graph = h.graph(
        &[
            (&[], Act::Host(token.clone())),
            (&[], Act::Fail),
            (&[], Act::Cpu),
        ],
        &[(0, 1, Submission), (1, 2, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0, 1], "nothing runs past the failure");
    assert!(
        h.retired(1).is_empty(),
        "the host completion holds the retirement back"
    );
    assert_eq!(h.abandoned(1), [], "the quantum has not quiesced");
    token.fire();
    h.pump();
    assert_eq!(h.abandoned(1), [1, 2]);
    assert!(matches!(
        &h.retired(1)[..],
        [QuantumOutcome::Failed {
            stage: StageId(1),
            ..
        }]
    ));
    assert_eq!(graph.live(), 0);
}

/// The hooks a quantum ran, as (stage, committed), in order.
pub(super) fn hooks(h: &Harness, q: u64) -> Vec<(usize, bool)> {
    h.events()
        .into_iter()
        .filter_map(|e| match e {
            Event::Hook {
                q: eq,
                stage,
                committed,
            } if eq == q => Some((stage, committed)),
            _ => None,
        })
        .collect()
}

/// Java `quiesce`: every other lane the quantum used joins the home lane on the timeline, and one retirement is armed
/// on the home lane, which ends the quantum.
#[test]
fn a_quantum_joins_its_lanes_to_the_home_lane_and_retires_on_one_retirement() {
    let h = Harness::controlled(2, |s| s.saturating_sub(1));
    // Stage 0 continues the home lane (0); stage 1 is the other branch, on lane 1.
    let graph = h.graph(
        &[
            (&[0, 1], Act::Submit),
            (&[0, 1], Act::Submit),
            (&[0, 1], Act::Submit),
        ],
        &[(0, 1, Submission), (0, 2, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    let lanes = [h.ran_with(1, 1).unwrap().0, h.ran_with(1, 2).unwrap().0];
    assert_ne!(lanes[0], lanes[1], "the branches used both lanes");
    let [home, other] = [&h.hands[0], &h.hands[1]];
    assert_eq!(home.armed(), 1, "one retirement, armed on the home lane");
    assert_eq!(other.armed(), 0, "none on the other lane");
    let awaited = lock(&home.awaits).clone();
    assert_eq!(
        awaited.len(),
        1,
        "the home lane awaited the other lane once"
    );
    assert_eq!((awaited[0].queue, awaited[0].lane), (other.id, LaneId(1)));
    assert_eq!(awaited[0].value, other.submitted.load(Ordering::Acquire));
    assert!(h.retired(1).is_empty(), "the retirement has not arrived");
    assert_eq!(
        hooks(&h, 1),
        [],
        "no hook runs before the timeline work ended"
    );
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(
        hooks(&h, 1),
        [(0, true), (1, true), (2, true)],
        "each stage that ran, in stage order, committed"
    );
    let events = h.events();
    let hook = events.iter().position(|e| matches!(e, Event::Hook { .. }));
    let retired = events
        .iter()
        .position(|e| matches!(e, Event::Retired { .. }));
    assert!(
        hook < retired,
        "the hooks run before the quantum is handed on"
    );
    assert_eq!(graph.live(), 0);
}

#[test]
fn a_timeline_failure_on_the_retirement_fails_the_quantum_and_its_hooks_are_not_committed() {
    let h = Harness::controlled(1, usize::from);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[0], Act::Submit)],
        &[(0, 1, Submission)],
    );
    h.hands[0].status.store(7, Ordering::Release);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert!(h.retired(1).is_empty());
    h.finish_lanes();
    h.pump();
    // The failure is the timeline's: it names no stage (Java `retire(ticket)` fails the quantum without one).
    assert_eq!(
        h.retired(1),
        [QuantumOutcome::TimelineFailed {
            cause: "timeline status 7".into()
        }]
    );
    assert_eq!(hooks(&h, 1), [(0, false), (1, false)]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn a_hook_runs_for_each_stage_that_was_attempted_and_for_no_other() {
    let h = Harness::controlled(1, usize::from);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[0], Act::Fail), (&[0], Act::Submit)],
        &[(0, 1, Submission), (1, 2, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    h.finish_lanes();
    h.pump();
    assert_eq!(
        hooks(&h, 1),
        [(0, false), (1, false)],
        "the failed stage was attempted; the one behind it never ran; nothing is committed"
    );
    assert_eq!(h.abandoned(1), [1, 2]);
}

#[test]
fn a_quantum_that_ran_nothing_on_a_lane_arms_no_retirement() {
    let h = Harness::controlled(1, usize::from);
    let graph = h.graph(&[(&[], Act::Cpu)], &[]);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.hands[0].armed(), 0);
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(hooks(&h, 1), [(0, true)]);
}

#[test]
fn a_refused_retirement_falls_back_to_waiting_for_each_lanes_marker() {
    let h = Harness::controlled(1, usize::from);
    let graph = h.graph(&[(&[0], Act::Submit)], &[]);
    h.hands[0].refuse.store(true, Ordering::Release);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.hands[0].armed(), 0, "the arming was refused");
    assert!(
        h.retired(1).is_empty(),
        "the lane's marker has not completed"
    );
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(hooks(&h, 1), [(0, true)]);
}

/// Java `RetiredEdge`: a completion edge arms a retirement on the lane of the stage's work, and its successor runs
/// only once that retirement arrived.
#[test]
fn a_completion_edge_waits_for_a_retirement_armed_on_the_producers_lane() {
    let h = Harness::controlled(1, usize::from);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[0], Act::Submit)],
        &[(0, 1, Completion)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0], "the successor waits for the retirement");
    assert_eq!(h.hands[0].armed(), 1, "armed on the producer's lane");
    h.finish_lanes();
    h.pump();
    assert_eq!(h.ran(1), [0, 1]);
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
}

#[test]
fn a_timeline_failure_on_a_completion_edge_fails_the_quantum_and_releases_no_successor() {
    let h = Harness::controlled(1, usize::from);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[0], Act::Submit)],
        &[(0, 1, Completion)],
    );
    h.hands[0].status.store(3, Ordering::Release);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    h.finish_lanes();
    h.pump();
    h.finish_lanes();
    h.pump();
    assert_eq!(h.ran(1), [0], "the successor never ran");
    assert!(
        matches!(&h.retired(1)[..], [QuantumOutcome::TimelineFailed { cause }] if !cause.is_empty()),
        "{:?}",
        h.retired(1)
    );
    assert_eq!(graph.live(), 0);
}

/// The gates a test took, in the order the stages asked.
fn gates() -> Arc<Mutex<Vec<Gate>>> {
    Arc::default()
}

fn gated(h: &Harness, q: u64) -> Vec<usize> {
    h.events()
        .into_iter()
        .filter_map(|e| match e {
            Event::Gated { q: eq, stage } if eq == q => Some(stage),
            _ => None,
        })
        .collect()
}

/// Java `passGate`/`releaseGate`: a stage whose gate holds it is published when the gate is released, from any thread,
/// and not before; the held stage keeps the quantum live.
#[test]
fn a_stage_held_at_its_gate_runs_when_the_gate_is_released_from_another_thread() {
    let h = Harness::new(1);
    let held = gates();
    let graph = h.gated_graph(
        &[(&[], Act::Cpu), (&[], Act::Cpu), (&[], Act::Cpu)],
        &[(0, 1, Submission), (1, 2, Submission)],
        &[GateAct::Pass, GateAct::Hold(held.clone()), GateAct::Pass],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0], "the held stage does not run");
    assert_eq!(
        gated(&h, 1),
        [0, 1],
        "every stage is asked once, in its turn"
    );
    assert_eq!(graph.live(), 1, "the held stage keeps the quantum live");
    assert!(h.retired(1).is_empty());
    let gate = lock(&held).pop().expect("a gate was taken");
    std::thread::spawn(move || gate.release()).join().unwrap();
    h.pump();
    assert_eq!(
        h.ran(1),
        [0, 1, 2],
        "released: the stage and its successor ran"
    );
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
}

/// A quantum with several held stages: they are released from several threads at once; the join behind them runs
/// exactly once, after all.
#[test]
fn gates_released_from_four_threads_at_once_publish_each_stage_and_the_join_once() {
    let h = Harness::new(1);
    let held = gates();
    let hold = || GateAct::Hold(held.clone());
    let graph = h.gated_graph(
        &[
            (&[], Act::Cpu),
            (&[], Act::Cpu),
            (&[], Act::Cpu),
            (&[], Act::Cpu),
            (&[], Act::Cpu),
            (&[], Act::Cpu),
        ],
        &[
            (0, 1, Submission),
            (0, 2, Submission),
            (0, 3, Submission),
            (0, 4, Submission),
            (1, 5, Submission),
            (2, 5, Submission),
            (3, 5, Submission),
            (4, 5, Submission),
        ],
        &[GateAct::Pass, hold(), hold(), hold(), hold(), GateAct::Pass],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    let taken: Vec<Gate> = lock(&held).drain(..).collect();
    assert_eq!(taken.len(), 4);
    let released = Arc::new(Barrier::new(taken.len()));
    let threads: Vec<_> = taken
        .into_iter()
        .map(|gate| {
            let released = released.clone();
            std::thread::spawn(move || {
                released.wait();
                gate.release();
            })
        })
        .collect();
    for thread in threads {
        thread.join().unwrap();
    }
    h.pump();
    let mut ran = h.ran(1);
    ran.sort_unstable();
    assert_eq!(
        ran,
        [0, 1, 2, 3, 4, 5],
        "each stage ran once, the join once"
    );
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
}

/// A gate that cannot be released because what the stage waits for failed: the quantum fails, the count is dropped,
/// and the stage and what is behind it are abandoned.
#[test]
fn a_gate_that_fails_fails_the_quantum_and_drops_the_count() {
    let h = Harness::new(1);
    let held = gates();
    let graph = h.gated_graph(
        &[(&[], Act::Cpu), (&[], Act::Cpu), (&[], Act::Cpu)],
        &[(0, 1, Submission), (1, 2, Submission)],
        &[GateAct::Pass, GateAct::Hold(held.clone())],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    let gate = lock(&held).pop().unwrap();
    gate.fail(StageError::Corrupt("the artifact would not read".into()));
    h.pump();
    assert_eq!(h.ran(1), [0], "the held stage never ran");
    assert!(matches!(
        &h.retired(1)[..],
        [QuantumOutcome::Failed { stage: StageId(1), error }] if *error == StageError::Corrupt("the artifact would not read".into())
    ));
    assert_eq!(h.abandoned(1), [1, 2]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn a_gate_that_panics_fails_the_quantum_and_the_stage_never_runs() {
    let h = Harness::new(1);
    let graph = h.gated_graph(
        &[(&[], Act::Cpu), (&[], Act::Cpu)],
        &[(0, 1, Submission)],
        &[GateAct::Pass, GateAct::Panic],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0]);
    assert!(matches!(
        &h.retired(1)[..],
        [QuantumOutcome::Failed {
            stage: StageId(1),
            ..
        }]
    ));
    assert_eq!(graph.live(), 0);
}

/// A stage that answers `false` without taking a gate, or drops the gate it took, would keep the quantum live for ever:
/// the quantum fails instead.
#[test]
fn a_stage_held_with_no_gate_to_release_fails_the_quantum_instead_of_hanging_it() {
    for act in [GateAct::HoldNothing, GateAct::DropIt] {
        let h = Harness::new(1);
        let graph = h.gated_graph(
            &[(&[], Act::Cpu), (&[], Act::Cpu)],
            &[(0, 1, Submission)],
            &[GateAct::Pass, act],
        );
        let _ = graph.start(1, Vec::new(), Some(0));
        h.pump();
        assert_eq!(h.ran(1), [0]);
        assert!(
            matches!(
                &h.retired(1)[..],
                [QuantumOutcome::Failed {
                    stage: StageId(1),
                    ..
                }]
            ),
            "{:?}",
            h.retired(1)
        );
        assert_eq!(graph.live(), 0);
    }
}

/// A gate released after the quantum was killed publishes the stage all the same: it ends without running, and the
/// quantum retires.
#[test]
fn a_gate_released_after_a_kill_ends_the_stage_without_running_it() {
    let h = Harness::new(1);
    let held = gates();
    let graph = h.gated_graph(
        &[(&[], Act::Cpu), (&[], Act::Cpu)],
        &[(0, 1, Submission)],
        &[GateAct::Pass, GateAct::Hold(held.clone())],
    );
    let kill = graph.core.kill.clone();
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    kill.store(true, Ordering::Release);
    lock(&held).pop().unwrap().release();
    h.pump();
    assert_eq!(h.ran(1), [0]);
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

/// Java `abandoned(home)`: the stages that never submitted are abandoned after the quantum's other lanes joined the
/// home lane, and before the retirement is armed on it, so what the hook submits to home is ordered after the quantum\'s
/// timeline work and covered by its retirement.
#[test]
fn a_stage_is_abandoned_after_the_lanes_joined_home_and_before_the_retirement_is_armed() {
    let h = Harness::controlled(2, usize::from);
    // 0 (home lane) -> 1 (the other lane, submits) and 0 -> 2 (home lane, fails: it never submits); 1 is queued
    // first and runs first.
    let graph = h.graph(
        &[
            (&[0, 1], Act::Submit),
            (&[0, 1], Act::Submit),
            (&[0], Act::Fail),
        ],
        &[(0, 2, Submission), (0, 1, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    let at: Vec<(usize, usize, u32)> = h
        .events()
        .into_iter()
        .filter_map(|e| match e {
            Event::AbandonedAt {
                stage,
                awaited,
                armed,
                ..
            } => Some((stage, awaited, armed)),
            _ => None,
        })
        .collect();
    assert_eq!(
        at,
        [(2, 1, 0)],
        "the failed stage was abandoned once, after the join (one await on home) and before the retirement"
    );
    assert_eq!(h.hands[0].armed(), 1, "and the retirement was armed after");
    h.finish_lanes();
    h.pump();
    assert!(matches!(
        &h.retired(1)[..],
        [QuantumOutcome::Failed {
            stage: StageId(2),
            ..
        }]
    ));
}

/// Each stage that never submitted is abandoned exactly once, in stage order, however it ended: killed before it ran,
/// failed, behind a failure.
#[test]
fn every_stage_that_never_submitted_is_abandoned_once_in_stage_order() {
    let h = Harness::controlled(1, usize::from);
    let graph = h.graph(
        &[
            (&[0], Act::Submit),
            (&[0], Act::Fail),
            (&[0], Act::Submit),
            (&[], Act::Cpu),
        ],
        &[(0, 1, Submission), (1, 2, Submission), (1, 3, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    h.finish_lanes();
    h.pump();
    assert_eq!(h.abandoned(1), [1, 2, 3]);
}

/// A stage whose `pass_gate` is a closure; it runs as a CPU stage and logs `Ran`.
struct GateFn<F: Fn(GateRef<'_>) -> bool + Send + Sync>(Log, F);

impl<F: Fn(GateRef<'_>) -> bool + Send + Sync> Stage<u64> for GateFn<F> {
    fn run(&self, q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        lock(&self.0).push(Event::Ran {
            q: *q,
            stage: cx.stage.0,
            lane: None,
            waits: Vec::new(),
        });
        Ok(Submitted::done())
    }

    fn pass_gate(&self, _q: &u64, gate: GateRef<'_>) -> bool {
        (self.1)(gate)
    }
}

fn one_stage_graph(h: &Harness, stage: Arc<dyn Stage<u64>>) -> Arc<StageGraph<u64>> {
    let mut spec = h.spec();
    spec.stage(StageSpec {
        name: "g",
        lanes: vec![],
    });
    let log = h.log.clone();
    h.unattached(spec, vec![stage], h.runtime.clone(), move |q, outcome| {
        lock(&log).push(Event::Retired { q, outcome });
    })
    .unwrap()
}

/// A stage's own state that notes, as it drops, how many strong references the lane pool has.
struct PoolWatch {
    pool: Weak<LanePool>,
    seen: Arc<AtomicUsize>,
}

const UNSEEN: usize = usize::MAX;

impl Drop for PoolWatch {
    fn drop(&mut self) {
        self.seen.store(self.pool.strong_count(), Ordering::Relaxed);
    }
}

/// A CPU stage that carries a [`PoolWatch`] and, if told to, answers `Retry` once.
struct Watched {
    _watch: PoolWatch,
    retry: AtomicBool,
}

impl Stage<u64> for Watched {
    fn run(&self, _q: &u64, _cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        if self.retry.swap(false, Ordering::AcqRel) {
            return Err(StageError::Retry);
        }
        Ok(Submitted::done())
    }
}

/// A graph of one watched stage, the pool's strong count without the graph, and where the watch writes.
fn watched_graph(h: &Harness, retry: bool) -> (Arc<StageGraph<u64>>, usize, Arc<AtomicUsize>) {
    let owner_only = Arc::strong_count(&h.runtime.lanes);
    let seen = Arc::new(AtomicUsize::new(UNSEEN));
    let stage = Arc::new(Watched {
        _watch: PoolWatch {
            pool: Arc::downgrade(&h.runtime.lanes),
            seen: seen.clone(),
        },
        retry: AtomicBool::new(retry),
    });
    (one_stage_graph(h, stage), owner_only, seen)
}

/// The graph handle's drop (no quantum in flight) lets go of the lanes before its stage's state drops.
#[test]
fn a_dropped_graph_holds_no_lane_once_its_stage_state_drops() {
    let h = Harness::new(1);
    let (graph, owner_only, seen) = watched_graph(&h, false);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(seen.load(Ordering::Relaxed), UNSEEN, "the graph is alive");
    drop(graph);
    assert_eq!(seen.load(Ordering::Relaxed), owner_only);
}

/// The last run to drop, on a thread that runs frames, lets go of the lanes before the stage's state drops.
#[test]
#[allow(clippy::disallowed_methods)] // The test's own thread runs frames, as a lattice worker does.
fn the_last_run_dropping_on_a_worker_holds_no_lane_once_the_stage_state_drops() {
    let h = Harness::new(1);
    let (graph, owner_only, seen) = watched_graph(&h, false);
    let _ = graph.start(1, Vec::new(), Some(0));
    // The handle goes first: the quantum's frames hold the graph.
    drop(graph);
    assert_eq!(
        seen.load(Ordering::Relaxed),
        UNSEEN,
        "a quantum is in flight"
    );
    std::thread::scope(|scope| {
        scope.spawn(|| h.pump());
    });
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    let dropped_with = seen.load(Ordering::Relaxed);
    assert_ne!(dropped_with, UNSEEN, "the last run was dropped");
    assert_eq!(dropped_with, owner_only);
}

/// A run whose retry wake is armed when the graph handle drops lets go of the lanes, its wake's included, before the
/// stage's state drops.
#[test]
fn a_run_with_a_retry_wake_armed_holds_no_lane_once_the_stage_state_drops() {
    // A backstop of zero: the armed wake is due the first time it is polled.
    let h = Harness::with_backstop(1, Duration::ZERO);
    let (graph, owner_only, seen) = watched_graph(&h, true);
    let _ = graph.start(1, Vec::new(), Some(0));
    assert!(h.pump_once(), "the stage ran and answered Retry");
    assert_eq!(h.runtime.retries.retries(), 1);
    drop(graph);
    assert_eq!(
        seen.load(Ordering::Relaxed),
        UNSEEN,
        "the wake holds the run"
    );
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(seen.load(Ordering::Relaxed), owner_only);
}

/// A `pass_gate` that panics after it took (and kept) a gate fails the quantum all the same.
#[test]
fn a_pass_gate_that_panics_after_taking_a_gate_fails_the_quantum() {
    let h = Harness::new(1);
    let kept: Arc<Mutex<Vec<Gate>>> = Arc::default();
    let k = kept.clone();
    let stage = Arc::new(GateFn(h.log.clone(), move |gate: GateRef<'_>| {
        lock(&k).push(gate.hold());
        panic!("the gate broke after it was taken")
    }));
    let graph = one_stage_graph(&h, stage);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    lock(&kept).pop().unwrap().release();
    h.pump();
    assert!(
        matches!(&h.retired(1)[..], [QuantumOutcome::Failed { .. }]),
        "retired {:?}, ran {:?}",
        h.retired(1),
        h.ran(1)
    );
    assert_eq!(graph.live(), 0);
}

/// A run retires on a lane it used: a short quantum on lane 1 whose run's home lane is 0 retires while lane 0 still
/// holds an unrelated quantum's work.
#[test]
fn a_quantum_retires_on_a_lane_it_used_not_behind_work_on_its_home_lane() {
    let h = Harness::controlled(2, |_| 0);
    let short = h.graph(&[(&[1], Act::Submit)], &[]);
    let long = h.graph(&[(&[0], Act::Submit)], &[]);
    // The runs are made as they start: the short one takes home lane 0, the long one lane 1.
    let _ = short.start(1, Vec::new(), Some(0));
    let _ = long.start(2, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran_with(1, 0).unwrap().0, Some(1));
    assert_eq!(h.ran_with(2, 0).unwrap().0, Some(0));
    let [a, b] = [&h.hands[0], &h.hands[1]];
    assert_eq!(
        (a.armed(), b.armed()),
        (1, 1),
        "each quantum's retirement is armed on the lane it used"
    );
    assert!(lock(&a.awaits).is_empty() && lock(&b.awaits).is_empty());
    // Lane 0 stays held by the long quantum's work; lane 1 finishes.
    b.finish();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert!(h.retired(2).is_empty(), "the long quantum is still held");
    a.finish();
    h.pump();
    assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
}

/// A quantum that used two lanes, neither its home lane, retires on the lowest of them after joining the other, and
/// only once the retirement arrives.
#[test]
fn a_quantum_that_used_two_lanes_retires_after_joining_both() {
    let h = Harness::controlled(3, usize::from);
    let graph = h.graph(&[(&[1], Act::Submit), (&[2], Act::Submit)], &[]);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    let [home, first, second] = [&h.hands[0], &h.hands[1], &h.hands[2]];
    assert_eq!((home.armed(), first.armed(), second.armed()), (0, 1, 0));
    let awaited = lock(&first.awaits).clone();
    assert_eq!(awaited.len(), 1, "the retire lane joined the other lane");
    assert_eq!((awaited[0].queue, awaited[0].value), (second.id, 1));
    assert!(lock(&home.awaits).is_empty());
    assert!(h.retired(1).is_empty());
    first.finish();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
}

/// A stage that names a lane failed beside work on another lane: its `abandoned` hook may enqueue on home, so the
/// retirement stays on home, which joined the used lane first.
#[test]
fn a_failed_lane_stage_beside_work_on_another_lane_retires_on_home() {
    let h = Harness::controlled(2, usize::from);
    let graph = h.graph(
        &[(&[1], Act::Submit), (&[1], Act::Fail)],
        &[(0, 1, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.abandoned(1), [1]);
    assert_eq!(
        (h.hands[0].armed(), h.hands[1].armed()),
        (1, 0),
        "home covers the hook"
    );
    assert_eq!(lock(&h.hands[0].awaits).len(), 1);
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1).len(), 1);
}

/// As above for a killed quantum whose second stage, which names lane 1, never ran.
#[test]
fn a_killed_lane_stage_beside_work_on_another_lane_retires_on_home() {
    let h = Harness::controlled(2, usize::from);
    let token = Token::default();
    let graph = h.graph(
        &[(&[1], Act::Host(token.clone())), (&[1], Act::Cpu)],
        &[(0, 1, Completion)],
    );
    let kill = graph.core.kill.clone();
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    kill.store(true, Ordering::Release);
    h.pump();
    token.fire();
    h.pump();
    h.hands[1].finish();
    h.pump();
    h.pump();
    assert_eq!(h.abandoned(1), [1]);
    assert_eq!(lock(&h.hands[0].awaits).len(), 1, "lane 1 joined home");
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
}

/// A killed quantum whose unrun stage names no lane and that used only lane 1 retires on lane 1.
#[test]
fn a_killed_quantum_that_used_only_another_lane_retires_there() {
    let h = Harness::controlled(2, usize::from);
    let token = Token::default();
    let graph = h.graph(
        &[(&[1], Act::Host(token.clone())), (&[], Act::Cpu)],
        &[(0, 1, Completion)],
    );
    let kill = graph.core.kill.clone();
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    kill.store(true, Ordering::Release);
    h.pump();
    assert!(h.retired(1).is_empty());
    token.fire();
    h.pump();
    let before = h.hands[1].armed();
    h.hands[1].finish();
    h.pump();
    h.pump();
    assert_eq!(h.abandoned(1), [1]);
    assert_eq!(
        (h.hands[0].armed(), h.hands[1].armed() - before),
        (0, 1),
        "retires on the lane it used"
    );
    assert!(h.retired(1).is_empty(), "held until the retirement arrives");
    h.hands[1].finish();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

/// Java `quiesce` arms `home.notifyRetired` after `abandonUnsubmitted(home)`: a quantum that used no lane (killed
/// before any stage ran) still has what its hooks submitted to home covered by a retirement.
#[test]
fn a_killed_quantum_that_used_no_lane_arms_a_retirement_after_its_abandoned_hooks() {
    let h = Harness::controlled(1, usize::from);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[0], Act::Submit)],
        &[(0, 1, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    graph.kill_all_and_complete();
    h.pump();
    assert_eq!(h.abandoned(1), [0, 1]);
    assert_eq!(
        h.hands[0].armed(),
        1,
        "a retirement on home covers the abandoned hooks' work (retired: {:?})",
        h.retired(1)
    );
    assert!(h.retired(1).is_empty(), "retired only when it arrives");
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
}

/// A quantum that used no lane but ran hooks, whose retirement the home lane refuses: it still retires (it is not left
/// waiting on a retirement that was never armed), and nothing was armed.
#[test]
fn a_refused_retirement_for_the_hooks_of_a_quantum_with_no_lane_still_retires_it() {
    let h = Harness::controlled(1, usize::from);
    let graph = h.graph(&[(&[0], Act::Submit)], &[]);
    h.hands[0].refuse.store(true, Ordering::Release);
    let _ = graph.start(1, Vec::new(), Some(0));
    graph.kill_all_and_complete();
    h.pump();
    assert_eq!(h.abandoned(1), [0]);
    assert_eq!(h.hands[0].armed(), 0, "the arming was refused");
    assert_eq!(
        h.retired(1),
        [QuantumOutcome::Killed],
        "the first cause stands"
    );
    assert_eq!(graph.live(), 0);
}

/// A quantum with nothing on a lane and no hook has nothing for a retirement to cover.
#[test]
fn a_quantum_that_used_no_lane_and_abandoned_nothing_arms_no_retirement() {
    let h = Harness::controlled(1, usize::from);
    let graph = h.graph(&[(&[], Act::Cpu)], &[]);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.hands[0].armed(), 0);
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
}

/// Both kinds of home lane: one that arms retirements, and a query-only one. A quantum with no lane in it behaves the
/// same on either.
fn both_kinds_of_lane() -> [Harness; 2] {
    [Harness::controlled(1, usize::from), Harness::new(1)]
}

/// The conclude rule, for a quantum that touched no lane: it arms no retirement, and it concludes in the frame that
/// ends its last stage, so its stages are all the frames it ever runs.
#[test]
fn a_quantum_that_used_no_lane_concludes_in_the_frame_of_its_last_stage() {
    for h in both_kinds_of_lane() {
        let graph = h.graph(
            &[(&[], Act::Cpu), (&[], Act::Cpu), (&[], Act::Cpu)],
            &[(0, 1, Submission), (1, 2, Submission)],
        );
        let _ = graph.start(1, Vec::new(), Some(0));
        for stage in 0..3 {
            assert!(h.retired(1).is_empty(), "stage {stage} has not run");
            assert!(h.pump_once(), "the frame of stage {stage}");
        }
        assert_eq!(
            h.retired(1),
            [QuantumOutcome::Completed],
            "concluded in the frame of the last stage"
        );
        assert_eq!(h.ran(1), [0, 1, 2]);
        assert_eq!(hooks(&h, 1), [(0, true), (1, true), (2, true)]);
        assert!(!h.pump_once(), "no frame is left: the quantum ran 3");
        assert_eq!(h.hands[0].armed(), 0, "no retirement was armed");
        assert_eq!(graph.live(), 0);
    }
}

/// A quantum whose last stage hands back a host completion concludes in the frame of that completion.
#[test]
fn a_quantum_that_used_no_lane_concludes_in_the_frame_of_its_host_completion() {
    for h in both_kinds_of_lane() {
        let token = Token::default();
        let graph = h.graph(&[(&[], Act::Host(token.clone()))], &[]);
        let _ = graph.start(1, Vec::new(), Some(0));
        assert_eq!(
            h.pump(),
            1,
            "the stage's frame, which parks as the completion"
        );
        assert!(h.retired(1).is_empty(), "the completion holds it live");
        token.fire();
        assert_eq!(h.pump(), 1, "the completion's frame is the last");
        assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
        assert_eq!(h.hands[0].armed(), 0);
    }
}

/// A killed quantum whose stages name no lane: its abandon hooks run in the frame that ends it, which concludes it.
#[test]
fn a_killed_quantum_that_used_no_lane_and_names_none_concludes_in_its_abandon_frame() {
    for h in both_kinds_of_lane() {
        let graph = h.graph(&[(&[], Act::Cpu), (&[], Act::Cpu)], &[(0, 1, Submission)]);
        // A refusal waiting on the home lane is never used: nothing is armed.
        h.hands[0].refuse.store(true, Ordering::Release);
        let _ = graph.start(1, Vec::new(), Some(0));
        graph.kill_all_and_complete();
        assert_eq!(h.pump(), 1, "the root's frame ends the quantum");
        assert_eq!(h.abandoned(1), [0, 1]);
        assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
        assert_eq!(h.hands[0].armed(), 0);
        assert!(
            h.hands[0].refuse.load(Ordering::Acquire),
            "no arming was attempted"
        );
        assert_eq!(hooks(&h, 1), Vec::<(usize, bool)>::new(), "nothing ran");
        assert_eq!(graph.live(), 0);
    }
}

/// A quantum whose lane-less stage failed: the hooks run in the failing stage's frame, which concludes it.
#[test]
fn a_quantum_that_used_no_lane_and_failed_concludes_in_the_frame_of_the_failing_stage() {
    for h in both_kinds_of_lane() {
        let graph = h.graph(&[(&[], Act::Fail), (&[], Act::Cpu)], &[(0, 1, Submission)]);
        let _ = graph.start(1, Vec::new(), Some(0));
        assert_eq!(h.pump(), 1);
        assert_eq!(h.abandoned(1), [0, 1]);
        assert!(
            matches!(
                h.retired(1).as_slice(),
                [QuantumOutcome::Failed {
                    stage: StageId(0),
                    ..
                }]
            ),
            "retired once, failed at stage 0: {:?}",
            h.retired(1)
        );
        assert_eq!(hooks(&h, 1), [(0, false)]);
        assert_eq!(h.hands[0].armed(), 0);
    }
}

/// Quantum after quantum, run to its end, killed and failed alike: each costs the frames of its stages, and arms
/// nothing.
#[test]
fn a_quantum_that_used_no_lane_costs_the_frames_of_its_stages_every_time() {
    for h in both_kinds_of_lane() {
        let graph = h.graph(&[(&[], Act::Cpu)], &[]);
        let failing = h.graph(&[(&[], Act::Fail)], &[]);
        let mut doomed = Vec::new();
        for q in 0..if cfg!(miri) { 3 } else { 30 } {
            let _ = graph.start(3 * q, Vec::new(), Some(0));
            assert_eq!(h.pump(), 1, "run, quantum {q}");
            let killed = h.graph(&[(&[], Act::Cpu)], &[]);
            let _ = killed.start(3 * q + 1, Vec::new(), Some(0));
            killed.kill_all_and_complete();
            doomed.push(killed);
            assert_eq!(h.pump(), 1, "kill, quantum {q}");
            let _ = failing.start(3 * q + 2, Vec::new(), Some(0));
            assert_eq!(h.pump(), 1, "abandon, quantum {q}");
            assert_eq!(h.retired(3 * q), [QuantumOutcome::Completed], "run {q}");
            assert_eq!(h.retired(3 * q + 1), [QuantumOutcome::Killed], "kill {q}");
            assert!(
                matches!(
                    h.retired(3 * q + 2).as_slice(),
                    [QuantumOutcome::Failed {
                        stage: StageId(0),
                        ..
                    }]
                ),
                "abandon {q}: {:?}",
                h.retired(3 * q + 2)
            );
        }
        assert_eq!(h.hands[0].armed(), 0);
        assert_eq!((graph.live(), failing.live()), (0, 0));
        assert!(doomed.iter().all(|g| g.live() == 0));
    }
}

/// A reference to a quantum that ended keeps it open: the drop of the last reference is not a frame of the quantum,
/// so it offers a pooled frame, which concludes the quantum (retire never runs on the dropping thread).
#[test]
fn a_quantum_that_used_no_lane_concludes_in_a_frame_when_its_last_reference_is_dropped() {
    for h in both_kinds_of_lane() {
        let graph = h.graph(&[(&[], Act::Cpu)], &[]);
        let held = graph.start(1, Vec::new(), Some(0));
        assert_eq!(h.pump(), 1);
        assert!(h.retired(1).is_empty(), "the reference holds it");
        drop(held);
        assert!(h.retired(1).is_empty(), "the drop runs no retire");
        assert_eq!(h.pump(), 1, "one pooled frame concludes it");
        assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
        assert_eq!(h.hands[0].armed(), 0);
        assert_eq!(graph.live(), 0);
    }
}

/// A gate failed from outside the quantum's frames drops its last count there: the quantum concludes in a pooled
/// frame, not on the thread that failed the gate.
#[test]
fn a_quantum_that_used_no_lane_concludes_in_a_frame_when_a_gate_is_failed_from_outside() {
    for h in both_kinds_of_lane() {
        let held = Arc::new(Mutex::new(Vec::new()));
        let graph = h.gated_graph(&[(&[], Act::Cpu)], &[], &[GateAct::Hold(held.clone())]);
        let _ = graph.start(1, Vec::new(), Some(0));
        assert_eq!(h.pump(), 0, "the stage is held at its gate");
        lock(&held)
            .pop()
            .unwrap()
            .fail(StageError::Corrupt("refused".into()));
        assert!(h.retired(1).is_empty(), "the failing thread runs no retire");
        assert_eq!(h.pump(), 1, "one pooled frame concludes it");
        assert!(
            matches!(
                h.retired(1).as_slice(),
                [QuantumOutcome::Failed {
                    stage: StageId(0),
                    ..
                }]
            ),
            "{:?}",
            h.retired(1)
        );
        assert_eq!(h.abandoned(1), [0]);
        assert_eq!(h.hands[0].armed(), 0);
    }
}

/// A later quantum's stage releases the pin on an earlier quantum that ended: the earlier one concludes in a pooled
/// frame. Its retire panics there, and the later quantum, whose stage did the release, still retires.
#[test]
fn a_quantum_that_used_no_lane_whose_retire_panics_after_a_later_quantum_released_it_strands_nothing()
 {
    for h in both_kinds_of_lane() {
        let retires_of_one = Arc::new(AtomicU64::new(0));
        let counted = retires_of_one.clone();
        let earlier = h.graph_with_retire(&[(&[], Act::Cpu)], &[], &[], move |q| {
            if q == 1 {
                counted.fetch_add(1, Ordering::AcqRel);
            }
            assert_ne!(q, 1, "the retire of quantum 1 panics");
        });
        let later = h.graph(&[(&[], Act::Cpu)], &[]);
        let first = earlier.start(1, Vec::new(), Some(0)).unwrap();
        assert_eq!(h.pump(), 1);
        let edge = ExternalEdge {
            from: first.clone(),
            from_stage: StageId(0),
            to_stage: StageId(0),
            kind: Submission,
        };
        drop(first);
        let _ = later.start(2, vec![edge], Some(0)).unwrap();
        let mut panics = 0;
        loop {
            match catch_unwind(AssertUnwindSafe(|| h.pump_once())) {
                Ok(true) => {}
                Ok(false) => break,
                Err(_) => panics += 1,
            }
        }
        // The executor contains the retire's panic: it never reaches the pump.
        assert_eq!(panics, 0);
        assert_eq!(retires_of_one.load(Ordering::Acquire), 1);
        assert_eq!(
            h.retired(2),
            [QuantumOutcome::Completed],
            "the later quantum retired"
        );
        let order: Vec<u64> = h
            .events()
            .into_iter()
            .filter_map(|e| match e {
                Event::Retired { q, .. } => Some(q),
                _ => None,
            })
            .collect();
        assert_eq!(order, [2, 1], "the later one retired first");
        assert_eq!((earlier.live(), later.live()), (0, 0));
    }
}

/// Quanta that hold each other: each quantum's state holds the reference of the one before. Dropping the last reference
/// concludes the chain one pooled frame at a time, so the stack stays flat however long the chain is.
#[test]
fn a_quantum_that_used_no_lane_held_by_the_next_ones_state_retires_a_long_chain_in_a_flat_stack() {
    struct Chain(Option<QuantumRef>, u64);

    struct Host;

    impl Stage<Chain> for Host {
        fn run(&self, _: &Chain, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            Ok(Submitted::done())
        }
    }

    let length: usize = if cfg!(miri) { 40 } else { 100_000 };
    // A stack far too small for a recursion of that depth.
    let worker = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            let h = Harness::new(1);
            let mut spec = StageGraphSpec::new();
            spec.stage(StageSpec {
                name: "host",
                lanes: Vec::new(),
            });
            // The quanta retire in the reverse of the order they started.
            let next = Arc::new(AtomicU64::new(length as u64));
            let counted = next.clone();
            let graph = h
                .unattached(
                    spec,
                    vec![Arc::new(Host) as Arc<dyn Stage<Chain>>],
                    h.runtime.clone(),
                    move |link: Chain, outcome| {
                        assert_eq!(outcome, QuantumOutcome::Completed);
                        let Chain(held, index) = link;
                        // The last quantum started retires first, then the one before it, and so on.
                        let expected = counted.fetch_sub(1, Ordering::AcqRel) - 1;
                        assert_eq!(index, expected, "retired out of order");
                        // The state holds the reference of the quantum before: dropping it is that quantum's last hold.
                        drop(held);
                    },
                )
                .unwrap();
            let mut previous = None;
            for index in 0..length as u64 {
                let started = graph
                    .start(Chain(previous.take(), index), Vec::new(), Some(0))
                    .unwrap();
                assert_eq!(h.pump(), 1, "a quantum runs its one frame");
                previous = Some(started);
            }
            assert_eq!(next.load(Ordering::Acquire), length as u64, "none retired");
            drop(previous);
            assert_eq!(h.pump(), length, "one pooled frame for each quantum");
            assert_eq!(next.load(Ordering::Acquire), 0, "all retired");
            assert_eq!(graph.live(), 0);
        })
        .unwrap();
    worker.join().unwrap();
}

/// An unsubmitted stage that names a lane, on a home lane that cannot arm a retirement: the hook has nothing to
/// enqueue there, so the quantum costs the frames of its stages, as one that names no lane does.
#[test]
fn a_killed_quantum_that_used_no_lane_but_names_one_on_a_query_only_lane_costs_its_stage_frames() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[0], Act::Submit)],
        &[(0, 1, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    graph.kill_all_and_complete();
    assert_eq!(h.pump(), 1, "the root's frame ends the quantum");
    assert_eq!(h.abandoned(1), [0, 1]);
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

/// A later quantum's stage that submitted on a lane after this one ran covers its marker with this quantum's
/// boundary: that quantum touched a lane, and keeps its retirement (and one that touched none still concludes at its
/// last frame, side by side).
#[test]
fn a_quantum_that_used_no_lane_until_a_later_stage_covered_it_keeps_its_retirement() {
    let h = Harness::controlled(1, usize::from);
    let host = h.graph(&[(&[], Act::Cpu)], &[]);
    let timeline = h.graph(&[(&[0], Act::Submit)], &[]);
    let _ = host.start(9, Vec::new(), Some(0));
    assert_eq!(h.pump(), 1);
    assert_eq!(h.retired(9), [QuantumOutcome::Completed], "touched no lane");
    let first = host.start(1, Vec::new(), Some(0)).unwrap();
    assert_eq!(h.pump(), 1);
    let edge = ExternalEdge {
        from: first.clone(),
        from_stage: StageId(0),
        to_stage: StageId(0),
        kind: Submission,
    };
    drop(first);
    let _ = timeline.start(2, vec![edge], Some(0)).unwrap();
    h.pump();
    assert_eq!(h.hands[0].armed(), 2, "one retirement for each quantum");
    assert!(h.retired(1).is_empty(), "the retirement has not arrived");
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
}

/// One stage that names no lane and one that names a lane, both unsubmitted: the second's hook may have enqueued on
/// the home lane, so the quantum keeps its retirement.
#[test]
fn a_killed_quantum_that_used_no_lane_but_names_one_keeps_its_retirement() {
    let h = Harness::controlled(1, usize::from);
    let host = h.graph(&[(&[], Act::Cpu)], &[]);
    let _ = host.start(9, Vec::new(), Some(0));
    assert_eq!(h.pump(), 1);
    assert_eq!(h.retired(9), [QuantumOutcome::Completed], "touched no lane");
    let graph = h.graph(
        &[(&[], Act::Cpu), (&[0], Act::Submit)],
        &[(0, 1, Submission)],
    );
    let kill = graph.core.kill.clone();
    let _ = graph.start(1, Vec::new(), Some(0));
    assert!(h.pump_once(), "the first stage runs");
    kill.store(true, Ordering::Release);
    h.pump();
    assert_eq!(h.abandoned(1), [1]);
    assert_eq!(h.hands[0].armed(), 1, "a retirement covers the hook");
    assert!(h.retired(1).is_empty(), "retired only when it arrives");
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
}

/// Java runs `abandonUnsubmitted(home)` before it sweeps the externals, so a later quantum waiting on an abandoned stage
/// ends after the hook (and what the hook released).
#[test]
fn a_later_quantum_on_an_abandoned_stage_runs_after_the_abandoned_hook() {
    let h = Harness::controlled(1, usize::from);
    let graph = h.graph(&[(&[0], Act::Submit)], &[]);
    let a = graph.start(1, Vec::new(), Some(0)).unwrap();
    let edge = ExternalEdge {
        from: a.clone(),
        from_stage: StageId(0),
        to_stage: StageId(0),
        kind: Submission,
    };
    drop(a);
    let _ = graph.start(2, vec![edge], Some(0)).unwrap();
    graph.kill_all_and_complete();
    h.pump();
    let events = h.events();
    let abandoned = events
        .iter()
        .position(|e| matches!(e, Event::Abandoned { q: 1, .. }));
    let ran = events
        .iter()
        .position(|e| matches!(e, Event::Abandoned { q: 2, .. }));
    assert!(abandoned.is_some() && ran.is_some(), "{events:?}");
    assert!(
        abandoned < ran,
        "q1's abandoned hook ran before q2's: {events:?}"
    );
}

/// Java `StageGraphTest.repeatedQuantaReuseTheSameGraphFramesAndResetReadiness`: quanta one after another reuse
/// one run and the same frames, and each starts with its readiness reset.
#[test]
fn repeated_quanta_reuse_the_pooled_run_and_frames_and_reset_readiness() {
    let h = Harness::new(2);
    let graph = h.graph(
        &[
            (&[0], Act::Submit),
            (&[1], Act::Submit),
            (&[], Act::Cpu),
            (&[0], Act::Submit),
        ],
        &[
            (0, 1, Submission),
            (0, 2, Completion),
            (1, 3, Submission),
            (2, 3, Submission),
        ],
    );
    for q in 0..if cfg!(miri) { 4 } else { 20 } {
        let _ = graph.start(q, Vec::new(), Some(0));
        for _ in 0..4 {
            h.pump();
            h.finish_lanes();
        }
        h.pump();
        assert_eq!(h.retired(q), [QuantumOutcome::Completed], "quantum {q}");
        let runs = graph.runs.as_ref().expect("reuse is on for this graph");
        let run = runs.take().expect("one run serves every quantum");
        assert!(runs.take().is_none(), "one run serves every quantum");
        assert!(runs.try_recycle(run).is_ok());
        assert_eq!(h.ran(q).len(), 4, "every stage ran in quantum {q}");
    }
}

/// A run recycled with a stack sealed `Delivered` and a stage's old markers opens clean for its next quantum.
#[test]
fn a_rebound_run_starts_with_clean_stacks_and_markers() {
    let h = Harness::new(2);
    let graph = crossed(&h, Act::Submit);
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    // The same run again: a later quantum names its stage 1 before it submitted.
    let second = graph.start(2, Vec::new(), Some(0)).unwrap();
    let edge = ExternalEdge {
        from: second.clone(),
        from_stage: StageId(1),
        to_stage: StageId(0),
        kind: Submission,
    };
    let _ = graph.start(3, vec![edge], Some(0)).unwrap();
    drop(second);
    assert!(
        h.ran(3).is_empty(),
        "it waits for quantum 2's stage 1, not the old binding's"
    );
    h.pump();
    assert_eq!(
        h.ran_with(3, 0).unwrap().1,
        [(0, 2)],
        "quantum 2's marker, value 2 on lane 0"
    );
    h.finish_lanes();
    h.pump();
    assert_eq!(graph.live(), 0);
}

/// Java `concurrentFinishersRecycleGraphsForLaterQuanta`: quanta started from several threads while workers run
/// and retire others each retire once, and the pool serves them.
#[test]
#[allow(clippy::disallowed_methods)] // The test's own threads start quanta.
fn quanta_started_on_four_threads_retire_once_each_while_the_pool_serves_them() {
    let h = Arc::new(Harness::new(2));
    let graph = h.graph(
        &[(&[0], Act::Submit), (&[1], Act::Submit), (&[], Act::Cpu)],
        &[(0, 1, Submission), (1, 2, Completion)],
    );
    let per_thread = if cfg!(miri) { 5 } else { 100u64 };
    let started = Arc::new(AtomicU64::new(0));
    let starters: Vec<_> = (0..4u64)
        .map(|t| {
            let (graph, started) = (graph.clone(), started.clone());
            std::thread::spawn(move || {
                for i in 0..per_thread {
                    let _ = graph.start(t * per_thread + i, Vec::new(), Some(0));
                    started.fetch_add(1, Ordering::AcqRel);
                }
            })
        })
        .collect();
    let (g, s) = (graph.clone(), started.clone());
    drive(&h, 4, move || {
        s.load(Ordering::Acquire) == 4 * per_thread && g.live() == 0
    });
    for starter in starters {
        starter.join().unwrap();
    }
    for q in 0..4 * per_thread {
        assert_eq!(h.retired(q), [QuantumOutcome::Completed], "quantum {q}");
        assert_eq!(h.ran(q).len(), 3, "quantum {q}");
    }
}

/// The retire callback may start the next quantum: the retiring run is not yet in the pool, and the next quantum
/// runs on another.
#[test]
fn a_quantum_may_start_the_next_from_its_retire_callback() {
    let h = Harness::new(1);
    let graph: Arc<OnceLock<Weak<StageGraph<u64>>>> = Arc::default();
    let log = h.log.clone();
    let again = graph.clone();
    let spec = {
        let mut spec = StageGraphSpec::new();
        spec.stage(StageSpec {
            name: "probe",
            lanes: vec![],
        });
        spec
    };
    let built = h
        .unattached(
            spec,
            vec![Arc::new(Named(
                0,
                Probe {
                    act: Act::Cpu,
                    gate: GateAct::Pass,
                    log: h.log.clone(),
                    hands: h.hands.clone(),
                },
            ))],
            h.runtime.clone(),
            move |q: u64, outcome| {
                lock(&log).push(Event::Retired { q, outcome });
                if q < 3 {
                    let next = again.get().unwrap().upgrade().unwrap();
                    let _ = next.start(q + 1, Vec::new(), Some(0));
                }
            },
        )
        .unwrap();
    graph.set(Arc::downgrade(&built)).ok().unwrap();
    let _ = built.start(0, Vec::new(), Some(0));
    h.pump();
    for q in 0..=3 {
        assert_eq!(h.retired(q), [QuantumOutcome::Completed], "quantum {q}");
    }
    assert_eq!(built.live(), 0);
}

/// Java `awaitExternals` joins every external slot's marker at quiesce: a middle quantum whose stage ran and
/// failed (so it never waited on the timeline for its external markers) still passes the earlier order on.
#[test]
fn a_failed_middle_stage_passes_the_earlier_order_on() {
    let h = Harness::new(2);
    let first = h.graph(&[(&[0], Act::Submit)], &[]);
    let middle = h.graph(&[(&[1], Act::Fail)], &[]);
    let last = h.graph(&[(&[1], Act::Submit)], &[]);
    let a = first.start(1, Vec::new(), Some(0)).unwrap();
    let edge = |from: QuantumRef| ExternalEdge {
        from,
        from_stage: StageId(0),
        to_stage: StageId(0),
        kind: Submission,
    };
    let b = middle.start(2, vec![edge(a)], Some(0)).unwrap();
    let _ = last.start(3, vec![edge(b)], Some(0)).unwrap();
    h.pump();
    assert_eq!(h.ran(2), [0], "the middle stage ran (and failed)");
    assert_eq!(
        h.ran_with(3, 0).unwrap().1,
        [(0, 1)],
        "the last follows the first through the failed middle"
    );
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(h.retired(3), [QuantumOutcome::Completed]);
}

/// The same for a CPU-only middle stage: it submits no marker and waits for none.
#[test]
fn a_cpu_middle_stage_passes_the_earlier_order_on() {
    let h = Harness::new(2);
    let first = h.graph(&[(&[0], Act::Submit)], &[]);
    let middle = h.graph(&[(&[], Act::Cpu)], &[]);
    let last = h.graph(&[(&[1], Act::Submit)], &[]);
    let a = first.start(1, Vec::new(), Some(0)).unwrap();
    let edge = |from: QuantumRef| ExternalEdge {
        from,
        from_stage: StageId(0),
        to_stage: StageId(0),
        kind: Submission,
    };
    let b = middle.start(2, vec![edge(a)], Some(0)).unwrap();
    let _ = last.start(3, vec![edge(b)], Some(0)).unwrap();
    h.pump();
    assert_eq!(h.ran_with(3, 0).unwrap().1, [(0, 1)]);
}

/// A stage that sets its own graph's kill flag while it runs, then returns a host completion and has a
/// completion-edge successor: Java's deferral keeps the quantum live until the host work ends.
struct KillsThenDefers {
    kill: KillSlot,
    token: Token,
    log: Log,
}

impl Stage<u64> for KillsThenDefers {
    fn run(&self, q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        lock(&self.log).push(Event::Ran {
            q: *q,
            stage: cx.stage.0,
            lane: None,
            waits: Vec::new(),
        });
        fire(&self.kill);
        Ok(Submitted {
            marker: None,
            completion: Some(self.token.completion()),
        })
    }
}

#[test]
fn a_halted_quantum_keeps_a_host_completion_that_feeds_a_completion_edge() {
    let h = Harness::new(1);
    let kill = KillSlot::default();
    let token = Token::default();
    let mut spec = StageGraphSpec::new();
    for _ in 0..2 {
        spec.stage(StageSpec {
            name: "probe",
            lanes: Vec::new(),
        });
    }
    spec.edge(StageId(0), StageId(1), EdgeKind::Completion)
        .unwrap();
    let log = h.log.clone();
    let stages: Vec<Arc<dyn Stage<u64>>> = vec![
        Arc::new(KillsThenDefers {
            kill: kill.clone(),
            token: token.clone(),
            log: h.log.clone(),
        }),
        Arc::new(Named(
            1,
            Probe {
                act: Act::Cpu,
                gate: GateAct::Pass,
                log: h.log.clone(),
                hands: h.hands.clone(),
            },
        )),
    ];
    let graph = h
        .unattached(spec, stages, h.runtime.clone(), move |q, outcome| {
            lock(&log).push(Event::Retired { q, outcome });
        })
        .unwrap();
    let _ = kill.set(graph.core.kill.clone());
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0]);
    assert!(
        h.retired(1).is_empty(),
        "the host completion is not ready: the quantum must not retire yet"
    );
    assert_eq!(h.abandoned(1), [], "nor quiesce");
    token.fire();
    h.pump();
    assert_eq!(h.ran(1), [0], "nothing runs past a killed quantum");
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(h.abandoned(1), [1]);
}

/// A kill ends a stage's completion at once, but the stage's timeline work may still use what the quantum holds:
/// the quantum does not quiesce (no `abandoned` hook, no retirement) until that work is reached. Over a query-only lane (the marker) and a lane with control (the
/// completion edge's retirement), with and without a host completion that never gets ready.
#[test]
fn a_killed_quantum_waits_for_its_stages_timeline_work_before_it_quiesces() {
    for controlled in [false, true] {
        for host in [false, true] {
            let case = format!("controlled {controlled}, host {host}");
            let h = if controlled {
                Harness::controlled(1, |_| 0)
            } else {
                Harness::new(1)
            };
            let token = Token::default();
            let act = if host {
                Act::Host(token.clone())
            } else {
                Act::Submit
            };
            let graph = h.graph(&[(&[0], act), (&[0], Act::Submit)], &[(0, 1, Completion)]);
            let kill = graph.core.kill.clone();
            let _ = graph.start(1, Vec::new(), Some(0));
            h.pump();
            assert_eq!(h.ran(1), [0], "{case}");
            kill.store(true, Ordering::Release);
            h.pump();
            assert_eq!(
                h.abandoned(1),
                [],
                "{case}: the timeline has not reached the stage's work"
            );
            assert!(h.retired(1).is_empty(), "{case}");
            token.fire();
            h.finish_lanes();
            h.pump();
            assert_eq!(h.abandoned(1), [1], "{case}: once the work is reached");
            // With control, the home lane's retirement is armed at the quiesce.
            h.finish_lanes();
            h.pump();
            assert_eq!(h.ran(1), [0], "{case}: nothing runs past the kill");
            assert_eq!(h.abandoned(1), [1], "{case}: abandoned once");
            assert_eq!(h.retired(1), [QuantumOutcome::Killed], "{case}");
            assert_eq!(graph.live(), 0, "{case}");
        }
    }
}

/// A stage that returned a host completion and no marker (a model request, a backend call polled on the host):
/// a kill that comes before the work is ready does not run the `abandoned` hooks until it is.
#[test]
fn a_killed_quantum_waits_for_a_host_completion_with_no_marker_before_it_quiesces() {
    let h = Harness::new(1);
    let token = Token::default();
    let graph = h.graph(
        &[(&[], Act::Host(token.clone())), (&[0], Act::Submit)],
        &[(0, 1, Completion)],
    );
    let kill = graph.core.kill.clone();
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0]);
    kill.store(true, Ordering::Release);
    h.pump();
    h.pump();
    assert_eq!(h.abandoned(1), [], "the host work is not ready");
    assert!(h.retired(1).is_empty());
    token.fire();
    h.pump();
    h.finish_lanes();
    h.pump();
    assert_eq!(h.abandoned(1), [1], "once it is ready");
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

/// A parked host wait that a source gives up (a registration raced the source's completion and was cancelled): the
/// frame is dropped with its host work. Whether the host work fired, its handle was dropped, or neither: only work
/// that may still run holds the quantum.
#[test]
fn a_host_wait_given_up_while_its_host_work_has_not_fired_holds_its_quantum() {
    for (fires, drops) in [(false, false), (true, false), (false, true)] {
        let h = Harness::new(1);
        let (completion, fire) = HostCompletion::new();
        let graph = h.graph(&[(&[], Act::Cpu)], &[]);
        let _ = graph.start(1, Vec::new(), Some(0));
        let frame = h.next_frame().expect("the root's frame");
        let Ok(mut frame) = frame.downcast::<GraphFrame<u64, dyn Timeline>>() else {
            panic!("a graph's frame");
        };
        frame.stepper_mut().host = Some(completion.0);
        if fires {
            fire.fire();
        } else if drops {
            drop(fire);
        }
        drop(frame);
        h.pump();
        if !fires && !drops {
            assert_eq!(
                graph.live(),
                1,
                "host work that may still run holds the quantum"
            );
            assert!(h.retired(1).is_empty());
        } else {
            assert_eq!(graph.live(), 0, "fires={fires}");
            assert_eq!(h.retired(1).len(), 1, "fires={fires}");
        }
    }
}

/// Two stages of one quantum with host work: the quantum waits for the work of both.
#[test]
fn a_quantum_killed_with_two_host_stages_waits_for_the_work_of_both() {
    let h = Harness::new(1);
    let tokens = (Token::default(), Token::default());
    let graph = h.graph(
        &[
            (&[0], Act::Host(tokens.0.clone())),
            (&[0], Act::Host(tokens.1.clone())),
            (&[0], Act::Submit),
        ],
        &[(0, 1, Submission), (1, 2, Completion)],
    );
    let kill = graph.core.kill.clone();
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0, 1]);
    kill.store(true, Ordering::Release);
    h.pump();
    assert_eq!(h.abandoned(1), [], "neither marker is reached");
    h.hands[0].reach(1);
    h.pump();
    assert_eq!(
        h.abandoned(1),
        [],
        "the second stage's marker is not reached"
    );
    assert!(h.retired(1).is_empty());
    h.hands[0].reach(2);
    h.pump();
    assert_eq!(h.abandoned(1), [], "neither host completion is ready");
    tokens.0.fire();
    h.pump();
    assert_eq!(
        h.abandoned(1),
        [],
        "the second host completion is not ready"
    );
    tokens.1.fire();
    h.pump();
    assert_eq!(h.abandoned(1), [2]);
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

/// A stage that sets its own graph's kill flag while it runs, then submits a marker on its lane (and a host
/// completion that never gets ready, if it has one).
struct KillsThenSubmits {
    kill: KillSlot,
    host: Option<Token>,
    hands: Vec<Arc<HandLane>>,
    log: Log,
}

impl Stage<u64> for KillsThenSubmits {
    fn run(&self, q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        lock(&self.log).push(Event::Ran {
            q: *q,
            stage: cx.stage.0,
            lane: cx.lane.map(|l| l.0),
            waits: Vec::new(),
        });
        fire(&self.kill);
        let lane = cx.lane.expect("the stage names a lane");
        let hand = &self.hands[usize::from(lane.0)];
        Ok(Submitted {
            marker: Some(Marker::new(hand.id, lane, hand.submit())),
            completion: self.host.as_ref().map(Token::completion),
        })
    }
}

/// The kill is set inside the stage's run, so it submits to a halted quantum: its completion edge is never
/// registered (no host completion), or its host completion ends dead once it is ready. Either way the quantum
/// waits for the marker before it quiesces.
#[test]
fn a_stage_that_submits_into_its_killed_quantum_holds_it_until_its_marker() {
    for host in [false, true] {
        let case = format!("host {host}");
        let h = Harness::new(1);
        let kill = KillSlot::default();
        let token = Token::default();
        let mut spec = StageGraphSpec::new();
        spec.stage(StageSpec {
            name: "kills",
            lanes: vec![LaneId(0)],
        });
        spec.stage(StageSpec {
            name: "probe",
            lanes: vec![LaneId(0)],
        });
        spec.edge(StageId(0), StageId(1), EdgeKind::Completion)
            .unwrap();
        let log = h.log.clone();
        let stages: Vec<Arc<dyn Stage<u64>>> = vec![
            Arc::new(KillsThenSubmits {
                kill: kill.clone(),
                host: host.then(|| token.clone()),
                hands: h.hands.clone(),
                log: h.log.clone(),
            }),
            Arc::new(Named(
                1,
                Probe {
                    act: Act::Submit,
                    gate: GateAct::Pass,
                    log: h.log.clone(),
                    hands: h.hands.clone(),
                },
            )),
        ];
        let graph = h
            .unattached(spec, stages, h.runtime.clone(), move |q, outcome| {
                lock(&log).push(Event::Retired { q, outcome });
            })
            .unwrap();
        let _ = kill.set(graph.core.kill.clone());
        let _ = graph.start(1, Vec::new(), Some(0));
        h.pump();
        assert_eq!(h.ran(1), [0], "{case}");
        assert_eq!(h.abandoned(1), [], "{case}: the marker is not reached");
        token.fire();
        h.pump();
        assert_eq!(
            h.abandoned(1),
            [],
            "{case}: the host completion is ready, the marker is still not reached"
        );
        assert!(h.retired(1).is_empty(), "{case}");
        h.finish_lanes();
        h.pump();
        assert_eq!(h.abandoned(1), [1], "{case}");
        assert_eq!(h.retired(1), [QuantumOutcome::Killed], "{case}");
        assert_eq!(graph.live(), 0, "{case}");
    }
}

/// A stage that returns a marker of a queue that is no lane of the pool, with a host completion.
struct ForeignWithHost(Token);

impl Stage<u64> for ForeignWithHost {
    fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
        Ok(Submitted {
            marker: Some(Marker::new(QueueId::next(), LaneId(0), 1)),
            completion: Some(self.0.completion()),
        })
    }
}

#[test]
fn a_stage_that_fails_on_a_foreign_marker_keeps_its_host_completion() {
    let h = Harness::new(1);
    let token = Token::default();
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "foreign",
        lanes: Vec::new(),
    });
    let log = h.log.clone();
    let graph = h
        .unattached(
            spec,
            vec![Arc::new(ForeignWithHost(token.clone())) as Arc<dyn Stage<u64>>],
            h.runtime.clone(),
            move |q, outcome| lock(&log).push(Event::Retired { q, outcome }),
        )
        .unwrap();
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert!(
        h.retired(1).is_empty(),
        "the host completion still holds the quantum"
    );
    token.fire();
    h.pump();
    assert!(matches!(
        &h.retired(1)[..],
        [QuantumOutcome::Failed {
            error: StageError::Fatal(_),
            ..
        }]
    ));
}

/// A later quantum of a graph on a wider lane pool pins an earlier one: its marker is no lane of the earlier pool,
/// and the earlier quantum's boundary leaves it out instead of indexing past its lanes.
#[test]
fn a_later_quantum_on_another_lane_pool_is_left_out_of_the_boundary() {
    let small = Harness::new(1);
    let big = Harness::new(2);
    let earlier = small.graph(&[(&[0], Act::Submit)], &[]);
    let later = big.graph(&[(&[1], Act::Submit)], &[]);
    let a = earlier.start(1, Vec::new(), Some(0)).unwrap();
    let edge = ExternalEdge {
        from: a,
        from_stage: StageId(0),
        to_stage: StageId(0),
        kind: Submission,
    };
    let _ = later.start(2, vec![edge], Some(0)).unwrap();
    small.pump();
    big.pump();
    small.finish_lanes();
    big.finish_lanes();
    small.pump();
    big.pump();
    assert_eq!(small.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(big.retired(2), [QuantumOutcome::Completed]);
}

/// Java `abandoned` is for every stage that never submitted: also one that ran and failed, or panicked.
#[test]
fn a_stage_that_ran_and_failed_is_abandoned_with_the_stages_behind_it() {
    let h = Harness::new(1);
    let graph = h.graph(
        &[(&[], Act::Cpu), (&[], Act::Fail), (&[], Act::Cpu)],
        &[(0, 1, Submission), (1, 2, Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(h.ran(1), [0, 1]);
    assert_eq!(h.abandoned(1), [1, 2], "the failed stage never submitted");
}

// ---- A stage holds itself at its gate from inside `run` (`StageCx::hold`, `StageError::Held`) ----

/// What a [`Holds`] stage does in `run`.
#[derive(Clone)]
enum HoldAct {
    /// The first `n` runs take the gate, hand it to the list and answer `Held`; later runs finish.
    Park(u32, Arc<Mutex<Vec<Gate>>>),
    /// The first `n` runs take the gate and release it on this thread before they answer `Held`; the sink must hold
    /// nothing meanwhile.
    ReleaseAtOnce(u32),
    /// As `ReleaseAtOnce`, the release made by a thread that is joined before the run answers.
    ReleaseOnAThread,
    /// The first run takes the gate and fails it before it answers `Held`.
    FailAtOnce(StageError),
    /// The first run takes the gate and drops it before it answers `Held`.
    DropAtOnce,
    /// The first run takes the gate (kept in the list), then breaks the contract as told.
    Break(Broken, Arc<Mutex<Vec<Gate>>>),
    /// Every run takes the gate and hands it to the list; the test sets the kill switch in the first.
    KillThenPark(KillSlot, Arc<Mutex<Vec<Gate>>>),
    /// The first run answers `Held` with no gate taken.
    HeldWithoutGate,
    /// The first run sets the kill switch, takes the gate and fails it before it answers `Held`.
    KillThenFail(KillSlot),
    /// The first run sets the kill switch, takes the gate and drops it before it answers `Held`.
    KillThenDrop(KillSlot),
}

#[derive(Clone, Copy)]
enum Broken {
    /// Answers `Ok`.
    Ok,
    /// Answers `Retry`.
    Retry,
    /// Answers an error.
    Corrupt,
    /// Panics.
    Panic,
    /// Takes a second gate.
    Twice,
}

/// A CPU stage that holds itself in `run` as `act` says, and logs like [`Named`].
struct Holds {
    id: usize,
    act: HoldAct,
    log: Log,
    runs: AtomicU32,
    /// The harness's queued work: nothing is published there while a run goes on.
    queued: Arc<dyn Fn() -> u64 + Send + Sync>,
}

impl Holds {
    fn new(h: &Harness, id: usize, act: HoldAct) -> Arc<Self> {
        Arc::new(Self {
            id,
            act,
            log: h.log.clone(),
            runs: AtomicU32::new(0),
            queued: h.queue_view(),
        })
    }

    fn runs(&self) -> u32 {
        self.runs.load(Ordering::Acquire)
    }
}

impl Stage<u64> for Holds {
    fn run(&self, q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        let n = self.runs.fetch_add(1, Ordering::AcqRel);
        lock(&self.log).push(Event::Ran {
            q: *q,
            stage: cx.stage.0,
            lane: cx.lane.map(|l| l.0),
            waits: Vec::new(),
        });
        match &self.act {
            HoldAct::HeldWithoutGate if n == 0 => return Err(StageError::Held),
            HoldAct::Park(times, gates) if n < *times => {
                lock(gates).push(cx.hold());
                return Err(StageError::Held);
            }
            HoldAct::ReleaseAtOnce(times) if n < *times => {
                cx.hold().release();
                assert_eq!((self.queued)(), 0, "published while its run goes on");
                return Err(StageError::Held);
            }
            HoldAct::ReleaseOnAThread if n == 0 => {
                let gate = cx.hold();
                let queued = self.queued.clone();
                std::thread::spawn(move || {
                    gate.release();
                    assert_eq!(queued(), 0, "published while its run goes on");
                })
                .join()
                .unwrap();
                return Err(StageError::Held);
            }
            HoldAct::KillThenFail(kill) if n == 0 => {
                fire(kill);
                cx.hold().fail(StageError::Corrupt("a bad packet".into()));
                return Err(StageError::Held);
            }
            HoldAct::KillThenDrop(kill) if n == 0 => {
                fire(kill);
                drop(cx.hold());
                return Err(StageError::Held);
            }
            HoldAct::FailAtOnce(error) if n == 0 => {
                cx.hold().fail(error.clone());
                return Err(StageError::Held);
            }
            HoldAct::DropAtOnce if n == 0 => {
                drop(cx.hold());
                return Err(StageError::Held);
            }
            HoldAct::Break(how, gates) if n == 0 => {
                lock(gates).push(cx.hold());
                return match how {
                    Broken::Ok => Ok(Submitted::done()),
                    Broken::Retry => Err(StageError::Retry),
                    Broken::Corrupt => Err(StageError::Corrupt("a bad packet".into())),
                    Broken::Panic => panic!("the stage broke after it took its gate"),
                    Broken::Twice => {
                        let _second = cx.hold();
                        unreachable!("a second gate in one run panics")
                    }
                };
            }
            HoldAct::KillThenPark(kill, gates) => {
                fire(kill);
                lock(gates).push(cx.hold());
                return Err(StageError::Held);
            }
            _ => {}
        }
        Ok(Submitted::done())
    }

    fn pass_gate(&self, q: &u64, _gate: GateRef<'_>) -> bool {
        lock(&self.log).push(Event::Gated {
            q: *q,
            stage: self.id,
        });
        true
    }

    fn abandoned(&self, q: &u64, _home: Option<&dyn Timeline>) {
        lock(&self.log).push(Event::Abandoned {
            q: *q,
            stage: self.id,
        });
    }

    fn retired(&self, q: &u64, committed: bool) {
        lock(&self.log).push(Event::Hook {
            q: *q,
            stage: self.id,
            committed,
        });
    }
}

/// A CPU stage that logs like the harness's probes.
fn cpu_stage(h: &Harness, id: usize) -> Arc<dyn Stage<u64>> {
    Arc::new(Named(
        id,
        Probe {
            act: Act::Cpu,
            gate: GateAct::Pass,
            log: h.log.clone(),
            hands: h.hands.clone(),
        },
    ))
}

/// A graph of CPU stages (all unordered) joined by submission edges.
fn cpu_graph(
    h: &Harness,
    stages: Vec<Arc<dyn Stage<u64>>>,
    edges: &[(usize, usize)],
) -> Arc<StageGraph<u64>> {
    let mut spec = h.spec();
    for _ in &stages {
        spec.stage(StageSpec {
            name: "g",
            lanes: vec![],
        });
    }
    for &(from, to) in edges {
        spec.edge(StageId(from), StageId(to), Submission).unwrap();
    }
    let log = h.log.clone();
    h.unattached(spec, stages, h.runtime.clone(), move |q, outcome| {
        lock(&log).push(Event::Retired { q, outcome });
    })
    .unwrap()
}

/// 0 -> 1 -> 2, the middle stage `mid`.
fn holding_chain(h: &Harness, mid: Arc<Holds>) -> Arc<StageGraph<u64>> {
    cpu_graph(
        h,
        vec![cpu_stage(h, 0), mid, cpu_stage(h, 2)],
        &[(0, 1), (1, 2)],
    )
}

/// The context a stage is given crosses threads as before (a stage may hand `&StageCx` to scoped threads).
#[test]
fn the_context_of_a_run_is_send_and_sync() {
    fn both<T: Send + Sync>() {}
    both::<StageCx<'static>>();
}

/// Nothing the quantum waited for is left: no registration, no retry, no count.
fn assert_no_retry(h: &Harness) {
    let counts = &h.runtime.retries;
    assert_eq!(
        (counts.retries(), counts.progress(), counts.backstops()),
        (0, 0, 0),
        "no retry, no wake-up"
    );
}

/// A stage that finds its input not ready inside `run` holds, is released from another thread, runs exactly once more,
/// and answers no `Retry`.
#[test]
fn a_gate_taken_in_run_holds_the_stage_until_a_release_from_another_thread_runs_it_once_more() {
    let h = Harness::new(1);
    let held = gates();
    let mid = Holds::new(&h, 1, HoldAct::Park(1, held.clone()));
    let graph = holding_chain(&h, mid.clone());
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(
        h.ran(1),
        [0, 1],
        "the stage ran, held itself, and its successor waits"
    );
    assert_eq!(mid.runs(), 1);
    assert_eq!(graph.live(), 1, "the held stage keeps the quantum live");
    assert!(h.retired(1).is_empty());
    assert_eq!(lock(&held).len(), 1, "the gate is out");
    assert_no_retry(&h);
    h.pump();
    assert_eq!(h.ran(1), [0, 1], "nothing runs it again by itself");
    let gate = lock(&held).pop().unwrap();
    std::thread::spawn(move || gate.release()).join().unwrap();
    assert_eq!(h.queued(), 1, "the release published the stage once");
    h.pump();
    assert_eq!(
        h.ran(1),
        [0, 1, 1, 2],
        "exactly one more run, then its successor"
    );
    assert_eq!(mid.runs(), 2);
    assert_eq!(
        gated(&h, 1),
        [0, 1, 2],
        "its gate is asked once per quantum"
    );
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(hooks(&h, 1), [(0, true), (1, true), (2, true)]);
    assert_eq!(graph.live(), 0);
    assert_no_retry(&h);
}

/// A release that comes before `run` returns (the releaser is the running thread itself, or one it joins) publishes
/// the stage when `run` returns, never beside it: the sink holds nothing until then.
#[test]
fn a_gate_taken_in_run_and_released_before_run_returns_publishes_the_stage_when_it_returns() {
    for act in [HoldAct::ReleaseAtOnce(1), HoldAct::ReleaseOnAThread] {
        let h = Harness::new(1);
        let mid = Holds::new(&h, 1, act);
        let graph = holding_chain(&h, mid.clone());
        let _ = graph.start(1, Vec::new(), Some(0));
        assert!(h.pump_once(), "stage 0");
        assert!(
            h.pump_once(),
            "stage 1: takes its gate, releases it, returns Held"
        );
        assert_eq!(mid.runs(), 1);
        assert_eq!(h.queued(), 1, "published when run returned");
        assert_eq!(h.ran(1), [0, 1]);
        h.pump();
        assert_eq!(h.ran(1), [0, 1, 1, 2]);
        assert_eq!(mid.runs(), 2, "exactly once more");
        assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
        assert_eq!(graph.live(), 0);
        assert_no_retry(&h);
    }
}

/// Each release is one more run: a stage may hold again from the run a release gave it.
#[test]
fn a_gate_taken_in_run_may_be_taken_again_by_the_run_it_released() {
    let h = Harness::new(1);
    let held = gates();
    let mid = Holds::new(&h, 1, HoldAct::Park(3, held.clone()));
    let graph = holding_chain(&h, mid.clone());
    let _ = graph.start(1, Vec::new(), Some(0));
    for round in 1..=3u32 {
        h.pump();
        assert_eq!(mid.runs(), round, "round {round}");
        assert_eq!(lock(&held).len(), 1);
        assert_eq!(graph.live(), 1);
        lock(&held).pop().unwrap().release();
    }
    h.pump();
    assert_eq!(mid.runs(), 4, "three holds, three releases, one more run");
    assert_eq!(h.ran(1), [0, 1, 1, 1, 1, 2]);
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_no_retry(&h);
}

/// A gate that fails, before `run` returns or after, fails the quantum with its error and drops the stage's count
/// once: the stage does not run again, and it is abandoned with what is behind it.
#[test]
fn a_gate_taken_in_run_that_fails_fails_the_quantum_and_drops_the_count_once() {
    let error = StageError::Corrupt("the artifact would not read".into());
    for before_return in [true, false] {
        let h = Harness::new(1);
        let held = gates();
        let act = if before_return {
            HoldAct::FailAtOnce(error.clone())
        } else {
            HoldAct::Park(1, held.clone())
        };
        let mid = Holds::new(&h, 1, act);
        let graph = holding_chain(&h, mid.clone());
        let _ = graph.start(1, Vec::new(), Some(0));
        h.pump();
        if !before_return {
            assert_eq!(graph.live(), 1, "held");
            lock(&held).pop().unwrap().fail(error.clone());
            h.pump();
        }
        assert_eq!(mid.runs(), 1, "never run again");
        assert_eq!(h.ran(1), [0, 1]);
        assert_eq!(
            h.retired(1),
            [QuantumOutcome::Failed {
                stage: StageId(1),
                error: error.clone()
            }]
        );
        assert_eq!(h.abandoned(1), [1, 2], "abandoned once each");
        assert_eq!(hooks(&h, 1), [(0, false), (1, false)]);
        assert_eq!(graph.live(), 0);
        assert_no_retry(&h);
    }
}

/// A gate dropped unspent fails the quantum like any gate dropped.
#[test]
fn a_gate_taken_in_run_that_is_dropped_fails_the_quantum_and_drops_the_count_once() {
    for before_return in [true, false] {
        let h = Harness::new(1);
        let held = gates();
        let act = if before_return {
            HoldAct::DropAtOnce
        } else {
            HoldAct::Park(1, held.clone())
        };
        let mid = Holds::new(&h, 1, act);
        let graph = holding_chain(&h, mid.clone());
        let _ = graph.start(1, Vec::new(), Some(0));
        h.pump();
        if !before_return {
            assert_eq!(graph.live(), 1, "held");
            drop(lock(&held).pop().unwrap());
            h.pump();
        }
        assert_eq!(mid.runs(), 1);
        assert!(
            matches!(
                &h.retired(1)[..],
                [QuantumOutcome::Failed {
                    stage: StageId(1),
                    error: StageError::Fatal(_)
                }]
            ),
            "{:?}",
            h.retired(1)
        );
        assert_eq!(h.abandoned(1), [1, 2]);
        assert_eq!(graph.live(), 0);
        assert_no_retry(&h);
    }
}

/// A quantum killed while its stage is held stays live until the gate is spent; the release then ends the stage without
/// running it, the quantum retires as killed, and the stage is abandoned exactly once.
#[test]
fn a_gate_taken_in_run_and_released_after_a_kill_ends_the_stage_without_running_it() {
    let h = Harness::new(1);
    let held = gates();
    let mid = Holds::new(&h, 1, HoldAct::Park(1, held.clone()));
    let graph = holding_chain(&h, mid.clone());
    let kill = graph.core.kill.clone();
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    kill.store(true, Ordering::Release);
    h.pump();
    assert!(h.retired(1).is_empty(), "the gate keeps the quantum live");
    assert_eq!(graph.live(), 1);
    lock(&held).pop().unwrap().release();
    h.pump();
    assert_eq!(mid.runs(), 1, "not run again");
    assert_eq!(h.ran(1), [0, 1]);
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(h.abandoned(1), [1, 2], "abandoned once each");
    assert_eq!(hooks(&h, 1), [(0, false), (1, false)]);
    assert_eq!(graph.live(), 0);
    assert_no_retry(&h);
}

/// The kill is set by the stage's own run, which then holds: the quantum is killed already, and the release ends it.
#[test]
fn a_gate_taken_in_run_by_a_stage_that_killed_its_quantum_ends_it_at_the_release() {
    let h = Harness::new(1);
    let held = gates();
    let kill = KillSlot::default();
    let mid = Holds::new(&h, 1, HoldAct::KillThenPark(kill.clone(), held.clone()));
    let graph = holding_chain(&h, mid.clone());
    let _ = kill.set(graph.core.kill.clone());
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(graph.live(), 1);
    lock(&held).pop().unwrap().release();
    h.pump();
    assert_eq!(mid.runs(), 1);
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(h.abandoned(1), [1, 2]);
    assert_eq!(graph.live(), 0);
}

/// Once the graph's kill flag is set, spending its gate any way (release, `fail`, drop) ends the quantum as killed,
/// and the stage is abandoned once: the kill is noted whichever spend comes first.
#[test]
fn a_gate_taken_in_run_and_spent_after_a_kill_ends_the_quantum_as_killed() {
    for spend in ["release", "fail", "drop"] {
        let h = Harness::new(1);
        let held = gates();
        let mid = Holds::new(&h, 1, HoldAct::Park(1, held.clone()));
        let graph = holding_chain(&h, mid.clone());
        let kill = graph.core.kill.clone();
        let _ = graph.start(1, Vec::new(), Some(0));
        h.pump();
        kill.store(true, Ordering::Release);
        let gate = lock(&held).pop().unwrap();
        match spend {
            "release" => gate.release(),
            "fail" => gate.fail(StageError::Corrupt("the artifact would not read".into())),
            _ => drop(gate),
        }
        h.pump();
        assert_eq!(mid.runs(), 1, "{spend}: not run again");
        assert_eq!(h.retired(1), [QuantumOutcome::Killed], "{spend}");
        assert_eq!(h.abandoned(1), [1, 2], "{spend}: abandoned once each");
        assert_eq!(graph.live(), 0, "{spend}");
        assert_no_retry(&h);
    }
}

/// The same when the kill switch is set by the stage's own run, which then spends the gate before it returns.
#[test]
fn a_gate_taken_in_run_and_spent_in_a_run_that_killed_its_quantum_ends_it_as_killed() {
    for fail in [true, false] {
        let h = Harness::new(1);
        let kill = KillSlot::default();
        let act = if fail {
            HoldAct::KillThenFail(kill.clone())
        } else {
            HoldAct::KillThenDrop(kill.clone())
        };
        let mid = Holds::new(&h, 1, act);
        let graph = holding_chain(&h, mid.clone());
        let _ = kill.set(graph.core.kill.clone());
        let _ = graph.start(1, Vec::new(), Some(0));
        h.pump();
        assert_eq!(mid.runs(), 1);
        assert_eq!(h.retired(1), [QuantumOutcome::Killed], "fail: {fail}");
        assert_eq!(h.abandoned(1), [1, 2]);
        assert_eq!(graph.live(), 0);
    }
}

/// A gate taken in `pass_gate` ends the same way: `fail` and drop after a kill end the quantum as killed.
#[test]
fn a_gate_taken_in_pass_gate_and_failed_or_dropped_after_a_kill_ends_the_quantum_as_killed() {
    for fail in [true, false] {
        let h = Harness::new(1);
        let held = gates();
        let graph = h.gated_graph(
            &[(&[], Act::Cpu), (&[], Act::Cpu)],
            &[(0, 1, Submission)],
            &[GateAct::Pass, GateAct::Hold(held.clone())],
        );
        let kill = graph.core.kill.clone();
        let _ = graph.start(1, Vec::new(), Some(0));
        h.pump();
        kill.store(true, Ordering::Release);
        let gate = lock(&held).pop().unwrap();
        if fail {
            gate.fail(StageError::Corrupt("the artifact would not read".into()));
        } else {
            drop(gate);
        }
        h.pump();
        assert_eq!(h.retired(1), [QuantumOutcome::Killed], "fail: {fail}");
        assert_eq!(h.abandoned(1), [1], "fail: {fail}");
        assert_eq!(graph.live(), 0);
    }
}

/// `Retry` and `Held` are no failures: a gate failed with either fails the quantum with `Fatal` (the cause names which),
/// whether the gate was taken in `run` or in `pass_gate`.
#[test]
fn a_gate_failed_with_retry_or_held_fails_the_quantum_with_fatal() {
    for error in [StageError::Retry, StageError::Held] {
        for in_run in [true, false] {
            let h = Harness::new(1);
            let held = gates();
            let graph = if in_run {
                holding_chain(&h, Holds::new(&h, 1, HoldAct::Park(1, held.clone())))
            } else {
                h.gated_graph(
                    &[(&[], Act::Cpu), (&[], Act::Cpu), (&[], Act::Cpu)],
                    &[(0, 1, Submission), (1, 2, Submission)],
                    &[GateAct::Pass, GateAct::Hold(held.clone())],
                )
            };
            let _ = graph.start(1, Vec::new(), Some(0));
            h.pump();
            lock(&held).pop().unwrap().fail(error.clone());
            h.pump();
            assert!(
                matches!(
                    &h.retired(1)[..],
                    [QuantumOutcome::Failed {
                        stage: StageId(1),
                        error: StageError::Fatal(_)
                    }]
                ),
                "{error:?} in_run {in_run}: {:?}",
                h.retired(1)
            );
            assert_eq!(graph.live(), 0);
            assert_no_retry(&h);
        }
    }
}

/// A stage that took a gate and answered `Ok` has submitted timeline work and a host completion all the same: the
/// boundary joins its lane and the quantum waits for the completion before it ends as failed.
#[test]
fn a_gate_taken_in_run_with_ok_answered_still_joins_its_marker_and_waits_for_its_completion() {
    struct TakesAndSubmits {
        hand: Arc<HandLane>,
        token: Token,
        gates: Arc<Mutex<Vec<Gate>>>,
    }
    impl Stage<u64> for TakesAndSubmits {
        fn run(&self, _: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
            lock(&self.gates).push(cx.hold());
            let lane = cx.lane.expect("a lane stage");
            Ok(Submitted {
                marker: Some(Marker::new(self.hand.id, lane, self.hand.submit())),
                completion: Some(self.token.completion()),
            })
        }
    }
    let h = Harness::new(1);
    let held = gates();
    let token = Token::default();
    let mut spec = StageGraphSpec::new();
    spec.stage(StageSpec {
        name: "g",
        lanes: vec![LaneId(0)],
    });
    let log = h.log.clone();
    let stage = TakesAndSubmits {
        hand: h.hands[0].clone(),
        token: token.clone(),
        gates: held.clone(),
    };
    let graph = h
        .unattached(
            spec,
            vec![Arc::new(stage) as Arc<dyn Stage<u64>>],
            h.runtime.clone(),
            move |q, outcome| lock(&log).push(Event::Retired { q, outcome }),
        )
        .unwrap();
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    lock(&held).pop().unwrap().release();
    h.pump();
    assert!(
        h.retired(1).is_empty(),
        "its host completion is not ready: {:?}",
        h.retired(1)
    );
    token.fire();
    h.pump();
    assert!(
        h.retired(1).is_empty(),
        "its marker is not reached: the boundary joined its lane"
    );
    h.finish_lanes();
    h.pump();
    assert!(
        matches!(
            &h.retired(1)[..],
            [QuantumOutcome::Failed {
                stage: StageId(0),
                error: StageError::Fatal(_)
            }]
        ),
        "{:?}",
        h.retired(1)
    );
    assert_eq!(graph.live(), 0);
}

/// A stage that breaks the contract fails the quantum and is not run again; the gate it took stays valid, holds its
/// count, and is harmless to spend.
#[test]
fn a_gate_taken_in_run_by_a_stage_that_answers_anything_but_held_fails_the_quantum() {
    for (how, expect) in [
        (
            Broken::Ok,
            StageError::Fatal("a stage that took a gate in run did not answer Held".into()),
        ),
        (
            Broken::Retry,
            StageError::Fatal("a stage that took a gate in run did not answer Held".into()),
        ),
        (Broken::Corrupt, StageError::Corrupt("a bad packet".into())),
    ] {
        let h = Harness::new(1);
        let held = gates();
        let mid = Holds::new(&h, 1, HoldAct::Break(how, held.clone()));
        let graph = holding_chain(&h, mid.clone());
        let _ = graph.start(1, Vec::new(), Some(0));
        h.pump();
        assert_eq!(graph.live(), 1, "the gate holds the count");
        assert!(h.retired(1).is_empty());
        lock(&held).pop().unwrap().release();
        h.pump();
        assert_eq!(mid.runs(), 1, "never run again");
        assert_eq!(
            h.retired(1),
            [QuantumOutcome::Failed {
                stage: StageId(1),
                error: expect
            }]
        );
        // An `Ok` answer is a submission all the same, so only the stage behind it is abandoned.
        let abandoned: &[usize] = if matches!(how, Broken::Ok) {
            &[2]
        } else {
            &[1, 2]
        };
        assert_eq!(h.abandoned(1), abandoned);
        assert_eq!(graph.live(), 0);
        assert_no_retry(&h);
    }
}

/// A panic in `run` after the gate was taken, or a second gate in one run (a panic), fails the quantum with `Fatal`;
/// the first gate stays valid and harmless.
#[test]
fn a_gate_taken_in_run_by_a_stage_that_then_panics_fails_the_quantum_and_stays_harmless() {
    for how in [Broken::Panic, Broken::Twice] {
        let h = Harness::new(1);
        let held = gates();
        let mid = Holds::new(&h, 1, HoldAct::Break(how, held.clone()));
        let graph = holding_chain(&h, mid.clone());
        let _ = graph.start(1, Vec::new(), Some(0));
        h.pump();
        assert_eq!(graph.live(), 1, "the gate holds the count");
        lock(&held).pop().unwrap().release();
        h.pump();
        assert_eq!(mid.runs(), 1);
        assert!(
            matches!(
                &h.retired(1)[..],
                [QuantumOutcome::Failed {
                    stage: StageId(1),
                    error: StageError::Fatal(_)
                }]
            ),
            "{:?}",
            h.retired(1)
        );
        assert_eq!(graph.live(), 0);
        assert_no_retry(&h);
    }
}

/// A panic after the gate was taken and released from another thread before the panic: the end of the run drops the
/// count once and nothing publishes the stage.
#[test]
fn a_gate_released_by_a_stage_that_then_panics_fails_the_quantum_without_a_second_run() {
    struct ReleasesThenPanics;
    impl Stage<u64> for ReleasesThenPanics {
        fn run(&self, _: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
            cx.hold().release();
            panic!("the stage broke after it released its gate")
        }
    }
    let h = Harness::new(1);
    let graph = cpu_graph(
        &h,
        vec![Arc::new(ReleasesThenPanics), cpu_stage(&h, 1)],
        &[(0, 1)],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert!(
        matches!(
            &h.retired(1)[..],
            [QuantumOutcome::Failed {
                stage: StageId(0),
                error: StageError::Fatal(_)
            }]
        ),
        "{:?}",
        h.retired(1)
    );
    assert_eq!(h.abandoned(1), [1], "its successor, which never ran");
    assert_eq!(graph.live(), 0);
}

/// `Held` with no gate taken would hang the quantum: it fails instead.
#[test]
fn a_gate_never_taken_by_a_stage_that_answers_held_fails_the_quantum() {
    let h = Harness::new(1);
    let mid = Holds::new(&h, 1, HoldAct::HeldWithoutGate);
    let graph = holding_chain(&h, mid.clone());
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    assert_eq!(mid.runs(), 1);
    assert!(
        matches!(
            &h.retired(1)[..],
            [QuantumOutcome::Failed {
                stage: StageId(1),
                error: StageError::Fatal(_)
            }]
        ),
        "{:?}",
        h.retired(1)
    );
    assert_eq!(graph.live(), 0);
    assert_no_retry(&h);
}

/// Four stages hold in one quantum and are released from four threads at once; the join behind them runs once, after all.
#[test]
fn a_gate_taken_in_run_by_four_stages_and_released_from_four_threads_at_once_runs_each_once_more_and_the_join_once()
 {
    let h = Harness::new(1);
    let held = gates();
    let holders: Vec<Arc<Holds>> = (1..=4usize)
        .map(|id| Holds::new(&h, id, HoldAct::Park(1, held.clone())))
        .collect();
    let mut stages = vec![cpu_stage(&h, 0)];
    stages.extend(holders.iter().map(|s| s.clone() as Arc<dyn Stage<u64>>));
    stages.push(cpu_stage(&h, 5));
    let graph = cpu_graph(
        &h,
        stages,
        &[
            (0, 1),
            (0, 2),
            (0, 3),
            (0, 4),
            (1, 5),
            (2, 5),
            (3, 5),
            (4, 5),
        ],
    );
    let _ = graph.start(1, Vec::new(), Some(0));
    h.pump();
    let taken: Vec<Gate> = lock(&held).drain(..).collect();
    assert_eq!(taken.len(), 4);
    assert!(h.retired(1).is_empty(), "four gates keep the quantum live");
    let released = Arc::new(Barrier::new(taken.len()));
    let threads: Vec<_> = taken
        .into_iter()
        .map(|gate| {
            let released = released.clone();
            std::thread::spawn(move || {
                released.wait();
                gate.release();
            })
        })
        .collect();
    for thread in threads {
        thread.join().unwrap();
    }
    h.pump();
    let mut ran = h.ran(1);
    ran.sort_unstable();
    assert_eq!(
        ran,
        [0, 1, 1, 2, 2, 3, 3, 4, 4, 5],
        "each holder twice, the join once"
    );
    assert!(holders.iter().all(|s| s.runs() == 2));
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_no_retry(&h);
}

/// The release races the end of the run, both on their own threads with nothing between them: the stage is run once
/// more whichever comes first (the deterministic cases above pin each order; this one lets the scheduler pick).
#[test]
fn a_gate_taken_in_run_released_by_a_racing_thread_runs_the_stage_once_more_whoever_is_first() {
    struct Races {
        runs: AtomicU32,
        start: Arc<Barrier>,
        releaser: Mutex<Option<std::thread::JoinHandle<()>>>,
    }
    impl Stage<u64> for Races {
        fn run(&self, _: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
            if self.runs.fetch_add(1, Ordering::AcqRel) > 0 {
                return Ok(Submitted::done());
            }
            let gate = cx.hold();
            let start = self.start.clone();
            *lock(&self.releaser) = Some(std::thread::spawn(move || {
                start.wait();
                gate.release();
            }));
            self.start.wait();
            Err(StageError::Held)
        }
    }
    let rounds = if cfg!(miri) { 3 } else { 300 };
    for round in 0..rounds {
        let h = Harness::new(1);
        let stage = Arc::new(Races {
            runs: AtomicU32::new(0),
            start: Arc::new(Barrier::new(2)),
            releaser: Mutex::default(),
        });
        let graph = cpu_graph(&h, vec![stage.clone(), cpu_stage(&h, 1)], &[(0, 1)]);
        let _ = graph.start(round, Vec::new(), Some(0));
        h.pump();
        lock(&stage.releaser).take().unwrap().join().unwrap();
        h.pump();
        assert_eq!(stage.runs.load(Ordering::Acquire), 2, "round {round}");
        assert_eq!(h.ran(round), [1], "the successor ran once");
        assert_eq!(
            h.retired(round),
            [QuantumOutcome::Completed],
            "round {round}"
        );
        assert_eq!(graph.live(), 0);
    }
}

#[test]
fn a_graph_with_more_than_65536_stages_builds_and_runs_to_its_sink() {
    const STAGES: usize = 65_537;
    const SINK: usize = STAGES - 1;

    struct Noop(Arc<AtomicUsize>);
    impl Stage<u64> for Noop {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            self.0.fetch_add(1, Ordering::Relaxed);
            Ok(Submitted::done())
        }
    }

    type TimelineSeen = Arc<Mutex<Vec<(u64, StageId, Option<LaneId>, Vec<(u16, u64)>)>>>;

    struct TimelineStage {
        hands: Vec<Arc<HandLane>>,
        seen: TimelineSeen,
    }
    impl Stage<u64> for TimelineStage {
        fn run(&self, q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
            let waits = cx.waits.iter().map(|m| (m.lane.0, m.value)).collect();
            lock(&self.seen).push((*q, cx.stage, cx.lane, waits));
            let lane = cx.lane.expect("the stage names lanes");
            let hand = &self.hands[usize::from(lane.0)];
            Ok(Submitted::marker(Marker::new(hand.id, lane, hand.submit())))
        }
    }

    // Fixed placement over 3 lanes: 65_536 % 3 == 1, whereas (65_536 as u16) % 3 == 0.
    let h = Harness::fixed(3, |stage| stage);
    let mut spec = h.spec();
    for i in 0..STAGES {
        let lanes = if i == 0 || i == SINK {
            vec![LaneId(0), LaneId(1), LaneId(2)]
        } else {
            Vec::new()
        };
        let id = spec.stage(StageSpec {
            name: if i == SINK { "sink" } else { "step" },
            lanes,
        });
        assert_eq!(id, StageId(i));
    }
    for i in 0..SINK {
        spec.edge(StageId(i), StageId(i + 1), Submission).unwrap();
    }
    assert_eq!(spec.validate(), Ok(()));

    let ran_steps = Arc::new(AtomicUsize::new(0));
    let noop: Arc<dyn Stage<u64>> = Arc::new(Noop(ran_steps.clone()));
    let seen = Arc::new(Mutex::new(Vec::new()));
    let timeline: Arc<dyn Stage<u64>> = Arc::new(TimelineStage {
        hands: h.hands.clone(),
        seen: seen.clone(),
    });
    let mut impls: Vec<Arc<dyn Stage<u64>>> = vec![noop; STAGES];
    impls[0] = timeline.clone();
    impls[SINK] = timeline;
    let log = h.log.clone();
    let graph = h
        .unattached(spec, impls, h.runtime.clone(), move |q, outcome| {
            lock(&log).push(Event::Retired { q, outcome });
        })
        .unwrap();

    // q2's root (stage 0, LaneId(0)) waits on q1's sink (stage 65_536, LaneId(1)).
    let q1 = graph.start(1, Vec::new(), Some(0)).unwrap();
    let edge = ExternalEdge {
        from: q1.clone(),
        from_stage: StageId(SINK),
        to_stage: StageId(0),
        kind: Submission,
    };
    let q2 = graph.start(2, [edge], Some(0)).unwrap();
    drop((q1, q2));
    h.pump();
    h.finish_lanes();
    h.pump();

    assert_eq!(ran_steps.load(Ordering::Acquire), 2 * (STAGES - 2));
    let sink_lane = LaneId((SINK % 3) as u16);
    assert_eq!(sink_lane, LaneId(1));
    assert_eq!(
        *lock(&seen),
        [
            (1, StageId(0), Some(LaneId(0)), vec![]),
            (1, StageId(SINK), Some(sink_lane), vec![(0, 1)]),
            (2, StageId(0), Some(LaneId(0)), vec![(1, 1)]),
            (2, StageId(SINK), Some(sink_lane), vec![(0, 2)]),
        ],
        "StageId(65536) ran on LaneId(1) (not truncated to 0) and delivered its external marker"
    );
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn an_edge_naming_a_missing_stage_is_refused() {
    let mut empty = StageGraphSpec::new();
    assert_eq!(
        empty.edge(StageId(0), StageId(0), Submission).unwrap_err(),
        GraphError::UnknownStage(StageId(0))
    );
    assert!(empty.edges().is_empty());

    let mut spec = StageGraphSpec::new();
    let a = spec.stage(StageSpec {
        name: "a",
        lanes: Vec::new(),
    });
    let b = spec.stage(StageSpec {
        name: "b",
        lanes: Vec::new(),
    });
    assert_eq!(
        spec.edge(StageId(2), b, Submission).unwrap_err(),
        GraphError::UnknownStage(StageId(2))
    );
    assert_eq!(
        spec.edge(StageId(usize::MAX), b, Completion).unwrap_err(),
        GraphError::UnknownStage(StageId(usize::MAX))
    );
    assert_eq!(
        spec.edge(a, StageId(2), Submission).unwrap_err(),
        GraphError::UnknownStage(StageId(2))
    );
    assert_eq!(
        spec.edge(a, StageId(usize::MAX), Completion).unwrap_err(),
        GraphError::UnknownStage(StageId(usize::MAX))
    );
    assert_eq!(
        spec.edge(StageId(7), StageId(9), Submission).unwrap_err(),
        GraphError::UnknownStage(StageId(7))
    );
    assert!(spec.edges().is_empty(), "no refused edge is recorded");

    spec.edge(a, b, Submission).unwrap();
    assert_eq!(spec.validate(), Ok(()));

    // Defense in depth: validation also refuses unknown stage ids without panicking.
    let mut bad_from = spec.clone();
    bad_from.edges.push((StageId(9), a, Submission));
    assert_eq!(
        bad_from.validate(),
        Err(GraphError::UnknownStage(StageId(9)))
    );
    let mut bad_to = spec.clone();
    bad_to.edges.push((a, StageId(usize::MAX), Submission));
    assert_eq!(
        bad_to.validate(),
        Err(GraphError::UnknownStage(StageId(usize::MAX)))
    );
}

#[test]
fn start_refuses_an_external_edge_naming_a_missing_stage_and_hands_the_quantum_back() {
    let h = Harness::new(1);
    let upstream = h.graph(&[(&[], Act::Cpu), (&[], Act::Cpu)], &[(0, 1, Submission)]);
    let downstream = h.graph(&[(&[], Act::Cpu)], &[]);
    let up = upstream.start(1, Vec::new(), Some(0)).unwrap();

    let bad_to = downstream
        .start(
            99,
            [ExternalEdge {
                from: up.clone(),
                from_stage: StageId(0),
                to_stage: StageId(1),
                kind: Submission,
            }],
            Some(0),
        )
        .unwrap_err();
    assert_eq!(bad_to.quantum, 99);
    assert_eq!(bad_to.error, GraphError::UnknownStage(StageId(1)));
    assert_eq!(downstream.live(), 0);

    let bad_from = downstream
        .start(
            100,
            [ExternalEdge {
                from: up.clone(),
                from_stage: StageId(2),
                to_stage: StageId(0),
                kind: Submission,
            }],
            Some(0),
        )
        .unwrap_err();
    assert_eq!(bad_from.quantum, 100);
    assert_eq!(bad_from.error, GraphError::UnknownStage(StageId(2)));
    assert_eq!(downstream.live(), 0);

    // A valid edge followed by an invalid one rolls back the earlier pin cleanly.
    let rolled_back = downstream
        .start(
            101,
            [
                ExternalEdge {
                    from: up.clone(),
                    from_stage: StageId(1),
                    to_stage: StageId(0),
                    kind: Submission,
                },
                ExternalEdge {
                    from: up.clone(),
                    from_stage: StageId(0),
                    to_stage: StageId(usize::MAX),
                    kind: Submission,
                },
            ],
            Some(0),
        )
        .unwrap_err();
    assert_eq!(rolled_back.quantum, 101);
    assert_eq!(
        rolled_back.error,
        GraphError::UnknownStage(StageId(usize::MAX))
    );
    assert_eq!(downstream.live(), 0);

    drop(up);
    h.pump();
    assert_eq!(
        h.retired(1),
        [QuantumOutcome::Completed],
        "no refused start leaked a pin on the upstream quantum"
    );
    assert_eq!(upstream.live(), 0);

    // The pooled run returned after refusal starts a valid quantum cleanly.
    let _ = downstream.start(2, Vec::new(), Some(0)).unwrap();
    h.pump();
    assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
    assert_eq!(downstream.live(), 0);
}

#[test]
fn wide_stage_ids_survive_cycles_failures_and_hook_panics() {
    const STAGES: usize = 65_537;
    const LAST: usize = STAGES - 1;

    // 1. Cycle reporting past u16::MAX.
    let mut cyclic = StageGraphSpec::new();
    for _ in 0..STAGES {
        cyclic.stage(StageSpec {
            name: "s",
            lanes: Vec::new(),
        });
    }
    cyclic
        .edge(StageId(LAST), StageId(LAST), Submission)
        .unwrap();
    assert_eq!(
        cyclic.validate(),
        Err(GraphError::Cycle(vec![StageId(LAST)]))
    );

    struct Noop;
    impl Stage<u64> for Noop {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            Ok(Submitted::done())
        }
    }
    struct Fails;
    impl Stage<u64> for Fails {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            Err(StageError::Corrupt("wide failure".into()))
        }
    }
    struct AbandonedPanics(Arc<AtomicBool>);
    impl Stage<u64> for AbandonedPanics {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            Ok(Submitted::done())
        }
        fn abandoned(&self, _: &u64, _: Option<&dyn Timeline>) {
            self.0.store(true, Ordering::Release);
            panic!("abandoned panic at 65536");
        }
    }
    struct RetiredPanics;
    impl Stage<u64> for RetiredPanics {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            Ok(Submitted::done())
        }
        fn retired(&self, _: &u64, _: bool) {
            panic!("retired panic at 65536");
        }
    }

    // Helper: 0 -> LAST, and LAST -> 1..LAST so only stages 0 and LAST run when LAST fails,
    // or 0 -> 1..=LAST for a 1-frame kill at stage 0 or star run to LAST.
    let make_spec = |star_from_zero: bool| {
        let mut spec = StageGraphSpec::new();
        for _ in 0..STAGES {
            spec.stage(StageSpec {
                name: "s",
                lanes: Vec::new(),
            });
        }
        if star_from_zero {
            for i in 1..STAGES {
                spec.edge(StageId(0), StageId(i), Submission).unwrap();
            }
        } else {
            spec.edge(StageId(0), StageId(LAST), Submission).unwrap();
            for i in 1..LAST {
                spec.edge(StageId(LAST), StageId(i), Submission).unwrap();
            }
        }
        spec
    };

    // 2. Stage failure at StageId(65_536) reports StageId(65_536).
    {
        let h = Harness::new(1);
        let noop: Arc<dyn Stage<u64>> = Arc::new(Noop);
        let mut impls: Vec<Arc<dyn Stage<u64>>> = vec![noop; LAST];
        impls.push(Arc::new(Fails));
        let log = h.log.clone();
        let graph = h
            .unattached(make_spec(false), impls, h.runtime.clone(), move |q, o| {
                lock(&log).push(Event::Retired { q, outcome: o });
            })
            .unwrap();
        let _ = graph.start(1, Vec::new(), Some(0)).unwrap();
        h.pump();
        assert_eq!(
            h.retired(1),
            [QuantumOutcome::Failed {
                stage: StageId(LAST),
                error: StageError::Corrupt("wide failure".into()),
            }]
        );
    }

    // 3. Abandoned hook at StageId(65_536) runs on a killed quantum and its panic is contained.
    {
        let h = Harness::new(1);
        let ran = Arc::new(AtomicBool::new(false));
        let noop: Arc<dyn Stage<u64>> = Arc::new(Noop);
        let mut impls: Vec<Arc<dyn Stage<u64>>> = vec![noop; LAST];
        impls.push(Arc::new(AbandonedPanics(ran.clone())));
        let log = h.log.clone();
        let graph = h
            .unattached(make_spec(true), impls, h.runtime.clone(), move |q, o| {
                lock(&log).push(Event::Retired { q, outcome: o });
            })
            .unwrap();
        let _ = graph.start(1, Vec::new(), Some(0)).unwrap();
        graph.kill_all_and_complete();
        h.pump();
        assert!(
            ran.load(Ordering::Acquire),
            "abandoned ran at StageId(65536)"
        );
        assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    }

    // 4. Retired hook panic at StageId(65_536) reports StageId(65_536).
    {
        let h = Harness::new(1);
        let noop: Arc<dyn Stage<u64>> = Arc::new(Noop);
        let mut impls: Vec<Arc<dyn Stage<u64>>> = vec![noop; LAST];
        impls.push(Arc::new(RetiredPanics));
        let log = h.log.clone();
        let graph = h
            .unattached(make_spec(true), impls, h.runtime.clone(), move |q, o| {
                lock(&log).push(Event::Retired { q, outcome: o });
            })
            .unwrap();
        let _ = graph.start(1, Vec::new(), Some(0)).unwrap();
        h.pump();
        assert!(
            matches!(
                &h.retired(1)[..],
                [QuantumOutcome::Failed {
                    stage: StageId(LAST),
                    error: StageError::Fatal(_),
                }]
            ),
            "{:?}",
            h.retired(1)
        );
    }
}

/// Upstream stage that marks arrival right before submission or abandonment releases external waiters.
struct UpstreamArrivalStage {
    id: usize,
    probe: Probe,
    arrivals: Option<Arc<AtomicUsize>>,
}

impl Stage<u64> for UpstreamArrivalStage {
    fn run(&self, q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        let result = self.probe.run(q, cx);
        if result.is_ok()
            && let Some(arrivals) = &self.arrivals
        {
            arrivals.fetch_add(1, Ordering::Release);
        }
        result
    }

    fn pass_gate(&self, q: &u64, gate: GateRef<'_>) -> bool {
        lock(&self.probe.log).push(Event::Gated {
            q: *q,
            stage: self.id,
        });
        match &self.probe.gate {
            GateAct::Pass => true,
            GateAct::Hold(gates) => {
                lock(gates).push(gate.hold());
                false
            }
            GateAct::Panic => panic!("the gate broke"),
            GateAct::HoldNothing => false,
            GateAct::DropIt => {
                drop(gate.hold());
                false
            }
            GateAct::SeesArmed(_) => true,
        }
    }

    fn abandoned(&self, q: &u64, _home: Option<&dyn Timeline>) {
        lock(&self.probe.log).push(Event::Abandoned {
            q: *q,
            stage: self.id,
        });
        if let Some(arrivals) = &self.arrivals {
            arrivals.fetch_add(1, Ordering::Release);
        }
    }
}

/// Downstream stage whose `abandoned` hook asserts directly that every expected external edge has already arrived.
struct DownstreamArrivalCheckStage {
    id: usize,
    probe: Probe,
    arrivals: Arc<AtomicUsize>,
    expected_arrivals: usize,
    expected_completed_on_lane0: u64,
    premature: Arc<AtomicUsize>,
    verified: Arc<AtomicUsize>,
}

impl Stage<u64> for DownstreamArrivalCheckStage {
    fn run(&self, q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        self.probe.run(q, cx)
    }

    fn pass_gate(&self, q: &u64, gate: GateRef<'_>) -> bool {
        lock(&self.probe.log).push(Event::Gated {
            q: *q,
            stage: self.id,
        });
        match &self.probe.gate {
            GateAct::Pass => true,
            GateAct::Hold(gates) => {
                lock(gates).push(gate.hold());
                false
            }
            GateAct::Panic => panic!("the gate broke"),
            GateAct::HoldNothing => false,
            GateAct::DropIt => {
                drop(gate.hold());
                false
            }
            GateAct::SeesArmed(_) => true,
        }
    }

    fn abandoned(&self, q: &u64, _home: Option<&dyn Timeline>) {
        lock(&self.probe.log).push(Event::Abandoned {
            q: *q,
            stage: self.id,
        });
        let seen = self.arrivals.load(Ordering::Acquire);
        let completed = self.probe.hands.first().map_or(0, |hand| hand.completed());
        if seen < self.expected_arrivals || completed < self.expected_completed_on_lane0 {
            self.premature.fetch_add(1, Ordering::AcqRel);
        }
        assert_eq!(
            seen, self.expected_arrivals,
            "abandoned ran on stage {} before all {} external edges arrived (saw {seen})",
            self.id, self.expected_arrivals
        );
        assert!(
            completed >= self.expected_completed_on_lane0,
            "abandoned ran on stage {} before lane 0 reached marker {} (saw {completed})",
            self.id,
            self.expected_completed_on_lane0
        );
        self.verified.fetch_add(1, Ordering::AcqRel);
    }
}

#[allow(clippy::type_complexity)]
fn build_upstream_graph(
    h: &Harness,
    stages: &[(&[u16], Act, GateAct, Option<Arc<AtomicUsize>>)],
    edges: &[(usize, usize, EdgeKind)],
) -> Arc<StageGraph<u64>> {
    let mut spec = h.spec();
    let mut impls: Vec<Arc<dyn Stage<u64>>> = Vec::new();
    for (i, (lanes, act, gate, arrivals)) in stages.iter().enumerate() {
        spec.stage(StageSpec {
            name: "up",
            lanes: lanes.iter().map(|&l| LaneId(l)).collect(),
        });
        impls.push(Arc::new(UpstreamArrivalStage {
            id: i,
            probe: Probe {
                act: act.clone(),
                gate: gate.clone(),
                log: h.log.clone(),
                hands: h.hands.clone(),
            },
            arrivals: arrivals.clone(),
        }));
    }
    for &(from, to, kind) in edges {
        spec.edge(StageId(from), StageId(to), kind).unwrap();
    }
    let log = h.log.clone();
    h.unattached(spec, impls, h.runtime.clone(), move |q, outcome| {
        lock(&log).push(Event::Retired { q, outcome });
    })
    .unwrap()
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn build_downstream_check_graph(
    h: &Harness,
    stages: &[(&[u16], Act, GateAct)],
    edges: &[(usize, usize, EdgeKind)],
    arrivals: &Arc<AtomicUsize>,
    expected_arrivals: usize,
    expected_completed_on_lane0: u64,
    premature: &Arc<AtomicUsize>,
    verified: &Arc<AtomicUsize>,
) -> Arc<StageGraph<u64>> {
    let mut spec = h.spec();
    let mut impls: Vec<Arc<dyn Stage<u64>>> = Vec::new();
    for (i, (lanes, act, gate)) in stages.iter().enumerate() {
        spec.stage(StageSpec {
            name: "down",
            lanes: lanes.iter().map(|&l| LaneId(l)).collect(),
        });
        impls.push(Arc::new(DownstreamArrivalCheckStage {
            id: i,
            probe: Probe {
                act: act.clone(),
                gate: gate.clone(),
                log: h.log.clone(),
                hands: h.hands.clone(),
            },
            arrivals: arrivals.clone(),
            expected_arrivals,
            expected_completed_on_lane0,
            premature: premature.clone(),
            verified: verified.clone(),
        }));
    }
    for &(from, to, kind) in edges {
        spec.edge(StageId(from), StageId(to), kind).unwrap();
    }
    let log = h.log.clone();
    h.unattached(spec, impls, h.runtime.clone(), move |q, outcome| {
        lock(&log).push(Event::Retired { q, outcome });
    })
    .unwrap()
}

/// While an `ExternalEdge` targeting a quantum is still outstanding, none of that quantum's `Stage::abandoned`
/// hooks run -- whether the quantum is pre-killed, killed mid-flight, or fails in an earlier stage.
#[test]
fn abandoned_waits_for_outstanding_external_edge_when_killed_or_failing_early() {
    // 1. Pre-killed and mid-flight killed target quanta.
    {
        let h = Harness::new(1);
        let up_gates = gates();
        let arrivals = Arc::new(AtomicUsize::new(0));
        let premature = Arc::new(AtomicUsize::new(0));
        let verified = Arc::new(AtomicUsize::new(0));

        let up = build_upstream_graph(
            &h,
            &[(
                &[],
                Act::Cpu,
                GateAct::Hold(up_gates.clone()),
                Some(arrivals.clone()),
            )],
            &[],
        );
        let down = build_downstream_check_graph(
            &h,
            &[
                (&[], Act::Cpu, GateAct::Pass),
                (&[], Act::Cpu, GateAct::Pass),
            ],
            &[(0, 1, Submission)],
            &arrivals,
            1,
            0,
            &premature,
            &verified,
        );

        let u_ref = up.start(1, Vec::new(), Some(0)).unwrap();
        let edge_for_pre_killed = ExternalEdge {
            from: u_ref.clone(),
            from_stage: StageId(0),
            to_stage: StageId(1),
            kind: Submission,
        };
        let edge_for_mid_killed = ExternalEdge {
            from: u_ref,
            from_stage: StageId(0),
            to_stage: StageId(1),
            kind: Submission,
        };

        // Mid-flight killed quantum: stage 0 runs and submits, then the kill lands before the external edge arrives.
        let _ = down.start(20, [edge_for_mid_killed], Some(0)).unwrap();
        h.pump();
        assert_eq!(h.ran(20), vec![0]);
        // Pre-killed quantum: started before the kill, its stage 0 is skipped, and stage 1 waits on the external edge.
        let _ = down.start(10, [edge_for_pre_killed], Some(0)).unwrap();
        down.kill_all_and_complete();
        h.pump();
        assert_eq!(h.ran(10), Vec::<usize>::new());

        // Lattice is drained while upstream is still held at its gate: ZERO abandoned hooks may have run.
        assert_eq!(arrivals.load(Ordering::Acquire), 0);
        assert!(
            h.abandoned(10).is_empty(),
            "pre-killed quantum abandoned while external edge was outstanding"
        );
        assert!(
            h.abandoned(20).is_empty(),
            "mid-flight killed quantum abandoned while external edge was outstanding"
        );
        assert_eq!(down.live(), 2);
        assert_eq!(premature.load(Ordering::Acquire), 0);
        assert_eq!(verified.load(Ordering::Acquire), 0);

        // Release upstream gate so the external edge arrives.
        lock(&up_gates).pop().unwrap().release();
        h.pump();

        assert_eq!(arrivals.load(Ordering::Acquire), 1);
        assert_eq!(premature.load(Ordering::Acquire), 0);
        assert_eq!(verified.load(Ordering::Acquire), 3);
        assert_eq!(h.abandoned(10), [0, 1]);
        assert_eq!(h.abandoned(20), [1]);
        assert_eq!(h.retired(10), [QuantumOutcome::Killed]);
        assert_eq!(h.retired(20), [QuantumOutcome::Killed]);
        assert_eq!(down.live(), 0);
        assert_eq!(up.live(), 0);
    }

    // 2. Early stage fails while external edge targeting a later stage is still outstanding.
    {
        let h = Harness::new(1);
        let up_gates = gates();
        let arrivals = Arc::new(AtomicUsize::new(0));
        let premature = Arc::new(AtomicUsize::new(0));
        let verified = Arc::new(AtomicUsize::new(0));

        let up = build_upstream_graph(
            &h,
            &[(
                &[],
                Act::Cpu,
                GateAct::Hold(up_gates.clone()),
                Some(arrivals.clone()),
            )],
            &[],
        );
        let down = build_downstream_check_graph(
            &h,
            &[
                (&[], Act::Fail, GateAct::Pass),
                (&[], Act::Cpu, GateAct::Pass),
            ],
            &[(0, 1, Submission)],
            &arrivals,
            1,
            0,
            &premature,
            &verified,
        );

        let u_ref = up.start(1, Vec::new(), Some(0)).unwrap();
        let edge = ExternalEdge {
            from: u_ref,
            from_stage: StageId(0),
            to_stage: StageId(1),
            kind: Submission,
        };
        let _ = down.start(30, [edge], Some(0)).unwrap();

        h.pump();
        assert_eq!(h.ran(30), [0]);
        assert_eq!(arrivals.load(Ordering::Acquire), 0);
        assert!(
            h.abandoned(30).is_empty(),
            "failed quantum abandoned while external edge was outstanding"
        );
        assert_eq!(down.live(), 1);
        assert_eq!(premature.load(Ordering::Acquire), 0);
        assert_eq!(verified.load(Ordering::Acquire), 0);

        lock(&up_gates).pop().unwrap().release();
        h.pump();

        assert_eq!(arrivals.load(Ordering::Acquire), 1);
        assert_eq!(premature.load(Ordering::Acquire), 0);
        assert_eq!(verified.load(Ordering::Acquire), 2);
        assert_eq!(h.abandoned(30), [0, 1]);
        assert_eq!(
            h.retired(30),
            [QuantumOutcome::Failed {
                stage: StageId(0),
                error: StageError::Corrupt("a bad packet".into()),
            }]
        );
        assert_eq!(down.live(), 0);
        assert_eq!(up.live(), 0);
    }
}

/// `Stage::abandoned` runs strictly after the upstream external edge arrives -- whether the upstream stage submits
/// normally, is killed, or fails and is abandoned -- and for `EdgeKind::Completion`, waits for upstream marker
/// completion when the target fails without being killed, while running immediately after arrival/cancellation
/// without waiting for unreached upstream markers when the target is killed mid-flight or already halted at arrival.
#[test]
fn abandoned_runs_strictly_after_upstream_arrival_on_submit_completion_kill_and_failure() {
    // 1. Normal upstream submission (`EdgeKind::Submission`).
    {
        let h = Harness::new(1);
        let up_gates = gates();
        let arrivals = Arc::new(AtomicUsize::new(0));
        let premature = Arc::new(AtomicUsize::new(0));
        let verified = Arc::new(AtomicUsize::new(0));

        let up = build_upstream_graph(
            &h,
            &[(
                &[0],
                Act::Submit,
                GateAct::Hold(up_gates.clone()),
                Some(arrivals.clone()),
            )],
            &[],
        );
        let down = build_downstream_check_graph(
            &h,
            &[(&[], Act::Cpu, GateAct::Pass)],
            &[],
            &arrivals,
            1,
            0,
            &premature,
            &verified,
        );

        let u_ref = up.start(1, Vec::new(), Some(0)).unwrap();
        let _ = down
            .start(
                2,
                [ExternalEdge {
                    from: u_ref,
                    from_stage: StageId(0),
                    to_stage: StageId(0),
                    kind: Submission,
                }],
                Some(0),
            )
            .unwrap();
        down.kill_all_and_complete();

        h.pump();
        assert!(h.abandoned(2).is_empty());

        lock(&up_gates).pop().unwrap().release();
        h.pump();

        assert_eq!(premature.load(Ordering::Acquire), 0);
        assert_eq!(verified.load(Ordering::Acquire), 1);
        assert_eq!(h.abandoned(2), [0]);
        let events = h.events();
        let up_ran = events
            .iter()
            .position(|e| matches!(e, Event::Ran { q: 1, stage: 0, .. }))
            .unwrap();
        let down_abandoned = events
            .iter()
            .position(|e| matches!(e, Event::Abandoned { q: 2, stage: 0 }))
            .unwrap();
        assert!(up_ran < down_abandoned, "{events:?}");

        h.finish_lanes();
        h.pump();
        assert_eq!(up.live(), 0);
        assert_eq!(down.live(), 0);
    }

    // 2. Upstream completion (`EdgeKind::Completion`) when downstream fails early after upstream submitted.
    {
        let h = Harness::new(1);
        let down_gates = gates();
        let arrivals = Arc::new(AtomicUsize::new(0));
        let premature = Arc::new(AtomicUsize::new(0));
        let verified = Arc::new(AtomicUsize::new(0));

        let up = build_upstream_graph(
            &h,
            &[(&[0], Act::Submit, GateAct::Pass, Some(arrivals.clone()))],
            &[],
        );
        let down = build_downstream_check_graph(
            &h,
            &[
                (&[], Act::Fail, GateAct::Hold(down_gates.clone())),
                (&[], Act::Cpu, GateAct::Pass),
            ],
            &[(0, 1, Submission)],
            &arrivals,
            1,
            1,
            &premature,
            &verified,
        );

        let u_ref = up.start(1, Vec::new(), Some(0)).unwrap();
        let _ = down
            .start(
                2,
                [ExternalEdge {
                    from: u_ref,
                    from_stage: StageId(0),
                    to_stage: StageId(1),
                    kind: Completion,
                }],
                Some(0),
            )
            .unwrap();

        // Upstream submits marker 1 on lane 0 while downstream is still unhalted, arming the completion edge.
        h.pump();
        assert_eq!(arrivals.load(Ordering::Acquire), 1);
        assert_eq!(h.hands[0].completed(), 0);

        // Now downstream stage 0 runs and fails, but its abandoned hooks must still wait for lane 0 marker 1.
        lock(&down_gates).pop().unwrap().release();
        h.pump();
        assert_eq!(h.ran(2), [0]);
        assert!(
            h.abandoned(2).is_empty(),
            "abandoned ran before external completion edge marker completed"
        );
        assert_eq!(down.live(), 1);
        assert_eq!(premature.load(Ordering::Acquire), 0);

        h.hands[0].finish();
        h.pump();
        assert_eq!(premature.load(Ordering::Acquire), 0);
        assert_eq!(verified.load(Ordering::Acquire), 2);
        assert_eq!(h.abandoned(2), [0, 1]);
        assert_eq!(up.live(), 0);
        assert_eq!(down.live(), 0);
    }

    // 2b. Target killed mid-flight after an `EdgeKind::Completion` edge armed its killable marker frame:
    // a killed frame leaves the pool's heap at its next visit, so `abandoned` runs after upstream submission
    // without waiting for the unreached upstream marker (while retirement still covers that marker).
    {
        let h = Harness::new(1);
        let arrivals = Arc::new(AtomicUsize::new(0));
        let premature = Arc::new(AtomicUsize::new(0));
        let verified = Arc::new(AtomicUsize::new(0));

        let up = build_upstream_graph(
            &h,
            &[(&[0], Act::Submit, GateAct::Pass, Some(arrivals.clone()))],
            &[],
        );
        let down = build_downstream_check_graph(
            &h,
            &[
                (&[], Act::Cpu, GateAct::Pass),
                (&[], Act::Cpu, GateAct::Pass),
            ],
            &[(0, 1, Submission)],
            &arrivals,
            1,
            0,
            &premature,
            &verified,
        );

        let u_ref = up.start(1, Vec::new(), Some(0)).unwrap();
        let kill_down = down.core.kill.clone();
        let _ = down
            .start(
                2,
                [ExternalEdge {
                    from: u_ref,
                    from_stage: StageId(0),
                    to_stage: StageId(1),
                    kind: Completion,
                }],
                Some(0),
            )
            .unwrap();

        // Upstream submits marker 1 on lane 0 while downstream is unhalted, arming the killable marker frame.
        // Downstream stage 0 finishes, leaving only that armed completion marker frame holding downstream live.
        h.pump();
        assert_eq!(arrivals.load(Ordering::Acquire), 1);
        assert_eq!(h.hands[0].completed(), 0);
        assert_eq!(h.ran(2), [0]);
        assert!(h.abandoned(2).is_empty());
        assert_eq!(down.live(), 1);

        // Kill downstream mid-flight while lane 0 marker 1 is still unreached: the killable marker frame is
        // canceled immediately and `abandoned` runs on stage 1 without waiting for lane 0 to finish.
        kill_down.store(true, Ordering::Release);
        h.pump();
        assert_eq!(h.hands[0].completed(), 0);
        assert_eq!(arrivals.load(Ordering::Acquire), 1);
        assert_eq!(premature.load(Ordering::Acquire), 0);
        assert_eq!(verified.load(Ordering::Acquire), 1);
        assert_eq!(h.abandoned(2), [1]);
        assert!(
            h.retired(2).is_empty(),
            "retirement boundary still waits for the upstream marker taken over at quiesce"
        );
        assert_eq!(down.live(), 1);

        h.hands[0].finish();
        h.pump();
        assert_eq!(h.retired(2), [QuantumOutcome::Killed]);
        assert_eq!(up.live(), 0);
        assert_eq!(down.live(), 0);
    }

    // 2c. Pre-killed target with an `EdgeKind::Completion` edge: `abandoned` still waits for upstream submission
    // arrival, then skips marker frames altogether and runs without waiting for the unreached upstream marker.
    {
        let h = Harness::new(1);
        let up_gates = gates();
        let arrivals = Arc::new(AtomicUsize::new(0));
        let premature = Arc::new(AtomicUsize::new(0));
        let verified = Arc::new(AtomicUsize::new(0));

        let up = build_upstream_graph(
            &h,
            &[(
                &[0],
                Act::Submit,
                GateAct::Hold(up_gates.clone()),
                Some(arrivals.clone()),
            )],
            &[],
        );
        let down = build_downstream_check_graph(
            &h,
            &[(&[], Act::Cpu, GateAct::Pass)],
            &[],
            &arrivals,
            1,
            0,
            &premature,
            &verified,
        );

        let u_ref = up.start(1, Vec::new(), Some(0)).unwrap();
        let _ = down
            .start(
                2,
                [ExternalEdge {
                    from: u_ref,
                    from_stage: StageId(0),
                    to_stage: StageId(0),
                    kind: Completion,
                }],
                Some(0),
            )
            .unwrap();
        down.kill_all_and_complete();

        h.pump();
        assert_eq!(arrivals.load(Ordering::Acquire), 0);
        assert!(h.abandoned(2).is_empty());

        // Upstream submits marker 1 on lane 0: the pre-killed target skips marker frames and abandons immediately
        // even though lane 0 has not reached marker 1 yet.
        lock(&up_gates).pop().unwrap().release();
        h.pump();
        assert_eq!(h.hands[0].completed(), 0);
        assert_eq!(arrivals.load(Ordering::Acquire), 1);
        assert_eq!(premature.load(Ordering::Acquire), 0);
        assert_eq!(verified.load(Ordering::Acquire), 1);
        assert_eq!(h.abandoned(2), [0]);
        assert!(h.retired(2).is_empty());
        assert_eq!(down.live(), 1);

        h.hands[0].finish();
        h.pump();
        assert_eq!(h.retired(2), [QuantumOutcome::Killed]);
        assert_eq!(up.live(), 0);
        assert_eq!(down.live(), 0);
    }

    // 3. Upstream killed before submitting (abandoned and swept).
    {
        let h = Harness::new(1);
        let up_gates = gates();
        let arrivals = Arc::new(AtomicUsize::new(0));
        let premature = Arc::new(AtomicUsize::new(0));
        let verified = Arc::new(AtomicUsize::new(0));

        let up = build_upstream_graph(
            &h,
            &[(
                &[],
                Act::Cpu,
                GateAct::Hold(up_gates.clone()),
                Some(arrivals.clone()),
            )],
            &[],
        );
        let down = build_downstream_check_graph(
            &h,
            &[(&[], Act::Cpu, GateAct::Pass)],
            &[],
            &arrivals,
            1,
            0,
            &premature,
            &verified,
        );

        let u_ref = up.start(1, Vec::new(), Some(0)).unwrap();
        up.kill_all_and_complete();
        let _ = down
            .start(
                2,
                [ExternalEdge {
                    from: u_ref,
                    from_stage: StageId(0),
                    to_stage: StageId(0),
                    kind: Submission,
                }],
                Some(0),
            )
            .unwrap();
        down.kill_all_and_complete();

        h.pump();
        assert!(h.abandoned(1).is_empty());
        assert!(h.abandoned(2).is_empty());

        lock(&up_gates).pop().unwrap().release();
        h.pump();

        assert_eq!(arrivals.load(Ordering::Acquire), 1);
        assert_eq!(premature.load(Ordering::Acquire), 0);
        assert_eq!(verified.load(Ordering::Acquire), 1);
        assert_eq!(h.abandoned(1), [0]);
        assert_eq!(h.abandoned(2), [0]);
        assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
        assert_eq!(h.retired(2), [QuantumOutcome::Killed]);
        let events = h.events();
        let up_abandoned = events
            .iter()
            .position(|e| matches!(e, Event::Abandoned { q: 1, stage: 0 }))
            .unwrap();
        let down_abandoned = events
            .iter()
            .position(|e| matches!(e, Event::Abandoned { q: 2, stage: 0 }))
            .unwrap();
        assert!(up_abandoned < down_abandoned, "{events:?}");
        assert_eq!(up.live(), 0);
        assert_eq!(down.live(), 0);
    }

    // 4. Upstream fails in an earlier stage so `from_stage` never runs (abandoned and swept).
    {
        let h = Harness::new(1);
        let up_gates = gates();
        let arrivals = Arc::new(AtomicUsize::new(0));
        let premature = Arc::new(AtomicUsize::new(0));
        let verified = Arc::new(AtomicUsize::new(0));

        let up = build_upstream_graph(
            &h,
            &[
                (&[], Act::Fail, GateAct::Hold(up_gates.clone()), None),
                (&[], Act::Cpu, GateAct::Pass, Some(arrivals.clone())),
            ],
            &[(0, 1, Submission)],
        );
        let down = build_downstream_check_graph(
            &h,
            &[(&[], Act::Cpu, GateAct::Pass)],
            &[],
            &arrivals,
            1,
            0,
            &premature,
            &verified,
        );

        let u_ref = up.start(1, Vec::new(), Some(0)).unwrap();
        let _ = down
            .start(
                2,
                [ExternalEdge {
                    from: u_ref,
                    from_stage: StageId(1),
                    to_stage: StageId(0),
                    kind: Submission,
                }],
                Some(0),
            )
            .unwrap();
        down.kill_all_and_complete();

        h.pump();
        assert!(h.abandoned(2).is_empty());

        lock(&up_gates).pop().unwrap().release();
        h.pump();

        assert_eq!(arrivals.load(Ordering::Acquire), 1);
        assert_eq!(premature.load(Ordering::Acquire), 0);
        assert_eq!(verified.load(Ordering::Acquire), 1);
        assert_eq!(h.abandoned(1), [0, 1]);
        assert_eq!(h.abandoned(2), [0]);
        assert_eq!(
            h.retired(1),
            [QuantumOutcome::Failed {
                stage: StageId(0),
                error: StageError::Corrupt("a bad packet".into()),
            }]
        );
        assert_eq!(h.retired(2), [QuantumOutcome::Killed]);
        let events = h.events();
        let up_abandoned = events
            .iter()
            .position(|e| matches!(e, Event::Abandoned { q: 1, stage: 1 }))
            .unwrap();
        let down_abandoned = events
            .iter()
            .position(|e| matches!(e, Event::Abandoned { q: 2, stage: 0 }))
            .unwrap();
        assert!(up_abandoned < down_abandoned, "{events:?}");
        assert_eq!(up.live(), 0);
        assert_eq!(down.live(), 0);
    }
}

/// With multiple external edges targeting the same quantum, `Stage::abandoned` does not run after only the first
/// (or second) edge arrives; it runs only after the last external edge arrives.
#[test]
fn abandoned_waits_for_the_last_of_multiple_external_edges_to_arrive() {
    let h = Harness::new(1);
    let g0 = gates();
    let g1 = gates();
    let g2 = gates();
    let arrivals = Arc::new(AtomicUsize::new(0));
    let premature = Arc::new(AtomicUsize::new(0));
    let verified = Arc::new(AtomicUsize::new(0));

    let up_submit = build_upstream_graph(
        &h,
        &[(
            &[],
            Act::Cpu,
            GateAct::Hold(g0.clone()),
            Some(arrivals.clone()),
        )],
        &[],
    );
    let up_killed = build_upstream_graph(
        &h,
        &[(
            &[],
            Act::Cpu,
            GateAct::Hold(g1.clone()),
            Some(arrivals.clone()),
        )],
        &[],
    );
    let up_failed = build_upstream_graph(
        &h,
        &[(
            &[],
            Act::Fail,
            GateAct::Hold(g2.clone()),
            Some(arrivals.clone()),
        )],
        &[],
    );

    let down_killed = build_downstream_check_graph(
        &h,
        &[
            (&[], Act::Cpu, GateAct::Pass),
            (&[], Act::Cpu, GateAct::Pass),
            (&[], Act::Cpu, GateAct::Pass),
        ],
        &[(0, 1, Submission), (1, 2, Submission)],
        &arrivals,
        3,
        0,
        &premature,
        &verified,
    );
    let down_failed = build_downstream_check_graph(
        &h,
        &[
            (&[], Act::Fail, GateAct::Pass),
            (&[], Act::Cpu, GateAct::Pass),
            (&[], Act::Cpu, GateAct::Pass),
        ],
        &[(0, 1, Submission), (1, 2, Submission)],
        &arrivals,
        3,
        0,
        &premature,
        &verified,
    );

    let r0 = up_submit.start(1, Vec::new(), Some(0)).unwrap();
    let r1 = up_killed.start(2, Vec::new(), Some(0)).unwrap();
    up_killed.kill_all_and_complete();
    let r2 = up_failed.start(3, Vec::new(), Some(0)).unwrap();

    let make_edges = || {
        [
            ExternalEdge {
                from: r0.clone(),
                from_stage: StageId(0),
                to_stage: StageId(1),
                kind: Submission,
            },
            ExternalEdge {
                from: r1.clone(),
                from_stage: StageId(0),
                to_stage: StageId(1),
                kind: Submission,
            },
            ExternalEdge {
                from: r2.clone(),
                from_stage: StageId(0),
                to_stage: StageId(2),
                kind: Submission,
            },
        ]
    };

    let _ = down_killed.start(10, make_edges(), Some(0)).unwrap();
    down_killed.kill_all_and_complete();
    let _ = down_failed.start(20, make_edges(), Some(0)).unwrap();
    drop((r0, r1, r2));

    // All 3 external edges outstanding.
    h.pump();
    assert_eq!(arrivals.load(Ordering::Acquire), 0);
    assert_eq!(h.ran(20), [0]);
    assert!(h.abandoned(10).is_empty());
    assert!(h.abandoned(20).is_empty());
    assert_eq!(down_killed.live(), 1);
    assert_eq!(down_failed.live(), 1);

    // First external edge arrives (normal submit): still 2 outstanding -> no abandoned hooks.
    lock(&g0).pop().unwrap().release();
    h.pump();
    assert_eq!(arrivals.load(Ordering::Acquire), 1);
    assert!(
        h.abandoned(10).is_empty(),
        "killed quantum abandoned after only 1 of 3 external edges arrived"
    );
    assert!(
        h.abandoned(20).is_empty(),
        "failed quantum abandoned after only 1 of 3 external edges arrived"
    );
    assert_eq!(down_killed.live(), 1);
    assert_eq!(down_failed.live(), 1);

    // Second external edge arrives (upstream killed & swept): still 1 outstanding -> no abandoned hooks.
    lock(&g1).pop().unwrap().release();
    h.pump();
    assert_eq!(arrivals.load(Ordering::Acquire), 2);
    assert!(
        h.abandoned(10).is_empty(),
        "killed quantum abandoned after only 2 of 3 external edges arrived"
    );
    assert!(
        h.abandoned(20).is_empty(),
        "failed quantum abandoned after only 2 of 3 external edges arrived"
    );
    assert_eq!(down_killed.live(), 1);
    assert_eq!(down_failed.live(), 1);
    assert_eq!(premature.load(Ordering::Acquire), 0);
    assert_eq!(verified.load(Ordering::Acquire), 0);

    // Last external edge arrives (upstream fails & swept): now all abandoned hooks run after all 3 arrivals.
    lock(&g2).pop().unwrap().release();
    h.pump();
    assert_eq!(arrivals.load(Ordering::Acquire), 3);
    assert_eq!(premature.load(Ordering::Acquire), 0);
    assert_eq!(verified.load(Ordering::Acquire), 6);
    assert_eq!(h.abandoned(10), [0, 1, 2]);
    assert_eq!(h.abandoned(20), [0, 1, 2]);
    assert_eq!(h.retired(10), [QuantumOutcome::Killed]);
    assert_eq!(
        h.retired(20),
        [QuantumOutcome::Failed {
            stage: StageId(0),
            error: StageError::Corrupt("a bad packet".into()),
        }]
    );
    assert_eq!(up_submit.live(), 0);
    assert_eq!(up_killed.live(), 0);
    assert_eq!(up_failed.live(), 0);
    assert_eq!(down_killed.live(), 0);
    assert_eq!(down_failed.live(), 0);
}

#[test]
fn external_edges_on_many_stages_visit_only_each_stages_own_edges() {
    const STAGES: usize = 32;
    let h = Harness::fixed(2, |stage| stage % 2);
    let stage_defs: Vec<(&[u16], Act)> =
        (0..STAGES).map(|_| (&[0u16, 1][..], Act::Submit)).collect();
    let graph = h.graph(&stage_defs, &[]);

    // Quantum 1 runs with no external edges.
    let q1 = graph.start(1, Vec::new(), Some(0)).unwrap();
    h.pump();
    assert_eq!(graph.core.ext_visits.load(Ordering::Relaxed), 0);

    // Exercise rollback of `stage_lists` when a later edge in `start` has an unknown stage.
    let bad = graph.start(
        99,
        [
            ExternalEdge {
                from: q1.clone(),
                from_stage: StageId(0),
                to_stage: StageId(1),
                kind: EdgeKind::Submission,
            },
            ExternalEdge {
                from: q1.clone(),
                from_stage: StageId(0),
                to_stage: StageId(STAGES),
                kind: EdgeKind::Submission,
            },
        ],
        Some(0),
    );
    assert!(matches!(
        bad,
        Err(StartError {
            quantum: 99,
            error: GraphError::UnknownStage(StageId(STAGES)),
        })
    ));

    // Quantum 2 attaches 1 submission edge per stage (from the opposite lane's stage in q1)
    // plus a second submission edge on the first 8 stages (total E = 40 across 32 stages).
    let mut edges = Vec::with_capacity(STAGES + 8);
    for s in 0..STAGES {
        let from_stage = StageId((s + 1) % STAGES);
        edges.push(ExternalEdge {
            from: q1.clone(),
            from_stage,
            to_stage: StageId(s),
            kind: EdgeKind::Submission,
        });
    }
    for s in 0..8 {
        edges.push(ExternalEdge {
            from: q1.clone(),
            from_stage: StageId(s),
            to_stage: StageId(s),
            kind: EdgeKind::Submission,
        });
    }
    let edge_count = edges.len();
    let q2 = graph.start(2, edges, Some(0)).unwrap();
    drop(q1);
    h.pump();
    h.finish_lanes();
    h.pump();

    // Every stage of q2 ran with the cross-lane marker from its external edge.
    for s in 0..STAGES {
        let (lane, waits) = h
            .ran_with(2, s)
            .unwrap_or_else(|| panic!("stage {s} of quantum 2 must have run"));
        let expected_lane = (s % 2) as u16;
        let other_lane = ((s + 1) % 2) as u16;
        assert_eq!(lane, Some(expected_lane));
        assert!(
            waits.iter().any(|&(l, _)| l == other_lane),
            "stage {s} must wait on its cross-lane external edge from lane {other_lane}, got {waits:?}"
        );
    }
    assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    // Exact per-stage traversal: `run_stage` + `release_pins` visit each active edge once each
    // (`2 * E` total, not `2 * STAGES * E`).
    assert_eq!(
        graph.core.ext_visits.load(Ordering::Relaxed),
        2 * edge_count,
        "each external edge must be visited once in run_stage and once in release_pins"
    );

    // Reuse the pooled run on quantum 3 with only 2 external edges to verify `unbind` cleared
    // all per-stage list heads cleanly.
    let before_q3 = graph.core.ext_visits.load(Ordering::Relaxed);
    let q3 = graph
        .start(
            3,
            [
                ExternalEdge {
                    from: q2.clone(),
                    from_stage: StageId(1),
                    to_stage: StageId(0),
                    kind: EdgeKind::Submission,
                },
                ExternalEdge {
                    from: q2.clone(),
                    from_stage: StageId(0),
                    to_stage: StageId(1),
                    kind: EdgeKind::Completion,
                },
            ],
            Some(0),
        )
        .unwrap();
    drop(q2);
    drop(q3);
    h.pump();
    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
    assert_eq!(h.retired(3), [QuantumOutcome::Completed]);
    assert_eq!(graph.live(), 0);
    assert_eq!(
        graph.core.ext_visits.load(Ordering::Relaxed) - before_q3,
        4,
        "reused run must visit only quantum 3's 2 external edges (twice each)"
    );
}

type AbandonedHomes = Arc<Mutex<Vec<(u64, Option<QueueId>)>>>;

/// Test stage with configurable `abandoned_may_enqueue`, optional panic inside `abandoned`,
/// a counter recording how many times `abandoned_may_enqueue` is queried, and the `Option<QueueId>`
/// passed to each `abandoned` call.
struct OptOutStage {
    inner: Named,
    may_enqueue: bool,
    panic_on_abandoned: bool,
    queries: Arc<AtomicUsize>,
    homes: AbandonedHomes,
}

impl Stage<u64> for OptOutStage {
    fn run(&self, q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        self.inner.run(q, cx)
    }

    fn pass_gate(&self, q: &u64, gate: GateRef<'_>) -> bool {
        self.inner.pass_gate(q, gate)
    }

    fn abandoned(&self, q: &u64, home: Option<&(dyn Timeline + 'static)>) {
        lock(&self.homes).push((*q, home.map(Timeline::id)));
        self.inner.abandoned(q, home);
        if self.panic_on_abandoned {
            panic!("abandoned hook panicked");
        }
    }

    fn abandoned_may_enqueue(&self) -> bool {
        self.queries.fetch_add(1, Ordering::Relaxed);
        self.may_enqueue
    }

    fn retired(&self, q: &u64, committed: bool) {
        self.inner.retired(q, committed);
    }
}

/// Test stage that inherits the default `abandoned_may_enqueue` (`true`) and records the
/// `Option<QueueId>` passed to `abandoned`.
struct DefaultTrackStage {
    inner: Named,
    homes: AbandonedHomes,
}

impl Stage<u64> for DefaultTrackStage {
    fn run(&self, q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
        self.inner.run(q, cx)
    }

    fn pass_gate(&self, q: &u64, gate: GateRef<'_>) -> bool {
        self.inner.pass_gate(q, gate)
    }

    fn abandoned(&self, q: &u64, home: Option<&(dyn Timeline + 'static)>) {
        lock(&self.homes).push((*q, home.map(Timeline::id)));
        self.inner.abandoned(q, home);
    }

    fn retired(&self, q: &u64, committed: bool) {
        self.inner.retired(q, committed);
    }
}

fn optout_stage(
    h: &Harness,
    id: usize,
    act: Act,
    may_enqueue: bool,
    panic_on_abandoned: bool,
) -> (Arc<dyn Stage<u64>>, Arc<AtomicUsize>, AbandonedHomes) {
    let queries = Arc::new(AtomicUsize::new(0));
    let homes: AbandonedHomes = Arc::default();
    let stage = Arc::new(OptOutStage {
        inner: Named(
            id,
            Probe {
                act,
                gate: GateAct::Pass,
                log: h.log.clone(),
                hands: h.hands.clone(),
            },
        ),
        may_enqueue,
        panic_on_abandoned,
        queries: queries.clone(),
        homes: homes.clone(),
    }) as Arc<dyn Stage<u64>>;
    (stage, queries, homes)
}

fn default_track_stage(
    h: &Harness,
    id: usize,
    act: Act,
    gate: GateAct,
) -> (Arc<dyn Stage<u64>>, AbandonedHomes) {
    let homes: AbandonedHomes = Arc::default();
    let stage = Arc::new(DefaultTrackStage {
        inner: Named(
            id,
            Probe {
                act,
                gate,
                log: h.log.clone(),
                hands: h.hands.clone(),
            },
        ),
        homes: homes.clone(),
    }) as Arc<dyn Stage<u64>>;
    (stage, homes)
}

fn custom_graph(
    h: &Harness,
    lane_specs: &[&[u16]],
    stages: Vec<Arc<dyn Stage<u64>>>,
    edges: &[(usize, usize, EdgeKind)],
) -> Arc<StageGraph<u64>> {
    let mut spec = h.spec();
    for lanes in lane_specs {
        spec.stage(StageSpec {
            name: "probe",
            lanes: lanes.iter().map(|&l| LaneId(l)).collect(),
        });
    }
    for &(from, to, kind) in edges {
        spec.edge(StageId(from), StageId(to), kind).unwrap();
    }
    let log = h.log.clone();
    h.unattached(spec, stages, h.runtime.clone(), move |q, outcome| {
        lock(&log).push(Event::Retired { q, outcome });
    })
    .unwrap()
}

#[test]
fn abandoned_optout_killed_quantum_skips_home_retirement_and_still_runs_hooks() {
    let h = Harness::controlled(1, usize::from);
    let (s0, q0, homes0) = optout_stage(&h, 0, Act::Submit, false, false);
    let (s1, q1, homes1) = optout_stage(&h, 1, Act::Submit, false, false);
    let graph = custom_graph(
        &h,
        &[&[0], &[0]],
        vec![s0, s1],
        &[(0, 1, EdgeKind::Submission)],
    );
    assert_eq!(
        (q0.load(Ordering::Relaxed), q1.load(Ordering::Relaxed)),
        (1, 1),
        "abandoned_may_enqueue must be queried once per lane-naming stage at graph build"
    );

    // Killed before any stage submits (`used == 0`): hooks run with `None`, no retirement is
    // armed on home. The second quantum's QuantumRef is held past quiesce: dropping it concludes
    // via a pooled Retire frame without arming any retirement on home.
    let _ = graph.start(1, Vec::new(), Some(0)).unwrap();
    let hold = graph.start(2, Vec::new(), Some(0)).unwrap();
    graph.kill_all_and_complete();
    h.pump();
    assert_eq!(h.abandoned(1), [0, 1]);
    assert_eq!(h.abandoned(2), [0, 1]);
    assert_eq!(*lock(&homes0), [(1, None), (2, None)]);
    assert_eq!(*lock(&homes1), [(1, None), (2, None)]);
    assert_eq!(h.hands[0].armed(), 0);
    assert!(lock(&h.hands[0].awaits).is_empty());
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert!(h.retired(2).is_empty());
    assert_eq!(graph.live(), 1);

    drop(hold);
    h.pump();
    assert_eq!(h.hands[0].armed(), 0);
    assert_eq!(h.retired(2), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
    assert_eq!(
        (q0.load(Ordering::Relaxed), q1.load(Ordering::Relaxed)),
        (1, 1),
        "abandoned_may_enqueue must not be re-queried during quiesce"
    );
}

#[test]
fn abandoned_default_killed_quantum_still_arms_home_retirement() {
    let h = Harness::controlled(1, usize::from);
    // `DefaultTrackStage` does not override `abandoned_may_enqueue`, so it keeps default `true`.
    let (s0, homes0) = default_track_stage(&h, 0, Act::Submit, GateAct::Pass);
    let (s1, homes1) = default_track_stage(&h, 1, Act::Submit, GateAct::Pass);
    let graph = custom_graph(
        &h,
        &[&[0], &[0]],
        vec![s0, s1],
        &[(0, 1, EdgeKind::Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0)).unwrap();
    graph.kill_all_and_complete();
    h.pump();
    assert_eq!(h.abandoned(1), [0, 1]);
    assert_eq!(*lock(&homes0), [(1, Some(h.hands[0].id))]);
    assert_eq!(*lock(&homes1), [(1, Some(h.hands[0].id))]);
    assert_eq!(h.hands[0].armed(), 1);
    assert!(h.retired(1).is_empty());

    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn abandoned_mixed_optout_and_default_unsubmitted_still_arms_home_retirement() {
    let h = Harness::controlled(1, usize::from);
    let (s0, _, homes0) = optout_stage(&h, 0, Act::Submit, false, false);
    let (s1, homes1) = default_track_stage(&h, 1, Act::Submit, GateAct::Pass);
    let graph = custom_graph(
        &h,
        &[&[0], &[0]],
        vec![s0, s1],
        &[(0, 1, EdgeKind::Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0)).unwrap();
    graph.kill_all_and_complete();
    h.pump();
    assert_eq!(h.abandoned(1), [0, 1]);
    assert_eq!(
        *lock(&homes0),
        [(1, None)],
        "opted-out stage 0 must receive None even when another stage keeps home retirement"
    );
    assert_eq!(
        *lock(&homes1),
        [(1, Some(h.hands[0].id))],
        "default stage 1 must receive Some(home)"
    );
    assert_eq!(
        h.hands[0].armed(),
        1,
        "unsubmitted default stage 1 still requires a home-lane retirement"
    );
    assert!(h.retired(1).is_empty());

    h.finish_lanes();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn abandoned_mixed_optout_unsubmitted_retires_on_used_lane_without_touching_home() {
    // Case A: Stage 0 (default `true`) submits on lane 1; Stage 1 (names lanes 0 and 1, opts
    // out with `false`) fails without submitting. Home is lane 0; retirement must land on lane
    // 1 without joining or arming lane 0, and Stage 1 receives `None`.
    let h = Harness::controlled(2, usize::from);
    let (s0, homes0) = default_track_stage(&h, 0, Act::Submit, GateAct::Pass);
    let (s1, _, homes1) = optout_stage(&h, 1, Act::Fail, false, false);
    let graph = custom_graph(
        &h,
        &[&[1], &[0, 1]],
        vec![s0, s1],
        &[(0, 1, EdgeKind::Submission)],
    );
    let _ = graph.start(1, Vec::new(), Some(0)).unwrap();
    h.pump();
    assert_eq!(h.abandoned(1), [1]);
    assert!(lock(&homes0).is_empty());
    assert_eq!(*lock(&homes1), [(1, None)]);
    assert_eq!(h.hands[0].armed(), 0, "home lane 0 must not be armed");
    assert!(
        lock(&h.hands[0].awaits).is_empty(),
        "home lane 0 must not join lane 1"
    );
    assert_eq!(
        h.hands[1].armed(),
        1,
        "retirement must be armed on used lane 1"
    );
    assert!(lock(&h.hands[1].awaits).is_empty());
    assert!(h.retired(1).is_empty());

    h.hands[1].finish();
    h.pump();
    assert!(
        matches!(
            &h.retired(1)[..],
            [QuantumOutcome::Failed {
                stage: StageId(1),
                ..
            }]
        ),
        "unexpected outcome: {:?}",
        h.retired(1)
    );
    assert_eq!(graph.live(), 0);

    // Case B: Stage 0 submits on lane 1 with a completion edge to opt-out Stage 1; the quantum
    // is killed before Stage 1 runs. Home is lane 0; retirement must land on lane 1 alone.
    let h2 = Harness::controlled(2, usize::from);
    let token = Token::default();
    let (s0, homes0) = default_track_stage(&h2, 0, Act::Host(token.clone()), GateAct::Pass);
    let (s1, _, homes1) = optout_stage(&h2, 1, Act::Submit, false, false);
    let graph2 = custom_graph(
        &h2,
        &[&[1], &[0, 1]],
        vec![s0, s1],
        &[(0, 1, EdgeKind::Completion)],
    );
    let kill = graph2.core.kill.clone();
    let _ = graph2.start(1, Vec::new(), Some(0)).unwrap();
    h2.pump();
    kill.store(true, Ordering::Release);
    h2.pump();
    token.fire();
    h2.pump();
    let before_retire = h2.hands[1].armed();
    h2.hands[1].finish();
    h2.pump();
    h2.pump();
    assert_eq!(h2.abandoned(1), [1]);
    assert!(lock(&homes0).is_empty());
    assert_eq!(*lock(&homes1), [(1, None)]);
    assert_eq!(h2.hands[0].armed(), 0, "home lane 0 must not be armed");
    assert!(
        lock(&h2.hands[0].awaits).is_empty(),
        "home lane 0 must not join lane 1"
    );
    assert_eq!(
        h2.hands[1].armed() - before_retire,
        1,
        "retirement must be armed on used lane 1"
    );
    assert!(h2.retired(1).is_empty());

    h2.hands[1].finish();
    h2.pump();
    assert_eq!(h2.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph2.live(), 0);
}

#[test]
fn abandoned_optout_quiesce_pinned_then_covered_on_other_lane_retires_there_without_home() {
    // Quantum 1 (home lane 0) has a lane-naming opt-out stage and is killed so it quiesces
    // with `used == 0` while pinned by Quantum 2's external edge. Quantum 2 then submits on
    // lane 1, covering Quantum 1 on lane 1 (`L != home`) and releasing the last pin. Quantum 1
    // must receive `None` in `abandoned` and retire on lane 1 without touching home lane 0.
    let h = Harness::controlled(2, usize::from);
    let (q1_stage, _, q1_homes) = optout_stage(&h, 0, Act::Submit, false, false);
    let g1 = custom_graph(&h, &[&[0, 1]], vec![q1_stage], &[]);

    let held_gates: Arc<Mutex<Vec<Gate>>> = Arc::default();
    let (q2_stage, _) = default_track_stage(&h, 0, Act::Submit, GateAct::Hold(held_gates.clone()));
    let g2 = custom_graph(&h, &[&[1]], vec![q2_stage], &[]);

    let q1 = g1.start(1, Vec::new(), Some(0)).unwrap();
    g1.kill_all_and_complete();
    let q2 = g2
        .start(
            2,
            [ExternalEdge {
                from: q1.clone(),
                from_stage: StageId(0),
                to_stage: StageId(0),
                kind: EdgeKind::Submission,
            }],
            Some(0),
        )
        .unwrap();
    // Drop local handle so Quantum 2's external edge slot is the sole pin on Quantum 1.
    drop(q1);

    // Pump: Quantum 1 quiesces with `used == 0`, abandons with `None`, sweeps waiters, and
    // Quantum 2's stage holds at its gate (keeping Quantum 1 pinned).
    h.pump();
    assert_eq!(h.abandoned(1), [0]);
    assert_eq!(*lock(&q1_homes), [(1, None)]);
    assert_eq!(h.hands[0].armed(), 0);
    assert_eq!(h.hands[1].armed(), 0);
    assert!(h.retired(1).is_empty(), "quantum 1 is still pinned");
    assert_eq!(lock(&held_gates).len(), 1);

    // Release Quantum 2's gate: Quantum 2 submits on lane 1, covers Quantum 1 on lane 1, and
    // drops the last pin on Quantum 1 (while `q2` still pins Quantum 2).
    lock(&held_gates).pop().unwrap().release();
    h.pump();
    assert_eq!(h.hands[0].armed(), 0, "home lane 0 must not be armed");
    assert!(
        lock(&h.hands[0].awaits).is_empty(),
        "home lane 0 must not join lane 1"
    );
    assert_eq!(
        h.hands[1].armed(),
        1,
        "quantum 1 must retire on covered lane 1"
    );
    assert!(lock(&h.hands[1].awaits).is_empty());
    assert!(h.retired(1).is_empty());

    // Finishing lane 1 alone retires Quantum 1; home lane 0 stays untouched.
    h.hands[1].finish();
    h.pump();
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(g1.live(), 0);

    // Clean up Quantum 2.
    drop(q2);
    h.pump();
    h.hands[1].finish();
    h.pump();
    assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
    assert_eq!(g2.live(), 0);
    assert_eq!(h.hands[0].armed(), 0);
}

#[test]
fn abandoned_optout_hook_panic_is_contained_runs_remaining_hooks_and_skips_home_retirement() {
    let h = Harness::controlled(1, usize::from);
    let (s0, _, homes0) = optout_stage(&h, 0, Act::Fail, false, false);
    let (s1, _, homes1) = optout_stage(&h, 1, Act::Submit, false, true);
    let (s2, _, homes2) = optout_stage(&h, 2, Act::Submit, false, false);
    let graph = custom_graph(
        &h,
        &[&[0], &[0], &[0]],
        vec![s0, s1, s2],
        &[(0, 1, EdgeKind::Submission), (1, 2, EdgeKind::Submission)],
    );

    // Failing root (`used == 0`): stage 1's `abandoned` panics, panic is caught, stage 2 still
    // gets `abandoned`, all receive `None`, no home-lane retirement is armed, and the quantum
    // concludes as Failed.
    let _ = graph.start(1, Vec::new(), Some(0)).unwrap();
    h.pump();
    assert_eq!(h.abandoned(1), [0, 1, 2]);
    assert_eq!(*lock(&homes0), [(1, None)]);
    assert_eq!(*lock(&homes1), [(1, None)]);
    assert_eq!(*lock(&homes2), [(1, None)]);
    assert_eq!(h.hands[0].armed(), 0);
    assert!(
        matches!(&h.retired(1)[..], [QuantumOutcome::Failed { .. }]),
        "unexpected outcome: {:?}",
        h.retired(1)
    );
    assert_eq!(graph.live(), 0);

    // Killed quantum (`used == 0`): stage 1's `abandoned` panics, panic is caught, stage 2
    // still gets `abandoned`, all receive `None`, no home-lane retirement is armed, and the
    // first cause (`Killed`) stands.
    let _ = graph.start(2, Vec::new(), Some(0)).unwrap();
    graph.kill_all_and_complete();
    h.pump();
    assert_eq!(h.abandoned(2), [0, 1, 2]);
    assert_eq!(*lock(&homes0), [(1, None), (2, None)]);
    assert_eq!(*lock(&homes1), [(1, None), (2, None)]);
    assert_eq!(*lock(&homes2), [(1, None), (2, None)]);
    assert_eq!(h.hands[0].armed(), 0);
    assert_eq!(h.retired(2), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn abandoned_host_only_stage_still_arms_no_retirement_even_with_default_true() {
    let h = Harness::controlled(1, usize::from);
    let (s0, q0, homes0) = optout_stage(&h, 0, Act::Cpu, true, false);
    let (s1, homes1) = default_track_stage(&h, 1, Act::Cpu, GateAct::Pass);
    let graph = custom_graph(
        &h,
        &[&[], &[]],
        vec![s0, s1],
        &[(0, 1, EdgeKind::Submission)],
    );
    assert_eq!(
        q0.load(Ordering::Relaxed),
        0,
        "abandoned_may_enqueue is ignored when StageSpec::lanes is empty"
    );

    let _ = graph.start(1, Vec::new(), Some(0)).unwrap();
    graph.kill_all_and_complete();
    h.pump();
    assert_eq!(h.abandoned(1), [0, 1]);
    assert_eq!(
        *lock(&homes0),
        [(1, None)],
        "host-only stage must receive None even when abandoned_may_enqueue returns true"
    );
    assert_eq!(
        *lock(&homes1),
        [(1, None)],
        "host-only default stage must receive None"
    );
    assert_eq!(h.hands[0].armed(), 0);
    assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    assert_eq!(graph.live(), 0);
}

#[test]
fn routing_policy_spec_defaults_configures_and_refuses_invalid_inputs() {
    let mut spec = StageGraphSpec::new();
    let u0 = spec.stage(StageSpec {
        name: "u0",
        lanes: vec![],
    });
    let u1 = spec.stage(StageSpec {
        name: "u1",
        lanes: vec![],
    });

    assert_eq!(spec.routing_policy(u0), Some(RoutingPolicy::Anywhere));
    assert_eq!(spec.routing_policy(u1), Some(RoutingPolicy::Anywhere));
    assert_eq!(spec.routing_policy(StageId(3)), None);
    assert_eq!(spec.routing_policy(StageId(usize::MAX)), None);

    spec.set_routing_policy(u0, RoutingPolicy::CacheLocal)
        .unwrap()
        .set_routing_policy(u1, RoutingPolicy::SocketLocal)
        .unwrap();
    assert_eq!(spec.routing_policy(u0), Some(RoutingPolicy::CacheLocal));
    assert_eq!(spec.routing_policy(u1), Some(RoutingPolicy::SocketLocal));

    for bad_id in [StageId(3), StageId(usize::MAX)] {
        assert_eq!(
            spec.set_routing_policy(bad_id, RoutingPolicy::CacheLocal)
                .unwrap_err(),
            GraphError::UnknownStage(bad_id)
        );
    }
    assert_eq!(spec.routing_policy(u0), Some(RoutingPolicy::CacheLocal));
    assert_eq!(spec.routing_policy(u1), Some(RoutingPolicy::SocketLocal));

    assert_eq!(spec.validate(), Ok(()));
}

#[test]
fn routing_policy_stamps_unordered_stage_headers_across_offer_retry_and_gate_release() {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct RecordedHeader {
        ordered: bool,
        id_hash: u64,
        policy: RoutingPolicy,
        origin: Option<CpuInfo>,
    }

    impl RecordedHeader {
        fn from_frame(frame: &FrameBox) -> Self {
            let h = frame.header();
            Self {
                ordered: h.is_ordered(),
                id_hash: h.id_hash(),
                policy: h.routing_policy(),
                origin: h.origin(),
            }
        }
    }

    /// A graph's source, its frames made as they are asked for and their headers noted.
    struct RecordingSink {
        source: Arc<dyn LatticeSource>,
        delivered: Arc<Collect>,
        frames: Mutex<VecDeque<FrameBox>>,
        headers: Mutex<Vec<RecordedHeader>>,
    }

    impl RecordingSink {
        fn of(graph: &StageGraph<u64>) -> Self {
            let source = graph.source().expect("an unattached graph has a source");
            let delivered = Arc::new(Collect::default());
            source.clone().add_downstream(delivered.clone());
            Self {
                source,
                delivered,
                frames: Mutex::default(),
                headers: Mutex::default(),
            }
        }

        /// Makes frames of everything queued, noting their headers.
        fn refill(&self) {
            self.source.request(64);
            while let Some(frame) = lock(&self.delivered.0).pop_front() {
                lock(&self.headers).push(RecordedHeader::from_frame(&frame));
                lock(&self.frames).push_back(frame);
            }
        }

        fn pop(&self) -> Option<FrameBox> {
            self.refill();
            lock(&self.frames).pop_front()
        }

        fn take_headers(&self) -> Vec<RecordedHeader> {
            self.refill();
            std::mem::take(&mut *lock(&self.headers))
        }
    }

    struct PinGuard(bool);
    impl Drop for PinGuard {
        fn drop(&mut self) {
            if self.0 {
                affinity::release_affinity();
            }
        }
    }

    struct CpuStage;
    impl Stage<u64> for CpuStage {
        fn run(&self, _q: &u64, _cx: &StageCx<'_>) -> Result<Submitted, StageError> {
            Ok(Submitted::done())
        }
    }

    struct RetryOnceStage {
        retried: AtomicBool,
        lane: Arc<HandLane>,
    }
    impl Stage<u64> for RetryOnceStage {
        fn run(&self, _q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
            if !self.retried.swap(true, Ordering::AcqRel) {
                return Err(StageError::Retry);
            }
            let lane = cx.lane.expect("stage has lane 0");
            let value = self.lane.submit();
            Ok(Submitted::marker(Marker::new(self.lane.id(), lane, value)))
        }
    }

    struct PassGateHoldStage {
        gate: Mutex<Option<Gate>>,
    }
    impl Stage<u64> for PassGateHoldStage {
        fn pass_gate(&self, _q: &u64, gate: GateRef<'_>) -> bool {
            *lock(&self.gate) = Some(gate.hold());
            false
        }
        fn run(&self, _q: &u64, _cx: &StageCx<'_>) -> Result<Submitted, StageError> {
            Ok(Submitted::done())
        }
    }

    struct RunHoldOnceStage {
        held: AtomicBool,
        gate: Mutex<Option<Gate>>,
    }
    impl Stage<u64> for RunHoldOnceStage {
        fn run(&self, _q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
            if !self.held.swap(true, Ordering::AcqRel) {
                *lock(&self.gate) = Some(cx.hold());
                return Err(StageError::Held);
            }
            Ok(Submitted::done())
        }
    }

    let pinned = affinity::set_affinity_current();
    let _pin = PinGuard(pinned);
    let exact_origin = pinned && affinity::capability() == AffinityCapability::Exact;
    let expected_origin = affinity::current_cpu_info().copied();
    let assert_origin = |actual: Option<CpuInfo>, label: &str| {
        if exact_origin {
            assert_eq!(actual, expected_origin, "{label}: exact origin mismatch");
        } else {
            assert_eq!(
                actual.is_some(),
                expected_origin.is_some(),
                "{label}: origin presence mismatch"
            );
        }
    };

    let lane0 = Arc::new(HandLane::with(false));
    let pool = Arc::new(LanePool::new(vec![lane0.clone() as Arc<dyn Timeline>]).unwrap());
    let runtime = GraphRuntime {
        lanes: pool.clone(),
        clock: Clock::wall(),
        retries: Arc::default(),
        retry_backstop: Duration::from_secs(60),
    };

    // Graph 1: default root (s0), second root (s1), CacheLocal retry successor (s2),
    // SocketLocal pass_gate-held successor (s3), CacheLocal run-held successor (s4),
    // SocketLocal successor (s5).
    let mut spec = StageGraphSpec::new();
    let s0 = spec.stage(StageSpec {
        name: "default-root",
        lanes: vec![],
    });
    let s1 = spec.stage(StageSpec {
        name: "second-root",
        lanes: vec![],
    });
    let s2 = spec.stage(StageSpec {
        name: "retry-cache-local",
        lanes: vec![LaneId(0)],
    });
    let s3 = spec.stage(StageSpec {
        name: "gate-socket-local",
        lanes: vec![],
    });
    let s4 = spec.stage(StageSpec {
        name: "run-hold-cache-local",
        lanes: vec![],
    });
    let s5 = spec.stage(StageSpec {
        name: "tail-socket-local",
        lanes: vec![],
    });
    assert_eq!(spec.routing_policy(s0), Some(RoutingPolicy::Anywhere));
    assert_eq!(spec.routing_policy(s1), Some(RoutingPolicy::Anywhere));
    spec.set_routing_policy(s2, RoutingPolicy::CacheLocal)
        .unwrap()
        .set_routing_policy(s3, RoutingPolicy::SocketLocal)
        .unwrap()
        .set_routing_policy(s4, RoutingPolicy::CacheLocal)
        .unwrap()
        .set_routing_policy(s5, RoutingPolicy::SocketLocal)
        .unwrap();
    spec.edge(s0, s2, Submission)
        .unwrap()
        .edge(s2, s3, Submission)
        .unwrap()
        .edge(s3, s4, Submission)
        .unwrap()
        .edge(s4, s5, Submission)
        .unwrap();

    let pass_gate_stage = Arc::new(PassGateHoldStage {
        gate: Mutex::new(None),
    });
    let run_hold_stage = Arc::new(RunHoldOnceStage {
        held: AtomicBool::new(false),
        gate: Mutex::new(None),
    });
    let retired = Arc::new(Mutex::new(Vec::new()));
    let retired_cb = retired.clone();
    let graph = StageGraph::<u64>::new_unattached(
        spec,
        vec![
            Arc::new(CpuStage),
            Arc::new(CpuStage),
            Arc::new(RetryOnceStage {
                retried: AtomicBool::new(false),
                lane: lane0.clone(),
            }),
            pass_gate_stage.clone(),
            run_hold_stage.clone(),
            Arc::new(CpuStage),
        ],
        runtime,
        move |q, outcome| lock(&retired_cb).push((q, outcome)),
    )
    .unwrap();

    let sink = RecordingSink::of(&graph);
    let qref = graph.start(1, Vec::new(), Some(0)).unwrap();
    drop(qref);

    // Roots s0 (default Anywhere) and s1 were offered.
    let root_headers = sink.take_headers();
    assert_eq!(root_headers.len(), 2);
    assert!(!root_headers[0].ordered);
    assert_eq!(root_headers[0].policy, RoutingPolicy::Anywhere);
    assert_eq!(root_headers[0].origin, None);
    assert!(!root_headers[1].ordered);
    assert_eq!(root_headers[1].policy, RoutingPolicy::Anywhere);
    assert_eq!(root_headers[1].origin, None);

    // Run s0 (publishes s2 with CacheLocal) and s1.
    run_frame(sink.pop().unwrap());
    run_frame(sink.pop().unwrap());
    let s2_first = sink.take_headers();
    assert_eq!(s2_first.len(), 1);
    assert!(!s2_first[0].ordered);
    assert_eq!(s2_first[0].policy, RoutingPolicy::CacheLocal);
    assert_origin(s2_first[0].origin, "s2 initial offer");

    // Run s2: returns Retry; its frame waits in the heap until the wake.
    run_frame(sink.pop().unwrap());
    assert!(sink.take_headers().is_empty(), "the retry offers nothing");
    // Advance lane 0 with an unrelated submission (marker 1) so the retry wakes while s2's
    // subsequent submission gets marker 2 (unreached until `lane0.finish()`).
    assert_eq!(lane0.submit(), 1);
    lane0.reach(1);
    let retry_frame = sink.pop().expect("retry wake frame must be emitted");
    let retry_hdr = RecordedHeader::from_frame(&retry_frame);
    drop(sink.take_headers());
    assert!(!retry_hdr.ordered);
    assert_eq!(retry_hdr.policy, RoutingPolicy::CacheLocal);
    assert_origin(retry_hdr.origin, "s2 retry");

    // The woken frame runs s2 again -> submits on lane 0 and arrives at s3, which holds its pass_gate.
    run_frame(retry_frame);
    assert!(sink.take_headers().is_empty());
    let gate3 = lock(&pass_gate_stage.gate)
        .take()
        .expect("s3 must hold its gate");
    // Release s3 gate -> releases offers s3 with SocketLocal.
    gate3.release();
    let s3_hdr = sink.take_headers();
    assert_eq!(s3_hdr.len(), 1);
    assert!(!s3_hdr[0].ordered);
    assert_eq!(s3_hdr[0].policy, RoutingPolicy::SocketLocal);
    assert_origin(s3_hdr[0].origin, "s3 pass_gate release");

    // Run s3 -> offers s4 with CacheLocal.
    run_frame(sink.pop().unwrap());
    let s4_first = sink.take_headers();
    assert_eq!(s4_first.len(), 1);
    assert!(!s4_first[0].ordered);
    assert_eq!(s4_first[0].policy, RoutingPolicy::CacheLocal);
    assert_origin(s4_first[0].origin, "s4 initial offer");

    // Run s4 -> holds from inside run.
    run_frame(sink.pop().unwrap());
    assert!(sink.take_headers().is_empty());
    let gate4 = lock(&run_hold_stage.gate)
        .take()
        .expect("s4 must hold from run");
    // Release s4 gate -> release re-offers s4 with CacheLocal.
    gate4.release();
    let s4_held = sink.take_headers();
    assert_eq!(s4_held.len(), 1);
    assert!(!s4_held[0].ordered);
    assert_eq!(s4_held[0].policy, RoutingPolicy::CacheLocal);
    assert_origin(s4_held[0].origin, "s4 run-hold release");

    // Run s4 second attempt -> offers s5 with SocketLocal.
    run_frame(sink.pop().unwrap());
    let s5_hdr = sink.take_headers();
    assert_eq!(s5_hdr.len(), 1);
    assert!(!s5_hdr[0].ordered);
    assert_eq!(s5_hdr[0].policy, RoutingPolicy::SocketLocal);
    assert_origin(s5_hdr[0].origin, "s5 successor offer");

    // Run s5 -> its frame parks on completions as the boundary (must be Anywhere / origin None).
    run_frame(sink.pop().unwrap());
    assert!(
        sink.take_headers().is_empty(),
        "the boundary offers nothing"
    );
    lane0.finish();
    let boundary_frame = sink.pop().expect("boundary frame must be emitted");
    drop(sink.take_headers());
    let boundary_hdr = RecordedHeader::from_frame(&boundary_frame);
    assert!(!boundary_hdr.ordered);
    assert_eq!(boundary_hdr.policy, RoutingPolicy::Anywhere);
    assert_eq!(boundary_hdr.origin, None);
    run_frame(boundary_frame);

    assert_eq!(*lock(&retired), [(1, QuantumOutcome::Completed)]);
    assert_eq!(graph.live(), 0);

    // Graph 2: lane-less CacheLocal stage followed by a held QuantumRef drop so Kind::Retire
    // is offered to the graph's pool; also verify pooled frames clear origin/policy on reuse.
    let mut spec2 = StageGraphSpec::new();
    let a = spec2.stage(StageSpec {
        name: "a",
        lanes: vec![],
    });
    let b = spec2.stage(StageSpec {
        name: "b",
        lanes: vec![],
    });
    spec2
        .set_routing_policy(a, RoutingPolicy::CacheLocal)
        .unwrap()
        .edge(a, b, Submission)
        .unwrap();
    let retired2 = Arc::new(Mutex::new(Vec::new()));
    let retired2_cb = retired2.clone();
    let graph2 = StageGraph::<u64>::new_unattached(
        spec2,
        vec![Arc::new(CpuStage), Arc::new(CpuStage)],
        GraphRuntime {
            lanes: pool,
            clock: Clock::wall(),
            retries: Arc::default(),
            retry_backstop: Duration::from_secs(60),
        },
        move |q, outcome| lock(&retired2_cb).push((q, outcome)),
    )
    .unwrap();

    let sink = RecordingSink::of(&graph2);
    let hold_ref = graph2.start(2, Vec::new(), Some(0)).unwrap();
    let a_hdr = sink.take_headers();
    assert_eq!(a_hdr.len(), 1);
    assert!(!a_hdr[0].ordered);
    assert_eq!(a_hdr[0].policy, RoutingPolicy::CacheLocal);
    assert_origin(a_hdr[0].origin, "graph2 stage a");

    // Run a -> offers b (Anywhere, reuses frame pool cleanly).
    run_frame(sink.pop().unwrap());
    let b_hdr = sink.take_headers();
    assert_eq!(b_hdr.len(), 1);
    assert!(!b_hdr[0].ordered);
    assert_eq!(b_hdr[0].policy, RoutingPolicy::Anywhere);
    assert_eq!(b_hdr[0].origin, None);

    run_frame(sink.pop().unwrap());
    assert!(lock(&retired2).is_empty(), "QuantumRef holds the quantum");

    // Dropping QuantumRef offers an internal Kind::Retire frame (must stay Anywhere / None).
    drop(hold_ref);
    let retire_hdr = sink.take_headers();
    assert_eq!(retire_hdr.len(), 1);
    assert!(!retire_hdr[0].ordered);
    assert_eq!(retire_hdr[0].policy, RoutingPolicy::Anywhere);
    assert_eq!(retire_hdr[0].origin, None);
    run_frame(sink.pop().unwrap());

    assert_eq!(*lock(&retired2), [(2, QuantumOutcome::Completed)]);
    assert_eq!(graph2.live(), 0);
}
