//! [`StageHarness`]: calls a [`Stage`]'s hooks directly, with no graph, lattice or workers.

use std::cell::Cell;
use std::fmt;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use crate::lanes::{ControlError, LaneId, LanePool, Marker, Timeline, merge_marker};
use euhedral_data_structures::sync::HotScope;

use crate::stage_graph::{
    Gate, GateRef, GateSource, GateTarget, Stage, StageCx, StageError, StageId, Submitted,
    foreign_marker, gate_taken_but_not_held, held_at_gate_without_one, held_without_gate,
};

/// How a [`Gate`] a stage took was spent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GateEvent {
    /// [`Gate::release`]: in a graph, the stage would be published and run again.
    Released,
    /// [`Gate::fail`] with this error (`Held`, `Retry`, `Yield`, and `RetryAt` arrive as the `Fatal` a graph makes of them), or a drop of the
    /// gate unspent, which arrives as `Fatal`: in a graph, the quantum would fail with it.
    Failed(StageError),
}

/// What one call of [`StageHarness::run`] did.
///
/// `result` is only what the stage answered; a graph also judges the answer, and fails the quantum with
/// [`StageError::Fatal`] when the stage broke the contract of [`Stage::run`]: `Err(Held)` answered with no gate taken,
/// a gate taken and `Ok`, `Retry`, `Yield`, or `RetryAt` answered (any other error stands as the cause), or a marker that is not of the
/// pool. [`contract_breach`](Self::contract_breach) says which, as the graph would.
#[derive(Debug)]
pub struct HarnessRun {
    /// What `run` answered: the marker and host completion it submitted, or the error. No answer is a failure here:
    /// `Err(Held)`, `Err(Retry)`, `Err(Yield)`, and `Err(RetryAt(_))` are only answers (see the type's docs for what a graph makes of them).
    pub result: Result<Submitted, StageError>,
    /// Whether the run took its gate ([`StageCx::hold`]).
    pub held: bool,
    breach: Option<StageError>,
}

impl HarnessRun {
    /// The [`StageError::Fatal`] a graph would fail the quantum with for this answer because the stage broke the
    /// contract of [`Stage::run`], or `None` when the answer is no breach (an error the stage returned itself is not
    /// one; the graph fails the quantum with it as the cause, and `Retry`, `Yield`, and `RetryAt` re-run). A breach is: `Held` answered
    /// without a gate taken; a gate taken and `Ok`, `Retry`, `Yield`, or `RetryAt` answered; a marker that is no lane of the pool.
    ///
    /// It is derived with the graph's own conditions and messages. A panic in `run` is not judged here: it propagates
    /// to the test, and a graph fails the quantum with it.
    pub fn contract_breach(&self) -> Option<&StageError> {
        self.breach.as_ref()
    }
}

/// What [`StageHarness::pass_gate`] did.
///
/// A graph fails the quantum with [`StageError::Fatal`] when `pass_gate` returns `false` without taking a gate
/// ([`contract_breach`](Self::contract_breach)), and when it panics (here the panic propagates to the test).
#[derive(Debug)]
pub struct PassGate {
    /// What `pass_gate` answered: `true` publishes the stage.
    pub open: bool,
    /// Whether it took a gate ([`GateRef::hold`]); in a graph that holds the stage whatever `open` says.
    pub held: bool,
    breach: Option<StageError>,
}

impl PassGate {
    /// The [`StageError::Fatal`] a graph would fail the quantum with because `pass_gate` returned `false` without
    /// taking a gate (it holds the stage, and nothing would ever publish it), or `None`.
    pub fn contract_breach(&self) -> Option<&StageError> {
        self.breach.as_ref()
    }
}

/// Where the gates of a harness are spent.
#[derive(Debug, Default)]
struct GateLog {
    events: Mutex<Vec<GateEvent>>,
    /// The stage each event is of, in the same order.
    stages: Mutex<Vec<StageId>>,
}

impl GateLog {
    fn push(&self, stage: StageId, event: GateEvent) {
        self.stages
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(stage);
        self.events
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(event);
    }
}

impl GateTarget for GateLog {
    fn release_gate(self: Arc<Self>, stage: StageId) {
        self.push(stage, GateEvent::Released);
    }

    fn fail_gate(self: Arc<Self>, stage: StageId, error: StageError) {
        self.push(stage, GateEvent::Failed(error));
    }
}

impl GateSource for Arc<GateLog> {
    fn hold_gate(&self, stage: StageId) -> Gate {
        Gate::from_target(self.clone(), stage)
    }

    fn hold_gate_in_run(&self, stage: StageId) -> Gate {
        Gate::from_target(self.clone(), stage)
    }
}

/// Calls the hooks of one [`Stage`] directly, so that a test of a custom stage needs no [`StageGraph`](crate::StageGraph):
/// it states what the stage sees (its id, its lane, the markers it must wait for, the pool), calls a hook, and reads what
/// the stage did as plain data: what `run` answered (the marker it submitted, its host completion, the error), whether
/// it took its gate and how that gate was spent, and what it enqueued on the lanes (the pool is the test's own, such as
/// [`FakeTimeline`](crate::testing::FakeTimeline)'s).
///
/// Nothing is scheduled: a call runs the hook on the calling thread and returns. The effects that need a graph do not
/// happen. A gate released here does not run the stage again (the test calls [`run`](Self::run) again, as the graph
/// would), a failed gate does not fail a quantum (it is recorded in [`gate_events`](Self::gate_events)), and the hooks of
/// other stages are not called. A panic of the stage propagates to the test (a graph fails the quantum with it). Feature
/// `testing`.
///
/// What does run is what a graph does around the hook: `run` and `pass_gate` are called inside a
/// [`HotScope`], so a lifecycle lock taken in them is a violation here (in a
/// graph `run` is always hot; `pass_gate` is hot except for a root stage with no pending edges, which is asked at
/// admission; the harness takes the strict side, as a stage's author does not control the topology), and the markers to wait for are normalised as the graph does (see [`waiting_for`](Self::waiting_for)).
///
/// A graph also judges the answers, and fails the quantum with [`StageError::Fatal`] where a stage broke the contract:
/// `Held` answered without a gate taken, a gate taken and `Ok`, `Retry`, `Yield`, or `RetryAt` answered, a marker that is no lane of the
/// pool, `pass_gate` returning `false` without taking a gate, and a panic in either hook. The harness does not fail
/// anything; [`HarnessRun::contract_breach`] and [`PassGate::contract_breach`] say what a graph would do (a panic
/// propagates to the test).
///
/// ```
/// use euhedral_graph::testing::{FakeTimeline, GateEvent, StageHarness};
/// use euhedral_graph::{Stage, StageCx, StageError, Submitted};
/// use std::time::Duration;
///
/// // Enqueues 5 ms of work on its lane and submits the marker; fails on a quantum that is not positive.
/// struct Scale(Vec<std::sync::Arc<FakeTimeline>>);
/// impl Stage<i64> for Scale {
///     fn run(&self, quantum: &i64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
///         if *quantum <= 0 {
///             return Err(StageError::Corrupt(format!("bad input {quantum}")));
///         }
///         let lane = cx.lane.expect("a stage that submits has a lane");
///         let marker = self.0[usize::from(lane.0)].submit(Duration::from_millis(5), cx.waits);
///         Ok(Submitted::marker(marker))
///     }
/// }
///
/// let (lanes, timelines) = FakeTimeline::pool(&["compute"]);
/// let stage = Scale(timelines);
/// let harness = StageHarness::new(lanes).on_lane(euhedral_graph::LaneId(0)).unwrap();
///
/// let ran = harness.run(&stage, &3);
/// let marker = ran.result.unwrap().marker.expect("it submitted");
/// assert_eq!(marker.value, 1);
///
/// let failed = harness.run(&stage, &0);
/// assert_eq!(failed.result.unwrap_err(), StageError::Corrupt("bad input 0".into()));
/// assert!(!failed.held);
/// assert!(harness.gate_events().is_empty());
/// ```
pub struct StageHarness<L: Timeline + ?Sized = dyn Timeline> {
    lanes: Arc<LanePool<L>>,
    stage: StageId,
    lane: Option<LaneId>,
    inputs: Vec<Marker>,
    log: Arc<GateLog>,
}

impl<L: Timeline + ?Sized> fmt::Debug for StageHarness<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StageHarness")
            .field("stage", &self.stage)
            .field("lane", &self.lane)
            .field("waits", &self.inputs)
            .finish_non_exhaustive()
    }
}

impl<L: Timeline + ?Sized> StageHarness<L> {
    /// A harness over `lanes` for stage 0, with no lane (a CPU-only stage) and no markers to wait for.
    pub fn new(lanes: Arc<LanePool<L>>) -> Self {
        Self {
            lanes,
            stage: StageId(0),
            lane: None,
            inputs: Vec::new(),
            log: Arc::new(GateLog::default()),
        }
    }

    /// The id the stage sees in [`StageCx::stage`].
    #[must_use]
    pub fn with_stage_id(mut self, stage: StageId) -> Self {
        self.stage = stage;
        self
    }

    /// The lane the stage is given ([`StageCx::lane`], [`StageCx::lane_handle`]). `Err(Invalid)` when the pool has no
    /// such lane.
    pub fn on_lane(mut self, lane: LaneId) -> Result<Self, ControlError> {
        self.lanes.lane(lane)?;
        self.lane = Some(lane);
        Ok(self)
    }

    /// The markers the stage must wait for on the timeline, as the graph would find them: [`StageCx::waits`] holds the
    /// latest marker per lane (merged as the graph merges), without those of the stage's own lane (a lane runs in
    /// order, so it needs no wait for itself). The stage's lane is the one in [`on_lane`](Self::on_lane), whatever the
    /// order of the calls.
    #[must_use]
    pub fn waiting_for(mut self, waits: &[Marker]) -> Self {
        self.inputs.clear();
        for &marker in waits {
            merge_marker(&mut self.inputs, marker);
        }
        self
    }

    /// Calls `stage.run(quantum, ..)` with a context built from the harness's inputs.
    pub fn run<Q>(&self, stage: &dyn Stage<Q, L>, quantum: &Q) -> HarnessRun {
        let held = AtomicBool::new(false);
        let gates = self.log.clone();
        // As the graph: the latest marker per lane, the stage's own lane left out.
        let waits: Vec<Marker> = self
            .inputs
            .iter()
            .copied()
            .filter(|m| Some(m.lane) != self.lane)
            .collect();
        let cx = StageCx::new(self.stage, self.lane, &waits, &self.lanes, &gates, &held)
            .expect("on_lane validated self.lane");
        let result = {
            // As the graph's `run_stage`: a lifecycle lock in `run` is a violation.
            let _hot = HotScope::enter();
            stage.run(quantum, &cx)
        };
        let held = held.load(Ordering::Relaxed);
        // The graph's judgement (`stage_ended`, `held_ended`), with its conditions and messages.
        let breach = match (&result, held) {
            (Ok(_) | Err(StageError::Retry | StageError::Yield | StageError::RetryAt(_)), true) => {
                Some(gate_taken_but_not_held())
            }
            (Err(StageError::Held), false) => Some(held_without_gate()),
            (Ok(submitted), false) => foreign_marker(&self.lanes, submitted),
            _ => None,
        };
        HarnessRun {
            result,
            held,
            breach,
        }
    }

    /// Calls `stage.pass_gate(quantum, ..)`. A gate it takes is spent into [`gate_events`](Self::gate_events).
    pub fn pass_gate<Q>(&self, stage: &dyn Stage<Q, L>, quantum: &Q) -> PassGate {
        let taken = Cell::new(false);
        let gates = self.log.clone();
        let open = {
            // The graph's `arrive` offers a stage from inside a hot scope, but a root with no pending edges is asked at
            // admission outside one: the harness takes the strict side, as a stage's author does not control the topology.
            let _hot = HotScope::enter();
            stage.pass_gate(quantum, GateRef::new(&gates, self.stage, &taken))
        };
        let held = taken.get();
        PassGate {
            open,
            held,
            breach: (!open && !held).then(held_at_gate_without_one),
        }
    }

    /// Calls `stage.abandoned(quantum, home)` with `Some` holding the queue of lane `home` of the
    /// harness's pool when the harness has a lane configured ([`on_lane`](Self::on_lane)) and
    /// `stage.abandoned_may_enqueue()` returns `true`, or `None` for a host-only (no-lane) or
    /// opted-out stage, matching [`StageGraph`](crate::StageGraph). What the hook enqueued is read
    /// from the test's own timeline. (`Stage::retired` takes nothing the harness holds: call it on
    /// the stage.)
    ///
    /// `Err(Invalid)`, with the hook not called, when `home` is a lane the pool lacks and the hook would be given it.
    pub fn abandoned<Q>(
        &self,
        stage: &dyn Stage<Q, L>,
        quantum: &Q,
        home: LaneId,
    ) -> Result<(), ControlError> {
        let home = if self.lane.is_some() && stage.abandoned_may_enqueue() {
            Some(&**self.lanes.lane(home)?)
        } else {
            None
        };
        stage.abandoned(quantum, home);
        Ok(())
    }

    /// How the gates the stage took so far were spent, in order. A gate still held is not in it.
    pub fn gate_events(&self) -> Vec<GateEvent> {
        self.log
            .events
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/testing/stage.rs"]
mod tests;
