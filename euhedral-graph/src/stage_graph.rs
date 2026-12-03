//! Static stage DAGs run per quantum, with submission, completion and external edges
//! (the upstream Java `StageGraph`).
//!
//! A started quantum is a pooled `Run`: the state of one quantum, recycled when the quantum retires, as the graph's
//! frames are recycled through their pool. After warm-up a quantum allocates nothing and takes no lock of its own (the
//! pools are queues whose consumer claim is a try-claim, retried and never waited on):
//!
//! - **The quantum, the cause, the markers** are plain fields of the run, handed from one stage to the next by the
//!   counts that order the run's phases (the Java fields written before a volatile count and read after it).
//! - **The first cause** of a quantum not completing is set by one compare-and-swap (Java `failure.compareAndSet`).
//! - **A stage's output markers** are written by the stage and read by its successors after their final arrival
//!   (Java's plain `marker` and `lane`); a stage merges its inputs from its predecessors when it runs.
//! - **External edges** wait on a closable stack per stage (Java `StageFrame.externals`), sealed `Submitted` when the
//!   stage submitted and `Swept` when its quantum quiesced without it. Each external edge also holds one live count on
//!   its target quantum from [`StageGraph::start`] until it arrives — or, for an [`EdgeKind::Completion`] edge with
//!   upstream markers whose target is unhalted at arrival, until its killable marker frames finish (waiting for marker
//!   completion while the target is unkilled, or canceling immediately without waiting for unreached upstream markers
//!   if the target is killed mid-flight; a target already halted at arrival skips marker frames altogether) — so none
//!   of the target quantum's [`Stage::abandoned`] hooks run while any incoming external edge is still outstanding —
//!   even after a kill or early stage failure (see [`Stage::abandoned`] and [`ExternalEdge`] for the derivation from
//!   `euhedral-core` and `euhedral-data-structures` guarantees).
//! - **The retirement boundary** is the latest marker per used lane (Java `usedLanes`). With lanes that can be controlled
//!   it is Java's `quiesce`: the other lanes join the retire lane on the device and one retirement armed there ends the
//!   quantum (the retire lane is a lane the quantum used: its home lane when it used that, else the lowest it used with
//!   control, and always the home lane when an `abandoned` hook of a stage that names a lane and returns `true` from
//!   [`Stage::abandoned_may_enqueue`] runs, since the hook may enqueue there) (`RetireCell`,
//!   `Completions::after_retired`); over a query-only lane it is one completion per lane. A
//!   host completion that no edge consumes holds a live count until it is done (Java `deferral`). A killed quantum
//!   holds for everything it started, so that no `abandoned` hook runs, and nothing it holds is let go, under work that
//!   may still use it: a completion's entry in `Completions` ends at the next visit after a kill, and hands its
//!   host completion back (`HostBack`), which a pooled frame with no kill switch and no chain then waits for; when the
//!   last frame of a killed quantum ends, the quantum waits for the latest marker of each lane it used, whichever
//!   stage submitted it and whether or not the stage had a completion, before it quiesces (`hold_killed_work`).
//! - **The conclude rule.** A quantum *touches a lane* when one of its stages submitted a marker, a marker was recorded
//!   for it (an external edge brought one, or a later quantum's stage that used it submitted one), or the
//!   [`Stage::abandoned`] hook of a stage that names a lane and returns `true` from [`Stage::abandoned_may_enqueue`]
//!   ran on a home lane that can arm a retirement. A quantum that
//!   touches a lane concludes in the frame of its retirement (or of its last lane's completion). A quantum that
//!   touches none has no device work to retire, and concludes (runs the `retired` hooks, calls `retire`, returns its
//!   run to the pool) where its last hold goes:
//!   - **in its own last frame** when that frame drops the last live count and nothing else holds the quantum: the
//!     frame that ends its last stage, its last host completion or its last external edge's marker, or the frame that
//!     abandons its stages. Its frames are then its stages' and its completions' frames;
//!   - **in one pooled `Retire` frame** when the last hold goes anywhere else: a dropped [`QuantumRef`], a later
//!     quantum's stage releasing its pin, a gate failed from outside, the arrival of an external edge, or a drop inside
//!     another quantum's `retire`. `retire` runs on the thread that took that frame, never inside the call that
//!     dropped the hold, so a `retire` that panics or drops further references stays on its own frame and a chain of
//!     quanta that hold one another concludes one frame at a time. A sink that refuses the frame (it is closing, or
//!     full) has it end in place on the offering thread, with a flat stack (see [`StageGraph::contained_panics`]), and a
//!     panic of `retire` there is contained.
//! - **A `retire` that panics.** Java's `conclude` catches it and records it on the quantum. Here the outcome is
//!   `retire`'s argument, so the quantum has concluded (its run is pooled again and its counts are dropped) when the
//!   panic leaves it: in a frame of the quantum (its own last frame, the pooled `Retire` frame, a retirement frame) it
//!   is rethrown to the executor that ran the frame, and where a refused frame ends in place (an offer the sink
//!   refuses, a gate released into a refusing sink) it is contained, counted in [`StageGraph::contained_panics`] and its payload dropped, so the thread that
//!   offered the frame, and the quantum it works for, go on. A frame that a [`Completions`] source cancels, or drops
//!   with the source, ends in place only after the source completed (shutdown).

#![allow(
    unsafe_code,
    reason = "a run's plain fields are handed from stage to stage by its counts, and external edges are the later quantum's own pooled nodes on an intrusive stack"
)]

use euhedral_data_structures::pool::{PoolRecycler, SharedPool};
use euhedral_data_structures::sync::HotScope;
use std::collections::VecDeque;
use std::fmt;
use std::marker::PhantomData;
use std::mem;
use std::num::NonZeroUsize;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::ptr::NonNull;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::{Duration, Instant};

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::flow_control::RoutingPolicy;
use euhedral_core::frames::{
    FrameBox, FrameError, FrameHeader, NextStep, StepFrame, Stepper, TypedFrame,
};
use euhedral_core::generics::{FrameSink, LatticeSource};
use euhedral_core::impls::{FrameFactory, Recycler};
use euhedral_hardware_utils::affinity;
use euhedral_hashing::hasher_api::mix_with_zero_check;

use crate::completions::{Completions, Ready, Wake};
use crate::lake::{Admission, LakeShard, UnitGuard};
use crate::lanes::{DeviceQueue, LaneId, LanePool, Marker, RetireCell};
use crate::sync::{AtomicU64, AtomicUsize, Ordering, Owned};
use crate::take_all::{Link, Linked, Sealed, TakeAllStack};
use crate::work_lake::{WorkLake, WorkLane, WorkShard};

/// A stage's index in its [`StageGraphSpec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct StageId(pub usize);

/// When an edge is satisfied.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EdgeKind {
    /// When the predecessor *submitted*. The successor orders itself behind the predecessor's
    /// marker on the device (a wait in its own submission), so the host never waits.
    Submission,
    /// When the predecessor's work *completed* (its marker reached, or its completion ready), found
    /// by a [`Completions`] poll. For successors that need the result on the host.
    Completion,
}

/// One stage of a graph.
#[derive(Clone, Debug)]
pub struct StageSpec {
    pub name: &'static str,
    /// `Some(id_hash)`: the stage's frames run on that ordered lane, in the order they are offered
    /// (a stateful device session, a socket). `None`: unordered.
    pub ordered: Option<u64>,
    /// The device lanes able to run the stage's work; empty for a CPU-only stage (Java `host()`): it submits nothing
    /// to a lane and records no marker, and a quantum of such stages alone has no device work to retire (the conclude
    /// rule in the module documentation).
    pub lanes: Vec<LaneId>,
}

/// The shape of a graph: stages, per-stage routing policies, and edges, validated once (acyclic,
/// ids in range, no ordered stage with a locality routing policy) and reused for every quantum.
#[derive(Clone, Debug, Default)]
pub struct StageGraphSpec {
    stages: Vec<StageSpec>,
    routing: Vec<RoutingPolicy>,
    edges: Vec<(StageId, StageId, EdgeKind)>,
}

impl StageGraphSpec {
    pub fn new() -> Self {
        Self::default()
    }

    /// Adds a stage (defaulting to [`RoutingPolicy::Anywhere`]) and returns its index in this
    /// spec. The stage count is unbounded (memory is the caller's responsibility).
    pub fn stage(&mut self, spec: StageSpec) -> StageId {
        let id = StageId(self.stages.len());
        self.stages.push(spec);
        self.routing.push(RoutingPolicy::Anywhere);
        id
    }

    /// Sets the [`RoutingPolicy`] stamped on frames published for `stage`.
    ///
    /// Defaults to [`RoutingPolicy::Anywhere`]. For an unordered stage, a non-`Anywhere` policy
    /// (such as [`RoutingPolicy::CacheLocal`] or [`RoutingPolicy::SocketLocal`]) stamps the
    /// publishing thread's [`CpuInfo`](euhedral_hardware_utils::topology::CpuInfo) as the frame's
    /// origin alongside `policy`, keeping dependent unordered chains on the predecessor's core or
    /// socket without pinning or ordering them (on SMT cores, `CacheLocal` prefers the publishing
    /// worker's CPU while leaving its SMT buddy on the same physical core free to work-steal it).
    ///
    /// Returns [`GraphError::UnknownStage`] if `stage` names no stage in this spec, or
    /// [`GraphError::OrderedRoutingPolicy`] if `stage` is ordered and `policy` is not
    /// [`RoutingPolicy::Anywhere`], leaving the spec unchanged in either case.
    pub fn set_routing_policy(
        &mut self,
        stage: StageId,
        policy: RoutingPolicy,
    ) -> Result<&mut Self, GraphError> {
        let Some(spec) = self.stages.get(stage.0) else {
            return Err(GraphError::UnknownStage(stage));
        };
        if policy != RoutingPolicy::Anywhere && spec.ordered.is_some() {
            return Err(GraphError::OrderedRoutingPolicy { stage, policy });
        }
        self.routing[stage.0] = policy;
        Ok(self)
    }

    /// Returns the [`RoutingPolicy`] configured for `stage`, or `None` if `stage` names no stage
    /// in this spec.
    pub fn routing_policy(&self, stage: StageId) -> Option<RoutingPolicy> {
        self.routing.get(stage.0).copied()
    }

    /// Adds an edge from `from` to `to`. Returns [`GraphError::UnknownStage`] if either id names no
    /// stage in this spec, leaving the spec unchanged.
    pub fn edge(
        &mut self,
        from: StageId,
        to: StageId,
        kind: EdgeKind,
    ) -> Result<&mut Self, GraphError> {
        let n = self.stages.len();
        if from.0 >= n {
            return Err(GraphError::UnknownStage(from));
        }
        if to.0 >= n {
            return Err(GraphError::UnknownStage(to));
        }
        self.edges.push((from, to, kind));
        Ok(self)
    }

    pub fn stages(&self) -> &[StageSpec] {
        &self.stages
    }

    pub fn edges(&self) -> &[(StageId, StageId, EdgeKind)] {
        &self.edges
    }

    /// Checks the ids, routing policies, and that the graph is acyclic.
    pub fn validate(&self) -> Result<(), GraphError> {
        Topology::of(self).map(|_| ())
    }
}

/// What a stage's run submitted.
#[derive(Default)]
pub struct Submitted {
    /// The marker of the device work it queued, if any: successors on other lanes wait for it on
    /// the device; completion edges wait for it to be reached.
    pub marker: Option<Marker>,
    /// A host-side completion other than a marker (a driver call that has to be polled, a model
    /// request), if any: completion edges wait for it.
    pub completion: Option<Box<dyn Ready>>,
}

impl fmt::Debug for Submitted {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Submitted")
            .field("marker", &self.marker)
            .field("completion", &self.completion.is_some())
            .finish()
    }
}

impl Submitted {
    /// A CPU-only stage that finished: every outgoing edge is satisfied at once.
    pub fn done() -> Self {
        Self::default()
    }

    pub fn marker(marker: Marker) -> Self {
        Self {
            marker: Some(marker),
            completion: None,
        }
    }
}

/// What a stage's run answers when it does not submit. `Corrupt` and `Fatal` are failures: the quantum then ends with
/// [`QuantumOutcome::Failed`], its later stages get [`Stage::abandoned`], and it still retires. `Retry` and `Held` are
/// no failures: the stage waits and runs again.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StageError {
    /// This quantum's input was bad (a corrupt packet); the next quantum may be fine.
    Corrupt(String),
    /// The stage's resource is unusable until reconfigured.
    Fatal(String),
    /// The stage's resources are busy (a ring entry, a slot still in use on the device): it runs
    /// again once any lane of the pool completed more work, or after
    /// [`GraphRuntime::retry_backstop`] (a deadline the [`Completions`] poll checks, for a resource
    /// outside the pool). It never ends the quantum; a kill or a stop while it waits does. A stage that waits for
    /// something a thread of its own makes ready holds itself at a gate instead ([`Held`](Self::Held)): nothing polls.
    Retry,
    /// The stage found, while running, that what it needs does not exist yet, and holds itself at a [`Gate`] it took with
    /// [`StageCx::hold`]: it runs again, once, when the gate is released. Not a failure: answered without a gate taken,
    /// or a gate taken and another answer given, it fails the quantum with [`StageError::Fatal`], and so does a
    /// [`Gate::fail`] given `Held` (or `Retry`). It is never the error of a failed quantum. See [`Stage::run`].
    Held,
}

/// The default for [`GraphRuntime::retry_backstop`]: how long a retried stage waits at most for a
/// lane's progress before it runs again.
///
/// Set it longer than any one pass on your devices, so that it fires only when no lane completed
/// anything for that long: a stalled lane, or a busy resource outside the pool. A backstop shorter
/// than a pass fires on every pass, and a firing then means nothing. Twenty milliseconds suits
/// passes of up to about ten.
pub const DEFAULT_RETRY_BACKSTOP: Duration = Duration::from_millis(20);

/// Retried stages, counted by how they ran again (all graphs of a runtime).
#[derive(Debug, Default)]
pub struct RetryCounts {
    retries: AtomicU64,
    progress: AtomicU64,
    backstops: AtomicU64,
}

impl RetryCounts {
    /// Stage runs that answered [`StageError::Retry`].
    pub fn retries(&self) -> u64 {
        self.retries.load(Ordering::Relaxed)
    }

    /// Retried stages woken by a lane's progress.
    pub fn progress(&self) -> u64 {
        self.progress.load(Ordering::Relaxed)
    }

    /// Retried stages woken by [`GraphRuntime::retry_backstop`] (no lane of the pool progressed:
    /// the busy resource is elsewhere).
    pub fn backstops(&self) -> u64 {
        self.backstops.load(Ordering::Relaxed)
    }
}

/// How a quantum ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuantumOutcome {
    Completed,
    Failed {
        stage: StageId,
        error: StageError,
    },
    /// The device work of the quantum failed at its retirement: the failure belongs to no one stage (Java's
    /// `retire(ticket)` fails the quantum without a stage). `cause` is the backend's description of the failure.
    DeviceFailed {
        cause: String,
    },
    /// Its kill switch was set (the work it belonged to was cancelled or superseded).
    Killed,
}

/// What a stage sees while it runs.
pub struct StageCx<'a, L: DeviceQueue + ?Sized = dyn DeviceQueue> {
    pub stage: StageId,
    /// The lane the stage submits to (`None` for a CPU-only stage).
    pub lane: Option<LaneId>,
    /// Markers its submission must wait for on the device: submission-edge predecessors on other
    /// lanes, and external edges. Empty when every predecessor ran on `lane`.
    pub waits: &'a [Marker],
    pub lanes: &'a LanePool<L>,
    /// Where [`hold`](Self::hold) takes the gate from.
    gates: &'a dyn GateSource,
    /// Set when the run took its gate: the frame's own flag (read by the thread that ends the frame, after the run).
    held: &'a AtomicBool,
}

impl<L: DeviceQueue + ?Sized> fmt::Debug for StageCx<'_, L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StageCx")
            .field("stage", &self.stage)
            .field("lane", &self.lane)
            .field("waits", &self.waits)
            .finish_non_exhaustive()
    }
}

impl<'a, L: DeviceQueue + ?Sized> StageCx<'a, L> {
    /// A context for one call made outside a graph (`testing::StageHarness`).
    #[cfg(feature = "testing")]
    pub(crate) fn outside_graph(
        stage: StageId,
        lane: Option<LaneId>,
        waits: &'a [Marker],
        lanes: &'a LanePool<L>,
        gates: &'a dyn GateSource,
        held: &'a AtomicBool,
    ) -> Self {
        Self {
            stage,
            lane,
            waits,
            lanes,
            gates,
            held,
        }
    }
}

impl<L: DeviceQueue + ?Sized> StageCx<'_, L> {
    /// The lane the stage was given, as the pool holds it: for a pool of a backend's shared lane type, the handle the
    /// stage submits its device work to, from whichever worker runs it. `None` for a CPU-only stage.
    ///
    /// The stage orders itself behind [`waits`](Self::waits) on the lane, submits, and returns the marker of its work
    /// in [`Submitted::marker`]; the graph awaits nothing for it.
    pub fn lane_handle(&self) -> Option<&Arc<L>> {
        self.lane.map(|lane| self.lanes.lane(lane))
    }

    /// Holds the stage at a [`Gate`] from inside [`Stage::run`]: for a stage that finds, while it runs, that what it needs
    /// is not ready. The stage hands the gate to whoever makes that state ready, and answers
    /// [`Err(StageError::Held)`](StageError::Held). The contract is on [`Stage::run`].
    ///
    /// # Panics
    ///
    /// If the run already took its gate (a stage takes one gate per run). The quantum then fails with
    /// [`StageError::Fatal`], and the gate taken first stays valid.
    pub fn hold(&self) -> Gate {
        assert!(
            !self.held.swap(true, Ordering::Relaxed),
            "a stage takes one gate per run"
        );
        self.gates.hold_gate_in_run(self.stage)
    }
}

/// One stage's work for a quantum `Q`. It computes or submits, and returns; it never waits.
///
/// # Dropping
///
/// A stage's own state (what its fields own) is dropped when the last holder of its `Arc` goes: no earlier than the
/// last of its graph's handle and runs, and later if a caller kept a clone. When it is the graph's last, the graph and
/// its runs have already let go of the runtime's lanes (see [`StageGraph`]), so a stage may carry a token whose drop
/// tells an owner that the graph no longer holds the lanes. Only the graph's and its runs' references are covered: a
/// [`GraphRuntime`] someone else cloned keeps the pool.
pub trait Stage<Q, L: DeviceQueue + ?Sized = dyn DeviceQueue>: Send + Sync {
    /// Runs the stage for `quantum`: it computes or submits, and returns; it never waits.
    ///
    /// # Holding from `run`
    ///
    /// A stage that finds, while running, that the state it needs is not ready (an input some other work is still
    /// producing) takes its [`Gate`] with [`StageCx::hold`] and answers [`Err(StageError::Held)`](StageError::Held). It
    /// hands the gate to whatever makes the state ready, which releases it ([`Gate::release`]) or fails it
    /// ([`Gate::fail`]). The stage then runs again exactly once per release, with nothing retried and nothing allocated.
    /// The contract, with no tolerance:
    ///
    /// - **Who may release.** The one holder of the [`Gate`], once, from any thread that may publish frames, including
    ///   the thread running the stage before `run` returns. The gate is moved, so it is spent at most once.
    /// - **A run holds the stage, it does not end it.** The answer `Held` submits nothing and satisfies no edge: no
    ///   marker, no completion, the stage's successors keep waiting, and its live count stays with the gate, so the
    ///   quantum cannot retire while a gate is out. The stage's `retired` hook runs at the end of the quantum
    ///   (`committed` false) as for any stage that ran without submitting, and its `abandoned` hook runs if it never
    ///   submits.
    /// - **Exactly once after a release.** Each release publishes the stage once and `run` is called once more, on a new
    ///   frame, with a new [`StageCx`] (its `waits` and lane are chosen as for any run). [`Stage::pass_gate`] is not
    ///   asked again. The second run may hold again.
    /// - **Release before `run` returns.** A gate released while the run that took it is still going does not publish
    ///   the stage beside it: the stage is published when `run` returns `Held`, and the run after that starts after
    ///   this one ended. Everything the releaser wrote before releasing is visible to that run.
    /// - **Kill and stop.** The gate keeps the quantum live as it keeps any stage, so a killed or failed quantum retires
    ///   only once the gate is spent. Released after a kill or a failure, the stage is published and ends without
    ///   running (the quantum is killed or failed already), and its count is dropped; it is abandoned exactly once, at the
    ///   quantum's boundary, like any stage that never submitted. A holder that learns of a kill releases the gate, fails
    ///   it or drops it; any of the three is harmless, and with the kill switch set each ends the quantum as
    ///   [`QuantumOutcome::Killed`] (the kill is noted before the failure of a `fail` or a drop, so it is the first
    ///   cause), unless the quantum had failed already: the first cause stands.
    /// - **Fail and drop.** [`Gate::fail`] fails the quantum with the given error, as for a gate taken in
    ///   [`pass_gate`](Self::pass_gate): the stage does not run again and the count is dropped. A gate dropped unspent
    ///   fails the quantum with [`StageError::Fatal`] the same way, and `Held` or `Retry` given to `fail` become
    ///   `Fatal` (they are no failures). Both before `run` returns drop the count when `run` returns.
    /// - **Retry untouched.** `Held` is no [`StageError::Retry`]: nothing is registered with the completions, and
    ///   [`RetryCounts`] do not move.
    /// - **A stage that breaks the contract fails the quantum.** `Held` answered with no gate taken, a gate taken and
    ///   another answer given (`Ok`, `Retry`; an error stands as the cause), or a second [`StageCx::hold`] in one run
    ///   (a panic): the quantum fails with [`StageError::Fatal`] (a panic in `run` after a gate was taken included), the
    ///   stage does not run again, and the gate it took is still held until its holder spends it: the count stays with
    ///   it, and spending it is harmless. An `Ok` answer's work counts all the same: its marker joins the quantum's
    ///   boundary and its host completion keeps the quantum live until it is ready, as for a stage that submitted in a
    ///   quantum that stopped meanwhile.
    fn run(&self, quantum: &Q, cx: &StageCx<'_, L>) -> Result<Submitted, StageError>;

    /// Called once per quantum, when the stage's last incoming edge arrived and before it is published (Java
    /// `StageFrame.passGate`): `true` lets it be published now; `false` holds it, and the stage must then have taken a
    /// [`Gate`] from `gate` ([`GateRef::hold`], which consumes it: a stage takes its gate once) and release it (from any
    /// thread that may publish frames, once) when whatever it waits for exists. A held stage keeps the quantum live. This
    /// is how a stage waits for host-side readiness without polling: the work that makes it ready releases the gate, so
    /// no stream ever waits for the host and nothing retries. A `pass_gate` that panics fails the quantum.
    ///
    /// Taking a gate means holding the stage whatever this returns (a `true` after [`GateRef::hold`] is ignored): the
    /// gate's holder publishes it.
    ///
    /// A wait that only running can find (the stage starts, and the state it needs is not ready) holds the stage from
    /// [`run`](Self::run) instead: [`StageCx::hold`] and [`StageError::Held`].
    fn pass_gate(&self, quantum: &Q, gate: GateRef<'_>) -> bool {
        let _ = (quantum, gate);
        true
    }

    /// The quantum ended without this stage submitting: it never ran (the quantum was killed, or a predecessor failed),
    /// or it ran and failed (Java `StageFrame.abandoned(home)`). Called once, at the quantum's boundary, in stage order,
    /// after the quantum's other lanes joined the retire lane (the `home` lane when an unsubmitted stage may enqueue on
    /// it; when the lanes have control: a query-only lane cannot join, and the hook then runs without the join, and a
    /// hook given a query-only lane has nothing to enqueue on it) and before the retirement is armed on it (the
    /// retirement of a quantum with an unsubmitted stage that names a lane and returns `true` from
    /// [`abandoned_may_enqueue`](Self::abandoned_may_enqueue) is armed on `home`; a stage that names no lane or opts
    /// out by returning `false` does host work only, and `home` does not cover it). If that retirement cannot be armed
    /// on a home lane that has control, the quantum
    /// is noted as `DeviceFailed` (a quantum whose hook ran already has an earlier cause, which stands: the first cause
    /// wins), because what the hooks submitted is not covered, and the quantum still retires. So what the hook submits
    /// to `home` is ordered after the quantum's device work and covered by its retirement: a stage that enqueued part of
    /// its work and then failed releases its buffers here, behind work that may still read them.
    ///
    /// The `home` argument structurally enforces this contract: stages that name a lane ([`StageSpec::lanes`]) and
    /// return `true` from [`abandoned_may_enqueue`](Self::abandoned_may_enqueue) (the default) receive `Some(home)`,
    /// covered by a home-lane retirement. Stages that name no lane or opt out by returning `false` receive `None`,
    /// preventing an uncovered hook from enqueuing device work on `home`: the hook still runs at the same place for
    /// host-only cleanup, and when no unsubmitted stage may enqueue on `home`, a quantum that touched no lane concludes
    /// without arming a retirement (and one that touched other lanes retires on a lane it used instead of joining
    /// `home`).
    ///
    /// # Ordering with external edges
    ///
    /// None of a quantum's `abandoned` hooks run while any [`ExternalEdge`] targeting that quantum is still
    /// outstanding — even if the quantum's kill switch is already set or an earlier stage in the quantum has already
    /// failed. Every `abandoned` hook runs strictly after every incoming [`ExternalEdge`] has arrived — whether the
    /// upstream stage submitted normally or its upstream quantum quiesced and swept its waiters after running its own
    /// `abandoned` hooks. For an [`EdgeKind::Completion`] edge carrying upstream markers, if the target quantum is
    /// unhalted at arrival the edge's live hold passes to killable marker frames: an unkilled failing target still
    /// waits for those upstream markers to complete before `abandoned` runs, whereas killing the target mid-flight
    /// cancels those marker frames immediately so `abandoned` runs without waiting for unreached upstream markers (and a
    /// target already halted at arrival skips marker frames altogether). With multiple incoming external edges,
    /// `abandoned` runs only after the last external edge arrives (and any still-live completion marker frames finish).
    ///
    /// **Derivation from lower-crate guarantees.**
    ///
    /// - `euhedral-core`: [`AbstractExecutor::run`](euhedral_core::generics::AbstractExecutor::run) finishes every
    ///   offered [`Frame`] through exactly one finalizer ([`Frame::do_finally`] or [`Frame::do_finally_with_error`]) —
    ///   skipping `execute` for a killed [`FrameHeader`] while still calling `do_finally` — and [`FrameSink::offer`]
    ///   either accepts a frame or hands that same frame back in `Err` (where the graph ends it in place). Every stage
    ///   and completion frame of both upstream and target quanta therefore accounts for its live count exactly once,
    ///   and upstream quanta drain to either submission or quiesce instead of silently dropping waiting edges.
    /// - `euhedral-data-structures`: the release-acquire slot publication of its lock-free queues
    ///   ([`MpmcQueue`] for the graph's run and frame pools, and
    ///   [`MpscQueue`](euhedral_data_structures::queues::MpscQueue) / partitioned queues in sinks and
    ///   [`Completions`]) orders run initialization and frame writes before any worker executes or finalizes a frame
    ///   and orders a retired run's unbind before reuse.
    /// - Combined in `StageGraph`: [`StageGraph::start`] initializes the quantum's atomic live count (`Release`) with
    ///   one hold per incoming [`ExternalEdge`] before offering any root frame or subscribing any edge; each upstream
    ///   stage's intrusive `TakeAllStack` delivers every subscribed edge exactly once via its winning `AcqRel` seal
    ///   (`Submitted` on submission, or `Swept` at quiesce after the upstream quantum's own `abandoned` hooks) or
    ///   immediate `Err` refusal; that edge's live hold is dropped (`AcqRel` `fetch_sub`) only after arrival (or, for
    ///   an [`EdgeKind::Completion`] edge with upstream markers whose target is unhalted at arrival, after its last
    ///   killable marker frame finishes — on marker completion while unkilled, or on cancellation if the target is
    ///   killed mid-flight); and quiesce — the sole caller of `abandoned` — runs only on the live count's final
    ///   `1 -> 0` transition (once `hold_killed_work` has no unreached device markers left to hold). Every write before
    ///   an upstream stage submits or finishes its own `abandoned` hooks therefore happens-before `abandoned` on the
    ///   target quantum.
    fn abandoned(&self, quantum: &Q, home: Option<&L>) {
        let _ = (quantum, home);
    }

    /// Whether [`abandoned`](Self::abandoned) may enqueue device work on `home`.
    ///
    /// Defaults to `true` so a stage that names a lane ([`StageSpec::lanes`]) receives `Some(home)`
    /// in [`abandoned`](Self::abandoned) and keeps a home-lane retirement covering it unless it
    /// opts out. Returning `false` declares that `abandoned` enqueues nothing on `home` (host-only
    /// cleanup or the default no-op): `abandoned` still runs but receives `None` for `home`
    /// (structurally preventing uncovered device enqueues), and when no unsubmitted stage may
    /// enqueue on `home`, the graph does not force a home-lane retirement (a quantum that touched
    /// no lane concludes without arming a retirement; one that touched other lanes retires on a
    /// lane it used instead of joining `home`).
    ///
    /// Read once when the [`StageGraph`] is built. Ignored when [`StageSpec::lanes`] is empty (a
    /// host-only stage always receives `None` and enqueues nothing on any lane).
    fn abandoned_may_enqueue(&self) -> bool {
        true
    }

    /// The quantum's device work ended (its boundary was reached and settled) and this stage ran: the place to release
    /// what the stage kept for its work, such as the host buffers a copy read, which its quantum holds (Java
    /// `StageFrame.retired`). Called once, in the retirement frame (or, for a quantum that touched no lane, in its own
    /// last frame or in one pooled frame: the conclude rule in the module documentation) on the thread that runs that
    /// frame (a worker, or the thread that offered it to a sink that refused it), in stage order, before the quantum
    /// is handed to `retire`. `committed` is true only when the whole quantum succeeded and this stage submitted:
    /// publish externally visible state then, and release temporary resources either way.
    fn retired(&self, quantum: &Q, committed: bool) {
        let _ = (quantum, committed);
    }
}

/// What a [`Gate`] releases into: a quantum's run, whatever its types.
pub(crate) trait GateTarget: Send + Sync {
    /// Publishes `stage`, held by its gate, once: a gate already spent (released or failed) does nothing. A lake
    /// that no longer takes frames ends the stage in place, so the held count is always dropped.
    fn release_gate(self: Arc<Self>, stage: StageId);

    /// Fails the quantum with `error` and drops `stage`'s held count: the stage never runs. Once, as `release_gate`.
    fn fail_gate(self: Arc<Self>, stage: StageId, error: StageError);
}

/// What a stage is given in [`Stage::pass_gate`] to take a [`Gate`] (inside [`Stage::run`] it is [`StageCx::hold`]). It is
/// moved by [`hold`](Self::hold), so a stage cannot take two gates:
///
/// ```compile_fail,E0382
/// use euhedral_graph::{GateRef, Stage, StageCx, StageError, Submitted};
///
/// struct Twice;
/// impl Stage<u64> for Twice {
///     fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
///         Ok(Submitted::done())
///     }
///     fn pass_gate(&self, _: &u64, gate: GateRef<'_>) -> bool {
///         let first = gate.hold();
///         let second = gate.hold(); // use of moved value: the gate is taken once
///         drop((first, second));
///         false
///     }
/// }
/// ```
pub struct GateRef<'a> {
    source: &'a dyn GateSource,
    stage: StageId,
    /// Set when the stage takes a gate: the arrival's own flag, on its stack.
    taken: &'a std::cell::Cell<bool>,
}

#[cfg(feature = "testing")]
impl<'a> GateRef<'a> {
    /// A reference for one call made outside a graph (`testing::StageHarness`).
    pub(crate) fn outside_graph(
        source: &'a dyn GateSource,
        stage: StageId,
        taken: &'a std::cell::Cell<bool>,
    ) -> Self {
        Self {
            source,
            stage,
            taken,
        }
    }
}

/// What a [`GateRef`] and a [`StageCx`] take a gate from.
pub(crate) trait GateSource: Sync {
    /// A gate for `stage`, which is not running: it is being asked whether it may be published.
    fn hold_gate(&self, stage: StageId) -> Gate;
    /// A gate for `stage` from inside its run.
    fn hold_gate_in_run(&self, stage: StageId) -> Gate;
}

impl GateRef<'_> {
    /// Holds the stage: it is published when the returned [`Gate`] is released. Consumes the reference, so it is called
    /// once, inside [`Stage::pass_gate`], which then returns `false`.
    pub fn hold(self) -> Gate {
        self.taken.set(true);
        self.source.hold_gate(self.stage)
    }
}

impl fmt::Debug for GateRef<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GateRef")
            .field("stage", &self.stage)
            .finish_non_exhaustive()
    }
}

/// A stage held at its gate (Java `StageFrame.releaseGate`). Release it once, from any thread that may publish frames (a
/// frame's `do_finally`, a [`Completions`] continuation): the stage is then published and runs. It is moved, so it is
/// released at most once. Dropping it unreleased fails the quantum (a stage nobody will publish would keep the quantum
/// live for ever).
///
/// A gate taken in [`Stage::pass_gate`] holds the stage before its first run; one taken in [`Stage::run`]
/// ([`StageCx::hold`]) holds it after a run that found its input not ready. The release publishes the stage in both,
/// exactly once; the contract of the second is on [`Stage::run`].
pub struct Gate {
    held: Option<(Arc<dyn GateTarget>, StageId)>,
}

impl Gate {
    /// A gate that spends into `target`.
    #[cfg(feature = "testing")]
    pub(crate) fn into_target(target: Arc<dyn GateTarget>, stage: StageId) -> Self {
        Self {
            held: Some((target, stage)),
        }
    }

    /// Publishes the held stage. If the quantum ended its stages meanwhile (it was killed or failed), the stage is
    /// published all the same and ends without running, dropping its count. A gate taken in `run`, released before that
    /// run returned, publishes the stage when it returns.
    pub fn release(mut self) {
        if let Some((target, stage)) = self.held.take() {
            target.release_gate(stage);
        }
    }

    /// The gate cannot be released because what the stage waits for failed: the quantum fails with `error`, and the held
    /// stage's count is dropped. `Retry` and `Held` are no failures, so a gate failed with either fails the quantum with
    /// [`StageError::Fatal`]. If the quantum's kill switch is set, the quantum ends as [`QuantumOutcome::Killed`] instead,
    /// whichever way the gate is spent (release, `fail` or drop), unless the quantum had failed already: the first cause stands.
    pub fn fail(mut self, error: StageError) {
        if let Some((target, stage)) = self.held.take() {
            let error = match error {
                StageError::Retry | StageError::Held => StageError::Fatal(format!(
                    "a gate was failed with {error:?}, which is no failure"
                )),
                failure => failure,
            };
            target.fail_gate(stage, error);
        }
    }
}

impl Drop for Gate {
    fn drop(&mut self) {
        if let Some((target, stage)) = self.held.take() {
            target.fail_gate(
                stage,
                StageError::Fatal("a stage's gate was dropped without being released".into()),
            );
        }
    }
}

impl fmt::Debug for Gate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Gate")
            .field("stage", &self.held.as_ref().map(|h| h.1))
            .finish()
    }
}

/// The RustEE side a graph publishes through.
pub struct GraphRuntime<L: DeviceQueue + ?Sized = dyn DeviceQueue> {
    pub completions: Arc<Completions>,
    pub lanes: Arc<LanePool<L>>,
    /// Shared by the runtime's graphs.
    pub retries: Arc<RetryCounts>,
    /// How long a retried stage waits at most for a lane's progress before it runs again; see
    /// [`DEFAULT_RETRY_BACKSTOP`].
    pub retry_backstop: Duration,
}

impl<L: DeviceQueue + ?Sized> Clone for GraphRuntime<L> {
    fn clone(&self) -> Self {
        Self {
            completions: self.completions.clone(),
            lanes: self.lanes.clone(),
            retries: self.retries.clone(),
            retry_backstop: self.retry_backstop,
        }
    }
}

impl<L: DeviceQueue + ?Sized> fmt::Debug for GraphRuntime<L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GraphRuntime")
            .field("lanes", &self.lanes.len())
            .finish_non_exhaustive()
    }
}

/// Where a call that drops a quantum's last live count, or its last hold, comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ends {
    /// The end of one of the quantum's own frames (a stage, a completion, an external edge's marker, a retry): the call
    /// that drops the last count is the last frame of the quantum.
    OwnFrame,
    /// Anything else: a dropped [`QuantumRef`], a later quantum's stage releasing its pin, a gate failed from outside
    /// the quantum, the arrival of an external edge, admission.
    Elsewhere,
}

/// A started quantum, for later quanta's external edges.
///
/// **It pins the quantum:** a quantum retires only once its own stages are done *and* every clone
/// of its `QuantumRef` has been dropped, so a later quantum that names it in an [`ExternalEdge`]
/// can still use its results. Drop it at once when nothing will depend on the quantum (`let _ =
/// graph.start(..)?;`); to keep quantum n's results for n+1, hold n's ref until n+1's
/// [`StageGraph::start`] has taken its edge (the edge holds its own clone until its stage used it),
/// and drop held refs on a kill or at the end of the stream, or that quantum never retires.
///
/// Dropping the last reference of a quantum that ended runs no `retire` on the dropping thread: the quantum concludes in
/// one pooled frame (and a quantum's state may hold references of earlier quanta, which then conclude in their own
/// frames, one after another). A sink that refuses the frame (it is closing, or full) has it end in place on the
/// dropping thread, and a panic of `retire` there is contained.
pub struct QuantumRef {
    /// The pinned quantum; taken by the drop, which lets go of one hold.
    run: Option<Arc<dyn Upstream>>,
}

impl fmt::Debug for QuantumRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("QuantumRef").finish_non_exhaustive()
    }
}

/// A dependency of a new quantum's stage `to_stage` on stage `from_stage` of an earlier quantum:
/// the temporal window of a stage on a window of earlier quanta, a pair of neighbours, carried
/// state. It holds a live count of the earlier quantum until it arrives, so the earlier quantum
/// cannot retire (release its resources) before the later one has used it.
///
/// Precisely: the edge arrives when `from_stage` submitted (a [`Submission`](EdgeKind::Submission)
/// edge: `to_stage` waits for its markers on the device) or once those markers are reached (a
/// [`Completion`](EdgeKind::Completion) edge; a host completion of `from_stage` is not shared). If
/// `from_stage` will never run (its quantum was killed or failed), the edge arrives anyway, with
/// every marker that quantum submitted, and those its own external edges brought (so the order of the quanta before it
/// is kept). The earlier quantum stays pinned until `to_stage` has submitted (its marker joins the earlier quantum's
/// retirement boundary) or been abandoned.
///
/// # Hold on the target quantum's `Stage::abandoned` hooks
///
/// Each `ExternalEdge` also holds one live count on the **target** quantum from [`StageGraph::start`] until the edge
/// arrives — or, for a [`Completion`](EdgeKind::Completion) edge with upstream markers whose target is unhalted at
/// arrival, until its killable marker frames finish (waiting for marker completion while the target is unkilled, or
/// canceling immediately without waiting for unreached upstream markers if the target is killed mid-flight; a target
/// already halted at arrival skips marker frames altogether). While any `ExternalEdge` targeting a quantum is still
/// outstanding, none of that quantum's [`Stage::abandoned`] hooks run — even if the quantum is already killed or an
/// earlier stage failed. With multiple external edges targeting the same quantum, [`Stage::abandoned`] runs only after
/// the last edge arrives (and any still-live completion marker frames finish), and every write before an upstream stage
/// submits or finishes its own `abandoned` hooks happens-before `abandoned` on the target quantum.
///
/// **Derivation from lower-crate guarantees.** This follows from `euhedral-core`'s single-finalizer frame lifecycle
/// ([`AbstractExecutor::run`](euhedral_core::generics::AbstractExecutor::run) calls [`Frame::do_finally`] or
/// [`Frame::do_finally_with_error`] once per frame, including killed frames, and [`FrameSink::offer`] returns any
/// refused frame in `Err` to be ended in place) and `euhedral-data-structures`'s release-acquire queue publication
/// ([`MpmcQueue`] run/frame pools and [`MpscQueue`](euhedral_data_structures::queues::MpscQueue) sinks/completions),
/// together with `StageGraph`'s `Release`/`AcqRel` live count (`roots + 1 + edges` at `start`, decremented on arrival
/// or when its killable completion marker frames finish) and each upstream stage's `AcqRel`-sealed `TakeAllStack`
/// (sealed `Submitted` on submission or `Swept` at quiesce after the upstream quantum's own [`Stage::abandoned`] hooks).
#[derive(Clone, Debug)]
pub struct ExternalEdge {
    pub from: QuantumRef,
    pub from_stage: StageId,
    pub to_stage: StageId,
    pub kind: EdgeKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GraphError {
    UnknownStage(StageId),
    Cycle(Vec<StageId>),
    /// The number of stage implementations differs from the spec's stages.
    StageCount {
        spec: usize,
        given: usize,
    },
    /// An ordered stage cannot combine with a non-`Anywhere` routing policy because different
    /// publishing threads would stamp different origins and split one ordered stream across cores.
    OrderedRoutingPolicy {
        stage: StageId,
        policy: RoutingPolicy,
    },
    /// The graph takes no new quantum: [`StageGraph::complete_gracefully`] closed it, or its lake did.
    Closed,
}

impl fmt::Display for GraphError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownStage(id) => write!(f, "unknown stage {}", id.0),
            Self::Cycle(ids) => write!(
                f,
                "cycle through stages {:?}",
                ids.iter().map(|s| s.0).collect::<Vec<_>>()
            ),
            Self::StageCount { spec, given } => {
                write!(f, "{given} stages given for a spec of {spec}")
            }
            Self::OrderedRoutingPolicy { stage, policy } => write!(
                f,
                "ordered stage {} cannot use routing policy {policy:?}",
                stage.0
            ),
            Self::Closed => f.write_str("the graph takes no new quantum"),
        }
    }
}

impl std::error::Error for GraphError {}

/// Why [`StageGraph::start`] refused a quantum, handing `quantum` back to the caller.
#[derive(PartialEq, Eq)]
pub struct StartError<Q> {
    pub quantum: Q,
    pub error: GraphError,
}

impl<Q> fmt::Debug for StartError<Q> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StartError")
            .field("error", &self.error)
            .finish_non_exhaustive()
    }
}

impl<Q> fmt::Display for StartError<Q> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.error.fmt(f)
    }
}

impl<Q> std::error::Error for StartError<Q> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}

/// A validated graph whose quanta run on RustEE.
///
/// - [`start`](Self::start) binds a quantum and publishes its roots (once its external edges
///   arrived). The last arrival at a stage publishes it; the graph never scans for ready work.
/// - Each quantum counts its published frames, armed completion edges, host completions and incoming external edges. At zero
///   no stage can run again; the quantum's retirement boundary is armed with [`Completions`] (Java `quiesce`: the
///   lanes it used join a retire lane (one it used) on the device and one retirement is armed there; lanes with no control
///   get one completion per lane). The retirement frame runs each attempted stage's [`Stage::retired`] hook and hands
///   the quantum and its [`QuantumOutcome`] to `retire`. A quantum that touched no lane (see the module's conclude
///   rule) has no boundary: its own last frame runs the hooks and hands the quantum over, or, when the last hold goes
///   elsewhere (a dropped [`QuantumRef`], a later quantum's release), one pooled frame does.
/// - A killed quantum's frames are skipped by RustEE and their `do_finally` drops their counts; its
///   stages get [`Stage::abandoned`], but only once every incoming [`ExternalEdge`] targeting the quantum has arrived
///   and everything it started has ended: a host completion is ready
///   (the kill ends the completion's entry in the source at its next visit, whatever the stage's order, and the
///   graph then waits for the host completion itself, in a frame no kill ends), and the latest marker of each lane
///   the quantum used is reached, whichever stage submitted it and whether or not it returned a completion. So no
///   `abandoned` hook runs, and nothing the quantum holds is let go, under work that may still use it. A kill is found
///   at the next visit of the source: nothing wakes it. A host completion that never gets ready (or a marker a lane
///   never reaches) holds the quantum for ever, and so do the later quanta waiting on its stages that never submitted (they are released when
///   the quantum quiesces).
/// - **A quantum is pooled.** `start` takes a retired quantum's state from the graph's pool (a
///   bounded queue) and `retire` gives it back, as frames go back to theirs; the stage, arrival,
///   boundary and retirement frames are pooled the same way. After warm-up, a quantum allocates
///   nothing and takes no lock of its own on its way (a take from a pool retries the queue's try-claim; it
///   never waits). A stage that returns a host completion allocates it, and
///   a completion that waits for both a marker and a host completion allocates its wake-up (a host completion alone
///   is polled through a slot of the pooled completion frame: no allocation of the graph's). A retried stage's
///   wake-up is pooled with its run: a retry allocates nothing. A kill allocates the `Vec` of the markers its quantum
///   waits for, and a host completion it ended before it was ready is registered again in a pooled frame.
///
/// More precisely:
/// - **Lanes:** each stage's lane is continued by exactly one successor, its critical successor
///   (the one on the longest submission path through it; the first listed on ties). A stage with
///   device lanes continues the lane of the predecessor it is the critical successor of, when
///   allowed; a root continues its run's home lane (taken in turn over the compute lanes), and every other branch of
///   a fan-out takes a lane by the pool's [`Placement`](crate::lanes::Placement) ([`LanePool::choose`]). A join continues a predecessor's lane only if it is that
///   predecessor's critical successor, and waits on the markers of its other predecessors.
/// - **Waits:** a stage's [`StageCx::waits`] hold, per lane, the latest marker of its submission
///   predecessors and external edges, minus its own lane's. A stage that submitted no marker
///   (CPU-only) passes its inputs on, so device order is kept through it.
/// - **The boundary** is the latest marker per lane of everything the quantum submitted (plus the
///   markers of later quanta's stages that used it through external edges, and those of external
///   edges, whatever became of their stages). Every lane used is covered. A host
///   completion holds the quantum live until it is ready, so the quantum retires after it, also when a kill ends
///   its entry first (it is waited for again, in a frame with no kill switch); a killed quantum also holds for the
///   latest marker of each lane it used.
/// - **The outcome** is the first of: a stage's failure (an `Err`, or a panic as
///   [`StageError::Fatal`]), or the kill switch found set before a stage or edge ran. Otherwise it
///   is [`QuantumOutcome::Completed`].
/// - **Gates:** a stage may hold itself before it is published ([`Stage::pass_gate`]) or after it started, from inside
///   its run ([`StageCx::hold`], answering [`StageError::Held`]). A held stage keeps its live count, so the quantum
///   cannot retire while a gate is out; the release publishes the stage once. No retry is involved, and nothing is
///   allocated.
/// - **Stage frames** carry the quantum's kill switch, are ordered by [`StageSpec::ordered`] or
///   else unordered, and run the stage in `execute` (RustEE turns a panic there into
///   `do_finally_with_error`).
/// - **Order across quanta:** an ordered stage's frames run in the order they are published.
///   Successors through submission edges are published by the predecessor's frame; through
///   completion edges, by an arrival frame on the predecessor's ordered lane (completions are
///   emitted in registration order), so an ordered predecessor's order carries over to an ordered
///   successor (a fetch → parse chain).
///
/// - **Lanes at drop.** The graph and its runs let go of their references to the runtime's lane pool before they drop
///   their stages, and the [`Completions`] source, once it has offered a graph's frames, holds nothing for them: not an
///   upgrade of the pool and not the operations it was given for a stage (a marker-and-host wait, a retry wake-up). So
///   when the last of the graph handle and its runs is gone, the stages' own state (dropped no earlier than that: a
///   caller's clone of a stage's `Arc` outlives the graph) is dropped while the graph and its runs hold none of the
///   runtime's lanes for it. An owner may take the drop of a token a stage holds to mean that. Limits: the source may
///   still upgrade the pool briefly, for one marker query (backend code), while it scans any marker entry of any graph
///   sharing it, so the pool's last reference can drop on a polling worker: a lane teardown must be safe there, or the
///   owner must complete the `Completions` first. A [`GraphRuntime`] clone someone else holds keeps the pool; a stage's
///   host completion, and any other operation the application registered, is the application's own; and
///   [`Completions::pending`] is no signal (it drops when a frame is handed out, which can be before the frame ends).
pub struct StageGraph<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static = dyn DeviceQueue> {
    core: Arc<Core<Q, L>>,
    /// Retired runs, for the next quanta.
    runs: SharedPool<Arc<Run<Q, L>>>,
}

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> fmt::Debug for StageGraph<Q, L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StageGraph")
            .field("stages", &self.core.spec.stages.len())
            .field("live", &self.core.live.load(Ordering::Relaxed))
            .finish_non_exhaustive()
    }
}

/// What every run of a graph shares: the shape, the stages, the runtime, and the frame pool. Immutable but for its
/// counters and the pool.
///
/// Field order is a guarantee: fields drop in declaration order, and `runtime` (which holds the lane pool) is first, so
/// it is released before `stages` drop. Whatever a stage's own state does as it drops (an owner's token that starts
/// tearing the lanes down) finds the graph holding none of the runtime's lanes through `Core`.
struct Core<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> {
    runtime: GraphRuntime<L>,
    spec: StageGraphSpec,
    stages: Vec<Arc<dyn Stage<Q, L>>>,
    topology: Topology,
    /// Per-stage flag precomputed at graph build: whether the stage names a lane and its
    /// `abandoned` hook may enqueue device work on `home`.
    abandoned_may_enqueue: Box<[bool]>,
    retire: Box<dyn Fn(Q, QuantumOutcome) + Send + Sync>,
    live: AtomicUsize,
    seeds: AtomicU64,
    /// Where the graph's work goes: its lake, whose lanes pool the frames of every run of the graph.
    backend: Backend<Q, L>,
    /// Structural counter for unit tests verifying per-stage external-edge traversal complexity.
    #[cfg(test)]
    ext_visits: AtomicUsize,
}

/// The id hash of a graph's unordered frames (their routing hash is randomized per frame).
const UNORDERED: u64 = 0x5747_e6a9_0f10_77a1;
const NO_LANE: u32 = u32::MAX;

/// Adds `marker` to `markers`, keeping the latest per queue and lane (a lane runs in order, so it covers
/// the earlier ones).
pub(crate) fn merge(markers: &mut Vec<Marker>, marker: Marker) {
    match markers
        .iter_mut()
        .find(|m| m.queue == marker.queue && m.lane == marker.lane)
    {
        Some(m) => m.value = m.value.max(marker.value),
        None => markers.push(marker),
    }
}

/// Whether `marker` is of a lane of `lanes`, and of that lane's queue. (`testing::StageHarness` judges answers with it.)
pub(crate) fn is_pool_marker<L: DeviceQueue + ?Sized>(lanes: &LanePool<L>, marker: Marker) -> bool {
    usize::from(marker.lane.0) < lanes.len() && lanes.lane(marker.lane).id() == marker.queue
}

/// The failure of a stage whose marker names a queue that is no lane of `lanes`: the boundary could never reach it.
pub(crate) fn foreign_marker<L: DeviceQueue + ?Sized>(
    lanes: &LanePool<L>,
    submitted: &Submitted,
) -> Option<StageError> {
    let marker = submitted.marker?;
    (!is_pool_marker(lanes, marker)).then(|| {
        StageError::Fatal(format!(
            "a marker of {} is no lane {} of the lane pool",
            marker.queue, marker.lane.0
        ))
    })
}

/// The failure of a stage that answered `Held` in a run that took no gate.
pub(crate) fn held_without_gate() -> StageError {
    StageError::Fatal("a stage answered Held without taking a gate".into())
}

/// The failure of a stage that took a gate in `run` and answered `Ok` or `Retry`.
pub(crate) fn gate_taken_but_not_held() -> StageError {
    StageError::Fatal("a stage that took a gate in run did not answer Held".into())
}

/// The failure of a stage whose `pass_gate` returned `false` without taking a gate.
pub(crate) fn held_at_gate_without_one() -> StageError {
    StageError::Fatal("a stage held itself at its gate without taking one".into())
}

/// The edges of a validated spec, by stage.
#[derive(Debug)]
struct Topology {
    successors: Vec<Vec<(StageId, EdgeKind)>>,
    /// The stages whose submission edges lead into each stage: where it reads its input markers.
    submission_predecessors: Vec<Vec<usize>>,
    incoming: Vec<usize>,
    has_completion_successor: Vec<bool>,
    /// The predecessor whose lane each stage continues: the one for which the stage is the critical
    /// successor (see [`Topology::path_predecessors`]).
    path_predecessor: Vec<Option<StageId>>,
    roots: Vec<StageId>,
}

impl Topology {
    fn of(spec: &StageGraphSpec) -> Result<Self, GraphError> {
        let n = spec.stages.len();
        debug_assert_eq!(n, spec.routing.len());
        for (idx, (stage, &policy)) in spec.stages.iter().zip(&spec.routing).enumerate() {
            if policy != RoutingPolicy::Anywhere && stage.ordered.is_some() {
                return Err(GraphError::OrderedRoutingPolicy {
                    stage: StageId(idx),
                    policy,
                });
            }
        }
        let mut successors = vec![Vec::new(); n];
        let mut submission_predecessors: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut predecessors: Vec<Vec<StageId>> = vec![Vec::new(); n];
        let mut incoming = vec![0; n];
        let mut has_completion_successor = vec![false; n];
        for &(from, to, kind) in &spec.edges {
            for id in [from, to] {
                if id.0 >= n {
                    return Err(GraphError::UnknownStage(id));
                }
            }
            successors[from.0].push((to, kind));
            predecessors[to.0].push(from);
            if kind == EdgeKind::Submission {
                submission_predecessors[to.0].push(from.0);
            }
            incoming[to.0] += 1;
            has_completion_successor[from.0] |= kind == EdgeKind::Completion;
        }
        // Kahn's order, to reject cycles.
        let mut pending = incoming.clone();
        let mut ready: Vec<usize> = (0..n).filter(|&s| pending[s] == 0).collect();
        let roots = ready.iter().map(|&s| StageId(s)).collect();
        let mut order = Vec::with_capacity(n);
        while let Some(stage) = ready.pop() {
            order.push(stage);
            for &(to, _) in &successors[stage] {
                let to = to.0;
                pending[to] -= 1;
                if pending[to] == 0 {
                    ready.push(to);
                }
            }
        }
        if order.len() < n {
            return Err(GraphError::Cycle(Self::a_cycle(&predecessors, &pending)));
        }
        let path_predecessor = Self::path_predecessors(&successors);
        Ok(Self {
            successors,
            submission_predecessors,
            incoming,
            has_completion_successor,
            path_predecessor,
            roots,
        })
    }

    /// Links each stage to the successor that continues its longest submission path to a sink, so
    /// lane placement keeps a graph's critical chain on one lane and every other branch of a
    /// fan-out takes a lane in turn. Entry `s` of the result is the stage whose lane `s` continues.
    ///
    /// Port of the upstream `StageGraph.markPaths`, with its tie-breaks:
    /// - only submission edges count (the Java `submittedSuccessors`); a completion edge never
    ///   carries a lane;
    /// - a stage's critical successor is the one with the greatest height (the number of stages on
    ///   its longest path to a sink); of equal heights, the first listed (in edge order) wins;
    /// - stages are visited sinks first, in a first-in first-out Kahn order over the reversed edges
    ///   (sinks by stage index; a stage joins the queue when its last successor was visited, its
    ///   predecessors being taken in the order of their stage indexes);
    /// - a stage that is the critical successor of several predecessors continues the one visited
    ///   last.
    fn path_predecessors(successors: &[Vec<(StageId, EdgeKind)>]) -> Vec<Option<StageId>> {
        let n = successors.len();
        let submitted: Vec<Vec<usize>> = successors
            .iter()
            .map(|edges| {
                edges
                    .iter()
                    .filter(|&&(_, kind)| kind == EdgeKind::Submission)
                    .map(|&(to, _)| to.0)
                    .collect()
            })
            .collect();
        let mut predecessors: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (from, tos) in submitted.iter().enumerate() {
            for &to in tos {
                predecessors[to].push(from);
            }
        }
        let mut pending: Vec<usize> = submitted.iter().map(Vec::len).collect();
        let mut ready: VecDeque<usize> = (0..n).filter(|&s| pending[s] == 0).collect();
        let mut height = vec![0usize; n];
        let mut path_predecessor = vec![None; n];
        while let Some(stage) = ready.pop_front() {
            let mut critical: Option<usize> = None;
            for &successor in &submitted[stage] {
                if critical.is_none_or(|c| height[successor] > height[c]) {
                    critical = Some(successor);
                }
            }
            height[stage] = critical.map_or(1, |c| height[c] + 1);
            if let Some(critical) = critical {
                path_predecessor[critical] = Some(StageId(stage));
            }
            for &predecessor in &predecessors[stage] {
                pending[predecessor] -= 1;
                if pending[predecessor] == 0 {
                    ready.push_back(predecessor);
                }
            }
        }
        path_predecessor
    }

    /// A cycle among the stages Kahn's order could not place, in edge order. Each of them waits for
    /// a predecessor that is also stuck, so walking predecessors must come back to a stage already
    /// seen.
    fn a_cycle(predecessors: &[Vec<StageId>], pending: &[usize]) -> Vec<StageId> {
        let stuck = |s: usize| pending[s] > 0;
        let mut at = (0..pending.len())
            .find(|&s| stuck(s))
            .expect("a stage on a cycle");
        let mut seen = vec![usize::MAX; pending.len()];
        let mut path = Vec::new();
        while seen[at] == usize::MAX {
            seen[at] = path.len();
            path.push(at);
            at = predecessors[at]
                .iter()
                .map(|p| p.0)
                .find(|&p| stuck(p))
                .expect("a stuck predecessor");
        }
        let mut cycle: Vec<StageId> = path[seen[at]..].iter().map(|&s| StageId(s)).collect();
        cycle.reverse();
        // Start the cycle at its lowest stage, for a stable report.
        let lowest = cycle
            .iter()
            .enumerate()
            .min_by_key(|(_, s)| s.0)
            .map_or(0, |(i, _)| i);
        cycle.rotate_left(lowest);
        cycle
    }
}

/// Quanta kept for reuse. Under Miri the pools are small: allocating and initialising a queue of the full size is most
/// of what a test costs there, and a small pool is the one that fills, so the full-pool path runs too.
const POOLED_RUNS: usize = if cfg!(miri) { 16 } else { 256 };
/// Frames kept for reuse.
const POOLED_FRAMES: usize = if cfg!(miri) { 64 } else { 4096 };

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> StageGraph<Q, L> {
    /// A graph whose frames come from a [`WorkLake`] of its own, attached to `lattice` as [`Lake::with_shards`] says
    /// (`shards` of them, detached after `idle_release` without a quantum). Every quantum holds a unit of the lake
    /// from its start to its retirement, so the lake completes only after the last quantum retired.
    ///
    /// `stages[i]` implements `spec.stages()[i]`. `retire` runs once per quantum, in a frame, after its boundary: the
    /// retirement's frame, or for a quantum that touched no lane its own last frame, or else one pooled frame (the
    /// conclude rule in the module documentation). It never runs inside the call that drops a [`QuantumRef`].
    pub fn new(
        spec: StageGraphSpec,
        stages: Vec<Arc<dyn Stage<Q, L>>>,
        runtime: GraphRuntime<L>,
        lattice: Arc<ControlPlaneLattice>,
        shards: NonZeroUsize,
        idle_release: Duration,
        retire: impl Fn(Q, QuantumOutcome) + Send + Sync + 'static,
    ) -> Result<Arc<Self>, GraphError> {
        Self::build(spec, stages, runtime, retire, || {
            Backend::Lake(WorkLake::with_factory(
                lattice,
                shards,
                idle_release,
                frame_factory::<Q, L>,
            ))
        })
    }

    /// A graph with one lane of its own that no lattice runs: whoever drives it takes its frames from
    /// [`source`](Self::source). For tests and for a caller that runs the graph's frames itself.
    pub fn new_unattached(
        spec: StageGraphSpec,
        stages: Vec<Arc<dyn Stage<Q, L>>>,
        runtime: GraphRuntime<L>,
        retire: impl Fn(Q, QuantumOutcome) + Send + Sync + 'static,
    ) -> Result<Arc<Self>, GraphError> {
        Self::build(spec, stages, runtime, retire, || Backend::Bare(Bare::new()))
    }

    fn build(
        spec: StageGraphSpec,
        stages: Vec<Arc<dyn Stage<Q, L>>>,
        runtime: GraphRuntime<L>,
        retire: impl Fn(Q, QuantumOutcome) + Send + Sync + 'static,
        backend: impl FnOnce() -> Backend<Q, L>,
    ) -> Result<Arc<Self>, GraphError> {
        if stages.len() != spec.stages.len() {
            return Err(GraphError::StageCount {
                spec: spec.stages.len(),
                given: stages.len(),
            });
        }
        let topology = Topology::of(&spec)?;
        for stage in &spec.stages {
            for lane in &stage.lanes {
                assert!(
                    usize::from(lane.0) < runtime.lanes.len(),
                    "stage {} names lane {} of a pool of {}",
                    stage.name,
                    lane.0,
                    runtime.lanes.len()
                );
            }
        }
        let abandoned_may_enqueue: Box<[bool]> = spec
            .stages
            .iter()
            .zip(&stages)
            .map(|(spec, stage)| !spec.lanes.is_empty() && stage.abandoned_may_enqueue())
            .collect();
        Ok(Arc::new(Self {
            core: Arc::new(Core {
                spec,
                stages,
                topology,
                abandoned_may_enqueue,
                runtime,
                retire: Box::new(retire),
                live: AtomicUsize::new(0),
                seeds: AtomicU64::new(0),
                backend: backend(),
                #[cfg(test)]
                ext_visits: AtomicUsize::new(0),
            }),
            runs: SharedPool::with_capacity(POOLED_RUNS)
                .expect("POOLED_RUNS is a valid pool capacity"),
        }))
    }

    /// Starts `quantum`; its frames share `kill`.
    ///
    /// Returns [`StartError`] (handing `quantum` back and starting nothing) if any external edge
    /// names a stage that does not exist in this graph (`to_stage`) or in its upstream quantum
    /// (`from_stage`), or [`GraphError::Closed`] if the graph takes no new quantum.
    ///
    /// The quantum is a pooled run: after warm-up, a start allocates nothing (the external edges are taken from
    /// `external` one by one, and their records are pooled too).
    pub fn start(
        &self,
        quantum: Q,
        kill: Arc<AtomicBool>,
        external: impl IntoIterator<Item = ExternalEdge>,
    ) -> Result<QuantumRef, StartError<Q>> {
        let core = &self.core;
        let unit = match core.backend.admit() {
            Ok(unit) => unit,
            Err(error) => return Err(StartError { quantum, error }),
        };
        let run = self
            .runs
            .take()
            .unwrap_or_else(|| Run::new(core.clone(), self.runs.recycler()));
        let edges = match run.stage_externals(external) {
            Ok(edges) => edges,
            Err(error) => {
                let _ = self.runs.recycle(run);
                return Err(StartError { quantum, error });
            }
        };
        run.bind(quantum, kill, unit);
        if edges > 0 {
            run.apply_staged_externals();
        }
        core.live.fetch_add(1, Ordering::AcqRel);
        let roots = core
            .topology
            .roots
            .iter()
            .filter(|s| run.stages[s.0].pending.load(Ordering::Acquire) == 0)
            .count();
        // The roots, admission's hold (so fast roots cannot retire the quantum before every root
        // and edge is in), and one count per external edge until it arrives.
        run.live.store(roots + 1 + edges, Ordering::Release);
        let upstream: Arc<dyn Upstream> = run.clone();
        let reference = QuantumRef {
            run: Some(upstream),
        };
        for &root in &core.topology.roots {
            if run.stages[root.0].pending.load(Ordering::Acquire) == 0 {
                run.gate_and_offer(root);
            }
        }
        for index in 0..edges {
            run.register_external(index);
        }
        run.finish_one(Ends::Elsewhere);
        Ok(reference)
    }

    /// Quanta started and not yet retired.
    pub fn live(&self) -> usize {
        self.core.live.load(Ordering::Acquire)
    }

    /// The source of a graph made by [`new_unattached`](Self::new_unattached): its frames come out of it. `None` for a
    /// graph with a lake, whose lattice runs the frames.
    pub fn source(&self) -> Option<Arc<dyn LatticeSource>> {
        self.core.backend.source()
    }

    /// Takes no new quantum: [`start`](Self::start) fails with [`GraphError::Closed`] from now on. The quanta started
    /// run to their retirement, and the graph's lake (or source) completes once the last has retired.
    pub fn complete_gracefully(&self) {
        self.core.backend.complete_gracefully();
    }
}

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> Core<Q, L> {
    fn next_seed(&self) -> u64 {
        self.seeds.fetch_add(1, Ordering::Relaxed)
    }

    /// Queues the frame of `work`. A lake that no longer takes it hands it back, and its drop gives its count up.
    fn publish(&self, work: Work<Q, L>) {
        let hash = work.header.routing_hash();
        drop(self.backend.offer_work(hash, StageWork::Frame(work)));
    }
}

/// Where a graph's work goes.
enum Backend<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> {
    /// A lake of the graph's own, run by a lattice.
    Lake(Arc<WorkLake<StageWork<Q, L>, GraphFrame<Q, L>>>),
    /// One lane that the caller drives.
    Bare(Arc<Bare<Q, L>>),
}

/// The lane of an unattached graph, and the quanta admitted to it.
struct Bare<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> {
    shard: GraphShard<Q, L>,
    admission: Admission,
}

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> Bare<Q, L> {
    fn new() -> Arc<Self> {
        let lane = WorkLane::with_capacity(POOLED_FRAMES, frame_factory::<Q, L>)
            .expect("POOLED_FRAMES is a valid pool capacity");
        Arc::new(Self {
            shard: WorkShard::new(lane),
            admission: Admission::new(),
        })
    }
}

/// A quantum's place in a graph's lake: held from its start to its retirement, for its drop alone.
#[expect(dead_code, reason = "the fields are held for their drop")]
enum Unit<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> {
    Lake(UnitGuard<GraphShard<Q, L>>),
    Bare(BareUnit<Q, L>),
}

/// A unit of an unattached graph's lane; the last one out of a closed lane completes it.
struct BareUnit<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static>(Arc<Bare<Q, L>>);

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> Drop for BareUnit<Q, L> {
    fn drop(&mut self) {
        if self.0.admission.leave() {
            self.0.shard.complete_gracefully();
        }
    }
}

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> Backend<Q, L> {
    fn admit(&self) -> Result<Unit<Q, L>, GraphError> {
        match self {
            Self::Lake(lake) => lake
                .admit()
                .map(Unit::Lake)
                .map_err(|_| GraphError::Closed),
            Self::Bare(bare) => {
                if bare.admission.admit() {
                    Ok(Unit::Bare(BareUnit(bare.clone())))
                } else {
                    Err(GraphError::Closed)
                }
            }
        }
    }

    /// Queues `work` where `hash` selects, or hands it back when no quantum is admitted or the lane has completed.
    fn offer_work(&self, hash: u64, work: StageWork<Q, L>) -> Result<(), StageWork<Q, L>> {
        match self {
            Self::Lake(lake) => lake.offer_work(hash, work),
            Self::Bare(bare) => {
                if bare.admission.units() == 0 {
                    return Err(work);
                }
                bare.shard.offer_work(work)
            }
        }
    }

    fn complete_gracefully(&self) {
        match self {
            Self::Lake(lake) => lake.complete_gracefully(),
            Self::Bare(bare) => {
                if bare.admission.close() {
                    bare.shard.complete_gracefully();
                }
            }
        }
    }

    fn source(&self) -> Option<Arc<dyn LatticeSource>> {
        match self {
            Self::Lake(_) => None,
            Self::Bare(bare) => Some(bare.shard.delegate()),
        }
    }
}

/// What an external edge needs of an earlier quantum, of any graph (type-erased).
trait Upstream: Send + Sync {
    /// Whether `stage` exists in this quantum's graph.
    fn has_stage(&self, stage: StageId) -> bool;
    /// Delivers `node`'s edge with `stage`'s markers once it submitted, or with every marker of the quantum once it is
    /// known never to run; at once if either is already so. Otherwise the node waits on the stage's stack until then.
    fn subscribe(&self, stage: StageId, node: NonNull<ExtSlot>);
    /// A later quantum's stage that used this one submitted `marker`: the retirement boundary
    /// covers it.
    fn cover(&self, marker: Marker);
    /// One more pin.
    fn add_hold(&self);
    /// One pin less; the last lets the quantum retire.
    fn release_hold(self: Arc<Self>);
}

/// What an earlier quantum does to a later one whose edge it satisfies (type-erased).
trait Downstream: Send + Sync {
    /// The edge in slot `index` arrived, its markers already in the slot.
    fn external_arrived(self: Arc<Self>, index: usize);
}

impl Clone for QuantumRef {
    /// Another pin: the quantum retires only after this one is dropped too.
    fn clone(&self) -> Self {
        let run = self.run.as_ref().expect("a live ref holds its quantum");
        run.add_hold();
        Self {
            run: Some(run.clone()),
        }
    }
}

impl Drop for QuantumRef {
    fn drop(&mut self) {
        if let Some(run) = self.run.take() {
            run.release_hold();
        }
    }
}

impl QuantumRef {
    fn upstream(&self) -> &Arc<dyn Upstream> {
        self.run.as_ref().expect("a live ref holds its quantum")
    }
}

/// Sentinel marking the end of a stage's intrusive external-edge list in [`ExtSlots`].
const NO_EXT_SLOT: usize = usize::MAX;

/// One external edge of a run: the record on the earlier quantum's stack, the pin it holds, and the markers it
/// brought. Pooled with its run.
struct ExtSlot {
    /// The link on the earlier quantum's stack.
    link: Link<ExtSlot>,
    /// This slot's place in its run.
    index: usize,
    to_stage: StageId,
    from_stage: StageId,
    kind: EdgeKind,
    /// Next slot index in `ExtSlots::active` targeting the same `to_stage`, or `NO_EXT_SLOT`.
    next_for_stage: usize,
    /// The markers the earlier stage brought; written by the thread that satisfied the edge, read by the stage the
    /// edge leads to once it has arrived.
    markers: Owned<Vec<Marker>>,
    /// The earlier quantum, pinned until the stage used it or the quantum quiesced.
    pin: Owned<Option<QuantumRef>>,
    /// The run the edge leads to, until the edge arrives.
    target: Owned<Option<Arc<dyn Downstream>>>,
    /// Markers a completion edge still waits for.
    left: AtomicUsize,
}

// SAFETY: the link is this node's own and only the stack uses it.
unsafe impl Linked for ExtSlot {
    fn link(&self) -> &Link<ExtSlot> {
        &self.link
    }
}

impl ExtSlot {
    fn new() -> Self {
        Self {
            link: Link::new(),
            index: 0,
            to_stage: StageId(0),
            from_stage: StageId(0),
            kind: EdgeKind::Submission,
            next_for_stage: NO_EXT_SLOT,
            markers: Owned::new(Vec::new()),
            pin: Owned::new(None),
            target: Owned::new(None),
            left: AtomicUsize::new(0),
        }
    }
}

/// The slots of a run's external edges: in use, spare for the next quantum, and per-stage intrusive
/// singly-linked lists (`(head, tail)` indices into `active`, `NO_EXT_SLOT` when empty) so each
/// stage visits only its own external edges.
struct ExtSlots {
    active: Vec<Arc<ExtSlot>>,
    spare: Vec<Arc<ExtSlot>>,
    stage_lists: Box<[(usize, usize)]>,
}

impl ExtSlots {
    fn new(stages: usize) -> Self {
        Self {
            active: Vec::new(),
            spare: Vec::new(),
            stage_lists: vec![(NO_EXT_SLOT, NO_EXT_SLOT); stages].into_boxed_slice(),
        }
    }
}

struct StageRun {
    /// Incoming edges (and external edges) not yet arrived. The edge that brings it to zero publishes the stage, and
    /// sees everything the other edges' predecessors wrote before they arrived.
    pending: AtomicUsize,
    /// The lane it ran on, or `NO_LANE`: written by the stage, read by the successors that continue its lane after
    /// their final arrival.
    lane: Owned<u32>,
    /// Whether it submitted (a stage that did not, ran or not, is abandoned): written by the thread that owns its
    /// frame, read at quiesce.
    submitted: Owned<bool>,
    /// Whether it ran at all (Java `attempted`): its `retired` hook runs at the end of the quantum.
    attempted: Owned<bool>,
    /// The markers its successors and the edges on it wait for, once it submitted: the marker it queued, or else the
    /// markers it passed on.
    out: Owned<Vec<Marker>>,
    /// The external edges waiting for `out`.
    waiters: TakeAllStack<ExtSlot>,
    /// Where the retirement armed on its lane for its completion edges leaves its status (Java `RetiredEdge`), and
    /// whether one is armed this quantum.
    edge_cell: Arc<RetireCell>,
    edge_armed: Owned<bool>,
    /// The stage's gate (`GATE_*`): set when a gate is taken, and moved on by whoever spends it (release, fail or drop)
    /// and, for a gate taken in `run`, by the end of that run. Really shared: the thread that gates or runs the stage and
    /// the thread that spends the gate meet here.
    gate: crate::sync::AtomicU8,
}

/// No gate is out.
const GATE_IDLE: u8 = 0;
/// A gate is out and the stage is not running: it was taken in `pass_gate`, or the run that took it has ended with `Held`.
/// Whoever spends it publishes the stage, or fails the quantum and drops the stage's count.
const GATE_HELD: u8 = 1;
/// A gate taken in `run` is out, and that run has not ended.
const GATE_RUNNING: u8 = 2;
/// The gate taken in the running `run` was released: the end of the run publishes the stage.
const GATE_RELEASED: u8 = 3;
/// The gate taken in the running `run` was failed (the quantum is failed already): the end of the run drops the count.
const GATE_FAILED: u8 = 4;

/// What the party that spends a gate does next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Spend {
    /// The stage is held: the spender publishes it (a release), or drops its count (a fail).
    Now,
    /// The run that took the gate has not ended: its end does it.
    AtRunEnd,
    /// No gate is out: nothing to do.
    Nothing,
}

/// What the end of a run that took a gate finds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RunEnd {
    /// The gate is out: the stage is held, and its count is the gate's.
    Parked,
    /// The gate was released while the run went on: the end publishes the stage.
    Released,
    /// The gate was failed while the run went on: the end drops the stage's count.
    Failed,
    /// No gate is out.
    NoGate,
}

impl StageRun {
    fn new() -> Self {
        Self {
            pending: AtomicUsize::new(0),
            lane: Owned::new(NO_LANE),
            submitted: Owned::new(false),
            attempted: Owned::new(false),
            out: Owned::new(Vec::new()),
            waiters: TakeAllStack::new(),
            edge_cell: Arc::new(RetireCell::new()),
            edge_armed: Owned::new(false),
            gate: crate::sync::AtomicU8::new(GATE_IDLE),
        }
    }

    /// The stage's gate is spent, to `to` (`GATE_RELEASED` or `GATE_FAILED`): a stage whose run is still going is left to
    /// that run's end, which then sees `to`.
    ///
    /// One exchange, which is the hand-over with [`run_ended_with_gate`](Self::run_ended_with_gate): of the end of the run
    /// and the spender, the second to arrive acts, and sees what the first wrote before it (release on the way in,
    /// acquire on the way out). A gate is spent once (it is moved), so no third party meets the state.
    fn spend_gate(&self, to: u8) -> Spend {
        match self.gate.swap(to, Ordering::AcqRel) {
            GATE_RUNNING => Spend::AtRunEnd,
            // Parked, or taken in `pass_gate`: nothing else acts on a spent gate, and the next to look is the run the stage
            // is published for.
            GATE_HELD => {
                self.gate.store(GATE_IDLE, Ordering::Relaxed);
                Spend::Now
            }
            _ => Spend::Nothing,
        }
    }

    /// A run that took a gate has ended: the stage is parked, or the gate was spent meanwhile.
    fn run_ended_with_gate(&self) -> RunEnd {
        match self.gate.compare_exchange(
            GATE_RUNNING,
            GATE_HELD,
            Ordering::Release,
            Ordering::Acquire,
        ) {
            Ok(_) => RunEnd::Parked,
            Err(spent @ (GATE_RELEASED | GATE_FAILED)) => {
                self.gate.store(GATE_IDLE, Ordering::Relaxed);
                if spent == GATE_RELEASED {
                    RunEnd::Released
                } else {
                    RunEnd::Failed
                }
            }
            Err(_) => RunEnd::NoGate,
        }
    }

    /// An incoming edge arrived. True for the last: the caller publishes the stage. Whatever a predecessor wrote
    /// before it arrived is visible to the caller that sees `true` (Java `StageFrame.arrive`: `ARRIVALS.getAndAdd`).
    fn arrive(&self) -> bool {
        self.pending.fetch_sub(1, Ordering::AcqRel) == 1
    }
}

/// The first cause of a quantum not completing: one claim wins and writes it (Java
/// `AbstractQuantum.failure.compareAndSet(null, cause)`).
struct FirstCause<T> {
    claimed: crate::sync::AtomicBool,
    value: Owned<Option<T>>,
}

impl<T> FirstCause<T> {
    fn new() -> Self {
        Self {
            claimed: crate::sync::AtomicBool::new(false),
            value: Owned::new(None),
        }
    }

    /// Whether a cause was claimed.
    fn is_claimed(&self) -> bool {
        self.claimed.load(Ordering::Acquire)
    }

    /// Forgets the cause.
    ///
    /// # Safety
    ///
    /// No thread claims or takes meanwhile, and every earlier claim happens before this call.
    unsafe fn reset(&self) {
        // SAFETY: the caller's contract.
        unsafe { self.value.write(|value| *value = None) };
        self.claimed.store(false, Ordering::Relaxed);
    }

    /// Claims the cause if no one did. True for the winner.
    fn claim(&self, cause: T) -> bool {
        if self.claimed.load(Ordering::Acquire)
            || self
                .claimed
                .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
                .is_err()
        {
            return false;
        }
        // SAFETY: the compare-and-swap made this thread the only writer; the reader (`take`) runs after every
        // claimant is done, by the caller's contract.
        unsafe { self.value.write(|value| *value = Some(cause)) };
        true
    }

    /// The cause, if one was claimed.
    ///
    /// # Safety
    ///
    /// Every claimant is done, and what each did happens before this call.
    unsafe fn take(&self) -> Option<T> {
        // SAFETY: the caller's contract.
        unsafe { self.value.write(Option::take) }
    }
}

/// The lanes a quantum used, and the latest marker value on each (Java `usedLanes`, and the lane tails).
struct LaneTable {
    /// A bit per lane used.
    used: AtomicU64,
    values: Box<[AtomicU64]>,
}

impl LaneTable {
    fn new(lanes: usize) -> Self {
        Self {
            used: AtomicU64::new(0),
            values: (0..lanes).map(|_| AtomicU64::new(0)).collect(),
        }
    }

    /// `value` on `lane` joins the table: the latest of a lane covers the earlier ones (a lane runs in order). The
    /// value is in before the bit, so a reader that sees the bit sees at least this value.
    fn record(&self, lane: usize, value: u64) {
        self.values[lane].fetch_max(value, Ordering::AcqRel);
        let bit = 1u64 << lane;
        if self.used.load(Ordering::Acquire) & bit == 0 {
            self.used.fetch_or(bit, Ordering::AcqRel);
        }
    }

    /// The lanes used, a bit each.
    fn used(&self) -> u64 {
        self.used.load(Ordering::Acquire)
    }

    fn value(&self, lane: usize) -> u64 {
        self.values[lane].load(Ordering::Acquire)
    }

    /// Empties the table. Only while no thread uses it.
    fn clear(&self) {
        let mut used = self.used.swap(0, Ordering::AcqRel);
        while used != 0 {
            let lane = used.trailing_zeros() as usize;
            used &= used - 1;
            self.values[lane].store(0, Ordering::Relaxed);
        }
    }
}

/// A quantum bound to its graph: pooled, and rebound to each quantum in turn.
///
/// Field order is a guarantee: fields drop in declaration order, and `retry_wakes` (each holds the lane pool) comes
/// before `core`, whose drop (when this is the last run) drops the stages. A run's own lane references are therefore
/// released before any stage state drops.
struct Run<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> {
    /// Each stage's wake-up for when it answers `Retry`.
    retry_wakes: Box<[Arc<RetryWake<L>>]>,
    core: Arc<Core<Q, L>>,
    /// Where the run goes when its quantum retires.
    home: PoolRecycler<Arc<Run<Q, L>>>,
    /// The quantum's place in the graph's lake, held until it retires.
    unit: Owned<Option<Unit<Q, L>>>,
    /// The lane its roots continue in every quantum (Java `StageGraph.home`).
    home_lane: LaneId,
    /// Read while stages run (concurrently); taken by the retirement, after every stage is done.
    quantum: Owned<Option<Q>>,
    kill: Owned<Option<Arc<AtomicBool>>>,
    /// Published frames, armed completion edges and host completions, external edges not yet arrived, and
    /// admission's hold.
    live: AtomicUsize,
    /// The quantum's own token, its `QuantumRef` pin, and the external edges of later quanta that
    /// use it.
    holds: AtomicUsize,
    /// A stage failed, or a frame was refused: nothing more is published.
    stopped: AtomicBool,
    /// The first reason the quantum did not complete; read by the retirement, after every frame is done.
    cause: FirstCause<QuantumOutcome>,
    stages: Box<[StageRun]>,
    /// The lanes the quantum submitted to, and the latest marker value on each.
    lanes: LaneTable,
    /// Boundary completions still to come, and one for the arming.
    boundary_left: AtomicUsize,
    /// Where the retirement armed on the retire lane for the boundary leaves its status.
    retire_cell: Arc<RetireCell>,
    /// Whether the `abandoned` hook of a stage that may enqueue on `home` ran this quantum (written by `quiesce`, read by
    /// the boundary).
    abandoned_on_lanes: Owned<bool>,
    /// The lane the boundary joins the others to and arms the retirement on (chosen by `quiesce`; see
    /// `choose_retire_lane`).
    retire_lane: Owned<Option<LaneId>>,
    /// The latest marker value of each lane already awaited on the retire lane (0: none), so the boundary joins only what
    /// later quanta added since `quiesce` joined.
    joined_values: Owned<Vec<u64>>,
    ext: Owned<ExtSlots>,
}

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> Run<Q, L> {
    fn new(core: Arc<Core<Q, L>>, home: PoolRecycler<Arc<Run<Q, L>>>) -> Arc<Self> {
        let home_lane = core.runtime.lanes.next_home();
        let stage_count = core.spec.stages.len();
        let stages = (0..stage_count).map(|_| StageRun::new()).collect();
        let runtime = &core.runtime;
        let retry_wakes = (0..stage_count)
            .map(|_| {
                Arc::new(RetryWake::new(
                    runtime.lanes.clone(),
                    runtime.retries.clone(),
                    runtime.retry_backstop,
                ))
            })
            .collect();
        let lanes = LaneTable::new(core.runtime.lanes.len());
        Arc::new(Self {
            retry_wakes,
            core,
            home,
            unit: Owned::new(None),
            home_lane,
            quantum: Owned::new(None),
            kill: Owned::new(None),
            live: AtomicUsize::new(0),
            holds: AtomicUsize::new(0),
            stopped: AtomicBool::new(false),
            cause: FirstCause::new(),
            stages,
            lanes,
            boundary_left: AtomicUsize::new(0),
            retire_cell: Arc::new(RetireCell::new()),
            abandoned_on_lanes: Owned::new(false),
            retire_lane: Owned::new(None),
            joined_values: Owned::new(Vec::new()),
            ext: Owned::new(ExtSlots::new(stage_count)),
        })
    }

    /// Binds `quantum`.
    fn bind(&self, quantum: Q, kill: Arc<AtomicBool>, unit: Unit<Q, L>) {
        // SAFETY: this thread took the run out of the pool (or made it): nothing else holds it, and the pool's queue
        // handed over every earlier access.
        unsafe {
            self.quantum.write(|q| *q = Some(quantum));
            self.kill.write(|k| *k = Some(kill));
            self.unit.write(|u| *u = Some(unit));
        }
        // SAFETY: as above: this thread owns the run until it publishes a frame or a reference.
        unsafe { self.cause.reset() };
        // SAFETY: as above.
        unsafe {
            self.abandoned_on_lanes.set(false);
            self.joined_values.write(|v| {
                v.clear();
                v.resize(64, 0);
            });
        }
        // The returned ref's pin, and the quantum's own token (dropped once its live count reached 0).
        self.holds.store(2, Ordering::Relaxed);
        self.stopped.store(false, Ordering::Relaxed);
        for (index, state) in self.stages.iter().enumerate() {
            state
                .pending
                .store(self.core.topology.incoming[index], Ordering::Relaxed);
            // SAFETY: as above.
            unsafe {
                state.lane.set(NO_LANE);
                state.submitted.set(false);
                state.attempted.set(false);
                state.edge_armed.set(false);
                state.out.write(Vec::clear);
            }
            state.waiters.reopen();
            state.gate.store(GATE_IDLE, Ordering::Relaxed);
        }
    }

    /// Ends the binding: the quantum is gone, and the run goes back to the pool.
    fn unbind(self: &Arc<Self>) {
        // SAFETY: the retirement is the last thing that touches a quantum's run: every frame, pin and external edge
        // of it is done.
        unsafe {
            self.kill.write(|k| *k = None);
            self.ext.write(|ext| {
                while let Some(slot) = ext.active.pop() {
                    ext.stage_lists[slot.to_stage.0] = (NO_EXT_SLOT, NO_EXT_SLOT);
                    slot.markers.write(Vec::clear);
                    slot.pin.write(|pin| *pin = None);
                    slot.target.write(|target| *target = None);
                    ext.spare.push(slot);
                }
            });
        }
        self.lanes.clear();
        let _ = self.home.recycle(self.clone());
    }

    /// Validates and stages `external` into this run's pooled slots before any frame or reference is published.
    /// On an unknown stage id, drops the pins of every slot staged so far, returns those slots to `spare`, and returns
    /// the error.
    fn stage_externals(
        &self,
        external: impl IntoIterator<Item = ExternalEdge>,
    ) -> Result<usize, GraphError> {
        let n = self.core.spec.stages.len();
        let mut count = 0;
        for edge in external {
            if edge.to_stage.0 >= n {
                self.clear_staged_externals();
                return Err(GraphError::UnknownStage(edge.to_stage));
            }
            if !edge.from.upstream().has_stage(edge.from_stage) {
                self.clear_staged_externals();
                return Err(GraphError::UnknownStage(edge.from_stage));
            }
            let ExternalEdge {
                from,
                from_stage,
                to_stage,
                kind,
            } = edge;
            // SAFETY: this thread took the run out of the pool (or made it) and has published nothing yet: it is the
            // only owner of `ext` and its slots.
            unsafe {
                self.ext.write(|ext| {
                    let index = ext.active.len();
                    let mut slot = ext.spare.pop().unwrap_or_else(|| Arc::new(ExtSlot::new()));
                    {
                        let fresh = Arc::get_mut(&mut slot).expect("a spare slot is alone");
                        fresh.index = index;
                        fresh.to_stage = to_stage;
                        fresh.from_stage = from_stage;
                        fresh.kind = kind;
                        fresh.next_for_stage = NO_EXT_SLOT;
                    }
                    slot.pin.write(|pin| *pin = Some(from));
                    let (head, tail) = &mut ext.stage_lists[to_stage.0];
                    let prev_tail = *tail;
                    if prev_tail == NO_EXT_SLOT {
                        *head = index;
                    }
                    *tail = index;
                    if prev_tail != NO_EXT_SLOT {
                        Arc::get_mut(&mut ext.active[prev_tail])
                            .expect("a staged slot is alone")
                            .next_for_stage = index;
                    }
                    ext.active.push(slot);
                });
            }
            count += 1;
        }
        Ok(count)
    }

    /// Drops the pins of every staged external edge outside `ext.write` and returns the slots to `spare`.
    fn clear_staged_externals(&self) {
        loop {
            // SAFETY: nothing was subscribed or published, so this thread is the only owner of `ext`.
            let pin = unsafe {
                self.ext.write(|ext| {
                    ext.active.pop().map(|slot| {
                        ext.stage_lists[slot.to_stage.0] = (NO_EXT_SLOT, NO_EXT_SLOT);
                        let pin = slot.pin.write(Option::take);
                        ext.spare.push(slot);
                        pin
                    })
                })
            };
            let Some(pin) = pin else {
                break;
            };
            drop(pin);
        }
    }

    /// Adds the pending count of every staged external edge to its target stage. Before any frame is published.
    fn apply_staged_externals(&self) {
        // SAFETY: bound but not yet published: this thread owns `ext`.
        unsafe {
            self.ext.read(|ext| {
                for slot in &ext.active {
                    self.stages[slot.to_stage.0]
                        .pending
                        .fetch_add(1, Ordering::AcqRel);
                }
            });
        }
    }

    /// Puts edge `index` on its earlier quantum.
    fn register_external(self: &Arc<Self>, index: usize) {
        // SAFETY: the slots do not change while the quantum runs, and the pin is held until the edge arrives.
        let (upstream, from_stage, node) = unsafe {
            self.ext.read(|ext| {
                let slot = &ext.active[index];
                // The edge holds its run until it arrives (a record the earlier quantum's stack leads back to).
                let target: Arc<dyn Downstream> = self.clone();
                slot.target.write(|t| *t = Some(target));
                let upstream = slot.pin.read(|pin| {
                    pin.as_ref()
                        .expect("an edge pins its quantum until it arrives")
                        .upstream()
                        .clone()
                });
                (upstream, slot.from_stage, NonNull::from(&**slot))
            })
        };
        upstream.subscribe(from_stage, node);
    }

    fn halted(&self) -> bool {
        self.stopped.load(Ordering::Acquire) || self.kill_set()
    }

    fn kill_set(&self) -> bool {
        // SAFETY: the flag is set by `bind`, before any frame or ref exists, and cleared by `unbind`, after the last
        // of them; in between it is only read.
        unsafe {
            self.kill
                .read(|k| k.as_ref().is_some_and(|k| k.load(Ordering::Acquire)))
        }
    }

    /// Claims the cause if no one did.
    fn note(&self, cause: QuantumOutcome) {
        self.cause.claim(cause);
    }

    fn fail(&self, stage: StageId, error: StageError) {
        self.note(QuantumOutcome::Failed { stage, error });
        self.stopped.store(true, Ordering::Release);
    }

    /// The device work failed where no stage is to blame (a completion edge's retirement): the quantum ends as
    /// [`QuantumOutcome::DeviceFailed`], and nothing more is published.
    fn fail_device(&self, cause: String) {
        self.note(QuantumOutcome::DeviceFailed { cause });
        self.stopped.store(true, Ordering::Release);
    }

    fn header(&self, ordered: Option<u64>, kill: bool) -> FrameHeader {
        let kill = kill.then(|| {
            // SAFETY: as `kill_set`.
            unsafe {
                self.kill
                    .read(|k| k.clone().expect("a bound run has its kill flag"))
            }
        });
        match ordered {
            Some(id) => FrameHeader::with_kill_switch(id, kill),
            None => {
                let mut header = FrameHeader::with_kill_switch(UNORDERED, kill);
                header.randomize_hash(self.core.next_seed());
                header
            }
        }
    }

    /// Builds the header for a stage frame, stamping the stage's [`RoutingPolicy`] and the
    /// publishing thread's CPU origin when an unordered stage requests locality.
    fn stage_header(&self, stage: StageId) -> FrameHeader {
        let ordered = self.core.spec.stages[stage.0].ordered;
        let policy = self.core.spec.routing[stage.0];
        let mut header = self.header(ordered, true);
        debug_assert!(ordered.is_none() || policy == RoutingPolicy::Anywhere);
        if ordered.is_none() && policy != RoutingPolicy::Anywhere {
            header.set_routing_policy(policy);
            header.set_origin(affinity::current_cpu_info().copied());
        }
        header
    }

    /// Queues a frame of `kind`, which waits for `wait` first when it has one. The caller has taken the live count
    /// the frame holds, for a kind that holds one.
    fn send(
        self: &Arc<Self>,
        kind: Kind,
        header: FrameHeader,
        wait: Option<Wait>,
        holds: Option<Marker>,
        host: Option<Box<dyn Ready>>,
    ) {
        self.core.publish(Work {
            header,
            live: Live::new(self.clone(), kind.counted()),
            kind,
            wait,
            holds,
            host,
        });
    }

    /// Publishes `stage`, whose last incoming edge arrived (its live count is already taken).
    fn offer(self: &Arc<Self>, stage: StageId) {
        self.send(Kind::Stage(stage), self.stage_header(stage), None, None, None);
    }

    /// A frame that held one of this run's live counts was dropped without ending (a source gave it up, or the lake
    /// that held it closed): the quantum fails, and the count is dropped by a frame of its own, a work item that
    /// holds it as a plain value. A lake that refuses that too (it is closed) loses the quantum: the item is leaked,
    /// never dropped.
    fn give_up(self: Arc<Self>) {
        self.fail(
            StageId(0),
            StageError::Fatal("a frame holding the quantum's live count was given up".into()),
        );
        let core = self.core.clone();
        let hash = mix_with_zero_check(core.next_seed());
        if let Err(work) = core.backend.offer_work(hash, StageWork::Release(self)) {
            mem::forget(work);
        }
    }

    /// An edge into `stage` arrived; the last one publishes it.
    fn arrive(self: &Arc<Self>, stage: StageId) {
        let _hot = HotScope::enter();
        if self.stages[stage.0].arrive() {
            if self.halted() {
                if self.kill_set() {
                    self.note(QuantumOutcome::Killed);
                }
                return;
            }
            self.live.fetch_add(1, Ordering::AcqRel);
            self.gate_and_offer(stage);
        }
    }

    /// Java `publishGated`: asks the stage whether it may be published now; a stage that holds itself at its gate is
    /// published by whoever releases the gate, and a gate that fails fails the quantum and drops the count.
    ///
    /// The caller's own live count covers the quantum for the whole call (this runs from an arrival, inside the frame or
    /// admission that still holds its count), so the run may be read and the quantum failed after the stage returns, even
    /// though a released gate has published the stage and the stage's own count may be gone.
    fn gate_and_offer(self: &Arc<Self>, stage: StageId) {
        let index = stage.0;
        let taken = std::cell::Cell::new(false);
        let gate = GateRef {
            source: self,
            stage,
            taken: &taken,
        };
        // SAFETY: the quantum is bound until it retires, which waits for the caller's live count (see above).
        let passed = unsafe {
            self.quantum.read(|quantum| {
                let quantum = quantum.as_ref().expect("a bound run has its quantum");
                catch_unwind(AssertUnwindSafe(|| {
                    self.core.stages[index].pass_gate(quantum, gate)
                }))
            })
        };
        if taken.get() {
            // Whoever holds the gate publishes the stage and its count is theirs. A stage that took a gate and then
            // panicked fails the quantum all the same (a gate dropped by the unwind already did, and dropped the count).
            if passed.is_err() {
                self.fail(
                    stage,
                    StageError::Fatal("the stage's pass_gate panicked".into()),
                );
            }
            return;
        }
        match passed {
            Ok(true) => self.offer(stage),
            Ok(false) => {
                self.fail(stage, held_at_gate_without_one());
                self.finish_one(Ends::Elsewhere);
            }
            Err(_) => {
                self.fail(
                    stage,
                    StageError::Fatal("the stage's pass_gate panicked".into()),
                );
                self.finish_one(Ends::Elsewhere);
            }
        }
    }

    /// Drops one live count; the last one quiesces the quantum. `ends` says where the call comes from.
    fn finish_one(self: &Arc<Self>, ends: Ends) {
        if self.live.fetch_sub(1, Ordering::AcqRel) == 1 && !self.hold_killed_work() {
            self.quiesce(ends);
        }
    }

    /// A killed quantum has no stage left to run, and quiescing would run the `abandoned` hooks and let go of what the
    /// quantum holds while the device may still work on it. So it waits, before it quiesces, for the latest marker it
    /// submitted on each lane it used, whichever stage submitted it and whether or not the stage had a completion: each
    /// unreached one is one pooled frame with no kill switch and no order (nothing cancels it, no chain holds it)
    /// that holds a live count until it is reached. Returns whether it waits; the last of the frames to end looks again
    /// and quiesces if every marker is reached (a later quantum's stage that used this one may have covered a newer
    /// marker meanwhile, which starts another round). A kill allocates the `Vec` of the markers it waits for.
    ///
    /// The live count is zero here, so no other frame of the quantum counts; the counts are taken before any frame is
    /// registered, so that one reached at once cannot end the quantum under the registrations still to come.
    fn hold_killed_work(self: &Arc<Self>) -> bool {
        if !self.kill_set() {
            return false;
        }
        let lanes = &self.core.runtime.lanes;
        let mut unreached = Vec::new();
        let mut used = self.lanes.used();
        while used != 0 {
            let lane = used.trailing_zeros() as usize;
            used &= used - 1;
            let marker = self.lane_marker(lane);
            if !lanes.reached(marker) {
                unreached.push(marker);
            }
        }
        if unreached.is_empty() {
            return false;
        }
        self.live.fetch_add(unreached.len(), Ordering::AcqRel);
        for marker in unreached {
            self.send(
                Kind::DeviceWork,
                self.header(None, false),
                Some(Wait::Marker(marker)),
                None,
                None,
            );
        }
        true
    }

    /// Runs `stage` (in its frame's `execute`), unless the quantum stopped. `inputs` and `waits` are the frame's
    /// scratch: the markers the stage's predecessors and external edges brought, and those of them on other lanes.
    fn run_stage(
        self: &Arc<Self>,
        stage: StageId,
        inputs: &mut Vec<Marker>,
        waits: &mut Vec<Marker>,
        held: &AtomicBool,
    ) -> Option<Result<Submitted, StageError>> {
        let _hot = HotScope::enter();
        if self.stopped.load(Ordering::Acquire) {
            return None;
        }
        let index = stage.0;
        let state = &self.stages[index];
        let topology = &self.core.topology;
        // SAFETY: this thread owns the stage's frame: `lane` is its to write, and every stage it reads
        // (its predecessors, and the path predecessor among them) submitted before its final arrival, which ordered
        // their writes before this call.
        let lane = unsafe {
            state.attempted.set(true);
            let spec = &self.core.spec.stages[index];
            let lane = (!spec.lanes.is_empty()).then(|| {
                // Java `continuedLane`: a root continues its graph's home lane; any other stage its path predecessor's
                // (none when that predecessor ran on no lane).
                let continued = if topology.submission_predecessors[index].is_empty() {
                    Some(self.home_lane)
                } else {
                    topology.path_predecessor[index]
                        .map(|p| self.stages[p.0].lane.get())
                        .filter(|&l| l != NO_LANE)
                        .map(|l| LaneId(l as u16))
                };
                self.core
                    .runtime
                    .lanes
                    .choose(stage.0, &spec.lanes, continued)
            });
            if let Some(lane) = lane {
                state.lane.set(u32::from(lane.0));
            }
            inputs.clear();
            for &predecessor in &topology.submission_predecessors[index] {
                self.stages[predecessor].out.read(|out| {
                    for &marker in out {
                        merge(inputs, marker);
                    }
                });
            }
            self.ext.read(|ext| {
                let mut cursor = ext.stage_lists[index].0;
                while cursor != NO_EXT_SLOT {
                    let slot = &ext.active[cursor];
                    debug_assert_eq!(slot.to_stage, stage);
                    #[cfg(test)]
                    self.core.ext_visits.fetch_add(1, Ordering::Relaxed);
                    if slot.kind == EdgeKind::Submission {
                        slot.markers.read(|markers| {
                            for &marker in markers {
                                merge(inputs, marker);
                            }
                        });
                    }
                    cursor = slot.next_for_stage;
                }
            });
            lane
        };
        waits.clear();
        waits.extend(inputs.iter().copied().filter(|m| Some(m.lane) != lane));
        let cx = StageCx {
            stage,
            lane,
            waits,
            lanes: &self.core.runtime.lanes,
            gates: self,
            held,
        };
        // SAFETY: the quantum is taken by the retirement, after every stage is done.
        Some(unsafe {
            self.quantum.read(|quantum| {
                self.core.stages[index]
                    .run(quantum.as_ref().expect("a running quantum is bound"), &cx)
            })
        })
    }

    /// A stage frame ended with `result`. Returns whether its live count is to be dropped (a retried stage keeps it, and
    /// a stage that took a gate in its run passes it to the gate). `held`: the run took a gate.
    fn stage_ended(
        self: &Arc<Self>,
        stage: StageId,
        result: Option<Result<Submitted, StageError>>,
        inputs: &[Marker],
        alive: bool,
        held: bool,
    ) -> bool {
        if held {
            return self.held_ended(stage, result, inputs);
        }
        match result {
            Some(Ok(submitted)) => match self.foreign(&submitted) {
                None => self.submitted(stage, submitted, inputs),
                Some(error) => {
                    self.fail(stage, error);
                    self.release_foreign(stage, submitted);
                }
            },
            Some(Err(StageError::Retry)) if alive => {
                // The live count passes to the retry, which offers the stage again.
                self.retry(stage);
                return false;
            }
            Some(Err(StageError::Retry)) => {
                self.note(QuantumOutcome::Killed);
            }
            Some(Err(StageError::Held)) => {
                self.fail(stage, held_without_gate());
                self.release_pins(stage, None);
            }
            Some(Err(error)) => {
                self.fail(stage, error);
                self.release_pins(stage, None);
            }
            None if !alive => self.note(QuantumOutcome::Killed),
            None => {}
        }
        true
    }

    /// The failed quantum's stage `stage` answered with a marker that is no lane of the pool: its pins go, and its host
    /// completion still holds the quantum live.
    fn release_foreign(self: &Arc<Self>, stage: StageId, submitted: Submitted) {
        self.release_pins(stage, None);
        if let Some(host) = submitted.completion {
            self.live.fetch_add(1, Ordering::AcqRel);
            // A foreign marker is never reached: it cannot hold the quantum.
            self.completes(stage, None, Some(host), None);
        }
    }

    /// `stage`'s run took a gate ([`StageCx::hold`]) and ended with `result`. Returns whether its live count is to be
    /// dropped: not when the count is the gate's (the stage is parked, or the gate was released while the run went on and
    /// the stage is published again here).
    fn held_ended(
        self: &Arc<Self>,
        stage: StageId,
        result: Option<Result<Submitted, StageError>>,
        inputs: &[Marker],
    ) -> bool {
        let broke = gate_taken_but_not_held;
        match result {
            Some(Err(StageError::Held)) | None => {}
            Some(Err(StageError::Retry)) => {
                self.fail(stage, broke());
                self.release_pins(stage, None);
            }
            // The stage's own error stands as the cause.
            Some(Err(error)) => {
                self.fail(stage, error);
                self.release_pins(stage, None);
            }
            // The quantum fails first, so that the submission below is handled as a stopped quantum's: the stage did
            // submit, so its marker joins the boundary and its host completion keeps the quantum live until it is ready
            // (device work and the work a completion polls may still read what the quantum holds).
            Some(Ok(submitted)) => {
                self.fail(stage, broke());
                match self.foreign(&submitted) {
                    None => self.submitted(stage, submitted, inputs),
                    Some(_) => self.release_foreign(stage, submitted),
                }
            }
        }
        self.gate_after_run(stage)
    }

    /// The run of `stage`, which took a gate, ended: parks the stage, or does what the spender of the gate left to this
    /// end. Returns whether the stage's live count is to be dropped.
    fn gate_after_run(self: &Arc<Self>, stage: StageId) -> bool {
        match self.stages[stage.0].run_ended_with_gate() {
            RunEnd::Parked => false,
            RunEnd::Released => {
                self.offer(stage);
                false
            }
            RunEnd::Failed => true,
            RunEnd::NoGate => {
                // `held` says the run took a gate, and only this end moves the gate out of `GATE_RUNNING` but a spender.
                debug_assert!(false, "a run that took a gate ended with no gate out");
                true
            }
        }
    }

    /// The failure of a stage whose marker names a queue that is no lane of the pool: the boundary could never
    /// reach it.
    fn foreign(&self, submitted: &Submitted) -> Option<StageError> {
        foreign_marker(&self.core.runtime.lanes, submitted)
    }

    /// Whether `marker` is of a lane of this graph's pool, and of that lane's queue.
    fn is_lane_marker(&self, marker: Marker) -> bool {
        is_pool_marker(&self.core.runtime.lanes, marker)
    }

    /// A stage frame failed outright (`execute` panicked or returned an error). Returns whether its live count is to be
    /// dropped (not when a gate taken in the run holds it). `held`: the run took a gate.
    fn stage_errored(self: &Arc<Self>, stage: StageId, error: FrameError, held: bool) -> bool {
        let name = self.core.spec.stages[stage.0].name;
        self.fail(
            stage,
            StageError::Fatal(format!("stage {name} failed: {error}")),
        );
        self.release_pins(stage, None);
        !held || self.gate_after_run(stage)
    }

    /// `stage` answered [`StageError::Retry`]: it runs again on a lane's progress or at the
    /// backstop (its live count is kept).
    fn retry(self: &Arc<Self>, stage: StageId) {
        // It has not submitted: a kill while it waits abandons it.
        let runtime = &self.core.runtime;
        runtime.retries.retries.fetch_add(1, Ordering::Relaxed);
        let wake = &self.retry_wakes[stage.0];
        // SAFETY: the stage runs once at a time, and its previous wake-up fired before the frame that runs it again was
        // published.
        unsafe { wake.prepare() };
        self.send(
            Kind::Retry(stage),
            self.header(None, true),
            Some(Wait::Wake(wake.clone())),
            None,
            None,
        );
    }

    /// A retried stage's wake-up arrived. Returns whether its live count is to be dropped.
    fn retry_woke(self: &Arc<Self>, stage: StageId, alive: bool) -> bool {
        if !alive {
            self.note(QuantumOutcome::Killed);
            return true;
        }
        if self.stopped.load(Ordering::Acquire) {
            return true;
        }
        self.offer(stage);
        false
    }

    /// The latest marker of `marker`'s lane joins the quantum's boundary.
    fn record(&self, marker: Marker) {
        self.lanes.record(usize::from(marker.lane.0), marker.value);
    }

    /// The latest marker of every lane the quantum used, appended to `into`.
    fn frontier_into(&self, into: &mut Vec<Marker>) {
        let mut used = self.lanes.used();
        while used != 0 {
            let lane = used.trailing_zeros() as usize;
            used &= used - 1;
            into.push(self.lane_marker(lane));
        }
    }

    /// The latest marker of `lane`, a lane the quantum used.
    fn lane_marker(&self, lane: usize) -> Marker {
        let id = LaneId(lane as u16);
        Marker::new(
            self.core.runtime.lanes.lane(id).id(),
            id,
            self.lanes.value(lane),
        )
    }

    /// `stage` submitted: its edges are satisfied (submission edges now, completion edges once its
    /// work completed). `inputs` are the markers it ran after, passed on when it queued none.
    fn submitted(self: &Arc<Self>, stage: StageId, submitted: Submitted, inputs: &[Marker]) {
        let _hot = HotScope::enter();
        let index = stage.0;
        let Submitted { marker, completion } = submitted;
        // Device order passes through a stage that queued nothing.
        // SAFETY: this thread owns the stage's frame; the readers of `out` come after the seal below, or after the
        // successors' final arrival.
        unsafe {
            self.stages[index].submitted.set(true);
            self.stages[index].out.write(|out| {
                out.clear();
                match marker {
                    Some(marker) => out.push(marker),
                    None => out.extend_from_slice(inputs),
                }
            });
        }
        if let Some(marker) = marker {
            self.record(marker);
        }
        let completion_edge = self.core.topology.has_completion_successor[index];
        self.release_pins(stage, marker);
        self.release_waiters(stage, Sealed::Submitted);
        if self.halted() {
            if self.kill_set() {
                self.note(QuantumOutcome::Killed);
            }
            // A host completion still holds the quantum live, whether or not an edge would consume it (Java's
            // deferral): its work may still use what the quantum holds. If a kill cancels it before the stage's marker
            // is reached, the marker holds the quantum from there (`hold_device_work`).
            if let Some(host) = completion {
                self.live.fetch_add(1, Ordering::AcqRel);
                self.completes(stage, None, Some(host), marker);
            } else if let Some(marker) = marker
                && completion_edge
                && self.kill_set()
            {
                // The completion its edge would have waited for is not registered: the killed quantum still waits for
                // the marker before it quiesces, as for a completion the kill cancelled.
                self.hold_device_work(stage, marker, true);
            }
            return;
        }
        if completion_edge {
            self.live.fetch_add(1, Ordering::AcqRel);
            self.completes(stage, marker, completion, marker);
        } else if let Some(host) = completion {
            // The boundary has the marker; the host completion holds a live count until it is ready (and the marker
            // until it is reached, if a kill cancels the host completion first).
            self.live.fetch_add(1, Ordering::AcqRel);
            self.completes(stage, None, Some(host), marker);
        }
        for &(successor, kind) in &self.core.topology.successors[index] {
            if kind == EdgeKind::Submission {
                self.arrive(successor);
            }
        }
    }

    /// Registers the arrival frame of `stage`'s completion: when its `marker` is reached and its `host` completion is
    /// ready.
    ///
    /// On the predecessor's ordered lane, if it has one: its completions (emitted in registration order) then publish
    /// their successors in that order, so an ordered successor keeps the predecessor's order.
    ///
    /// `holds` is the marker of the stage's own work. The frame carries it: if a kill cancels the completion before
    /// that work is reached (a kill ends the completion's entry in the source at its next visit, whatever the stage's order), the quantum
    /// stays live until it is ([`hold_device_work`](Self::hold_device_work)).
    fn completes(
        self: &Arc<Self>,
        stage: StageId,
        marker: Option<Marker>,
        host: Option<Box<dyn Ready>>,
        holds: Option<Marker>,
    ) {
        let ordered = self.core.spec.stages[stage.0].ordered;
        // Java `RetiredEdge`: the retirement is armed on the producer's lane, and its status settled when it arrives.
        let wait = match (marker, &host) {
            (Some(marker), _) if self.arm_edge(stage, marker) => {
                let cell = self.stages[stage.0].edge_cell.clone();
                if host.is_some() {
                    Wait::RetiredHost(cell)
                } else {
                    Wait::Retired(cell)
                }
            }
            (Some(marker), None) => Wait::Marker(marker),
            (Some(marker), Some(_)) => Wait::MarkerHost(marker),
            (None, Some(_)) => Wait::Host,
            // Nothing to wait for: the next poll emits it.
            (None, None) => Wait::Now,
        };
        // The host completion stays in the frame's slot, which the entry only polls: a kill ends the entry, and the
        // frame's end takes the host completion back to wait for it again (`hold_host_work`).
        self.send(
            Kind::Completions(stage),
            self.header(ordered, true),
            Some(wait),
            holds,
            host,
        );
    }

    /// Arms the retirement of a completion edge on the lane `marker` is of, when that lane has control. False when it
    /// has none, or the arming was refused.
    fn arm_edge(&self, stage: StageId, marker: Marker) -> bool {
        let state = &self.stages[stage.0];
        let lanes = &self.core.runtime.lanes;
        if usize::from(marker.lane.0) >= lanes.len() {
            return false;
        }
        let Some(control) = lanes.lane(marker.lane).control() else {
            return false;
        };
        state.edge_cell.rearm();
        if control.notify_retired(&state.edge_cell).is_err() {
            return false;
        }
        // SAFETY: this thread owns the stage's frame until its arrival is registered.
        unsafe { state.edge_armed.set(true) };
        true
    }

    /// A kill ended `stage`'s completion (or kept its completion edge from being registered) while the device may not
    /// have reached the stage's work, `marker`: the quantum stays live until it has. What the stage's work uses is the
    /// quantum's, and quiescing would run the `abandoned` hooks and let go of it under the device.
    ///
    /// The wait is one pooled frame with no kill switch and no order, so it is no chain entry: nothing cancels it and it
    /// holds no chain back (a killed chain head still ends at once and promotes the next, whose device work the lane
    /// orders behind this marker anyway). It waits for the retirement armed for the stage's completion edge, if one
    /// was (so its callback has arrived before the run can be reused and its cell armed again), or else for the
    /// marker. The wait is on the marker (or on the retirement, which itself follows it), so the quantum retires only
    /// once the queue's `completed()` has advanced past it: a backend must advance `completed()` past the markers of a
    /// faulted device too (CUDA's poison does, by reporting them claimed), or a killed quantum never retires.
    /// Returns whether it waits: false when the work is reached already. With `take`, it takes a live count of
    /// its own; otherwise the caller's count passes to it.
    fn hold_device_work(self: &Arc<Self>, stage: StageId, marker: Marker, take: bool) -> bool {
        let state = &self.stages[stage.0];
        // SAFETY: written by `arm_edge` before the completion was registered, and read after its frame was handed out
        // (or by the thread that owns the stage's frame, before any registration).
        let armed = unsafe { state.edge_armed.get() };
        let reached = if armed {
            state.edge_cell.arrived()
        } else {
            self.core.runtime.lanes.reached(marker)
        };
        if reached {
            return false;
        }
        if take {
            self.live.fetch_add(1, Ordering::AcqRel);
        }
        let wait = if armed {
            Wait::Retired(state.edge_cell.clone())
        } else {
            Wait::Marker(marker)
        };
        self.send(
            Kind::DeviceWork,
            self.header(None, false),
            Some(wait),
            None,
            None,
        );
        true
    }

    /// A kill ended `stage`'s completion while its host completion, `host`, was not ready: the quantum stays live
    /// until it is, as the work it stands for may still use what the quantum holds. The wait is one pooled frame
    /// with no kill switch and no order, like [`hold_device_work`](Self::hold_device_work)'s, so nothing cancels it;
    /// the caller's live count passes to it. When the host work is done it holds the quantum for the stage's
    /// marker, `holds`, if that is not reached yet.
    fn hold_host_work(
        self: &Arc<Self>,
        stage: StageId,
        host: Box<dyn Ready>,
        holds: Option<Marker>,
    ) {
        self.send(
            Kind::HostWork(stage),
            self.header(None, false),
            Some(Wait::Host),
            holds,
            Some(host),
        );
    }

    /// A completion arrival of `stage`'s ended: its completion-edge successors arrive.
    fn completed(self: &Arc<Self>, stage: StageId, alive: bool) {
        if alive && self.edge_failed(stage) {
            return;
        }
        if !alive {
            self.note(QuantumOutcome::Killed);
        } else if !self.stopped.load(Ordering::Acquire) {
            for &(successor, kind) in &self.core.topology.successors[stage.0] {
                if kind == EdgeKind::Completion {
                    self.arrive(successor);
                }
            }
        }
    }

    /// Settles the retirement of `stage`'s completion edge, if one was armed: a device failure fails the quantum and
    /// releases no successor (Java `RetiredEdge.execute`).
    fn edge_failed(&self, stage: StageId) -> bool {
        let state = &self.stages[stage.0];
        // SAFETY: the arrival that settles the edge runs after the stage's frame ended.
        let (armed, lane) = unsafe { (state.edge_armed.get(), state.lane.get()) };
        if !armed || lane == NO_LANE {
            return false;
        }
        let Some(status) = state.edge_cell.status() else {
            return false;
        };
        let Some(control) = self.core.runtime.lanes.lane(LaneId(lane as u16)).control() else {
            return false;
        };
        match control.confirm_retired(status) {
            Some(error) => {
                self.fail_device(error.to_string());
                true
            }
            None => false,
        }
    }

    /// The marker of an external completion edge was reached. Returns whether this was the last, and the edge's live
    /// count is to be dropped.
    fn external_reached(self: &Arc<Self>, index: usize, alive: bool) -> bool {
        // SAFETY: the slots do not change while the quantum runs.
        let (to, last) = unsafe {
            self.ext.read(|ext| {
                let slot = &ext.active[index];
                (slot.to_stage, slot.left.fetch_sub(1, Ordering::AcqRel) == 1)
            })
        };
        if !last {
            return false;
        }
        if !alive {
            self.note(QuantumOutcome::Killed);
        } else if !self.stopped.load(Ordering::Acquire) {
            self.arrive(to);
        }
        true
    }

    /// Ends the pins this quantum's external edges into `stage` hold, the used stage's `marker`
    /// joining the earlier quanta's boundaries.
    fn release_pins(&self, stage: StageId, marker: Option<Marker>) {
        // SAFETY: the slots do not change while the quantum runs, and a pin is taken by the stage it serves (once:
        // it submits or fails once) or by the quiesce, after every stage is done.
        let mut cursor = unsafe { self.ext.read(|ext| ext.stage_lists[stage.0].0) };
        while cursor != NO_EXT_SLOT {
            // SAFETY: as above.
            let (pin, next) = unsafe {
                self.ext.read(|ext| {
                    let slot = &ext.active[cursor];
                    debug_assert_eq!(slot.to_stage, stage);
                    #[cfg(test)]
                    self.core.ext_visits.fetch_add(1, Ordering::Relaxed);
                    (slot.pin.write(Option::take), slot.next_for_stage)
                })
            };
            if let Some(pin) = pin {
                if let Some(marker) = marker {
                    pin.upstream().cover(marker);
                }
                drop(pin);
            }
            cursor = next;
        }
    }

    /// Seals `stage`'s stack for `why`, and satisfies the external edges that waited on it.
    fn release_waiters(&self, stage: StageId, why: Sealed) {
        for node in self.stages[stage.0].waiters.seal(why) {
            self.deliver(stage, why, node);
        }
    }

    /// Satisfies the external edge in `node` with what `stage` has to give: its output markers, or (swept) the
    /// markers of the whole quantum.
    fn deliver(&self, stage: StageId, why: Sealed, node: NonNull<ExtSlot>) {
        // SAFETY: the stack handed the node over (or refused it): this thread owns its markers and target until the
        // target arrives, and the node is valid until then. `out` is final once the stack is sealed `Submitted`.
        let (target, index) = unsafe {
            let slot = node.as_ref();
            slot.markers.write(|markers| {
                markers.clear();
                match why {
                    Sealed::Submitted => self.stages[stage.0]
                        .out
                        .read(|out| markers.extend_from_slice(out)),
                    Sealed::Swept => self.frontier_into(markers),
                }
            });
            let target = slot
                .target
                .write(Option::take)
                .expect("an edge arrives once");
            (target, slot.index)
        };
        target.external_arrived(index);
    }

    /// Java `quiesce`, up to the sweep: the quantum's own lanes join the retire lane, the stages that never submitted are
    /// abandoned (with the home lane, which is then the retire lane, behind that join), and only then are later quanta waiting on its stages released,
    /// so what a hook releases is there for them. Its own token is dropped (the retirement is armed once no pin is left).
    fn quiesce(self: &Arc<Self>, ends: Ends) {
        self.take_over_external_waits();
        let used = self.lanes.used();
        // A quantum that used no lane yet and runs no hook that may enqueue joins nothing now: the boundary chooses
        // its retire lane then, from the lanes used by then (a later quantum's `cover` adds lanes only while it pins
        // this one, and the release of the last pin, which arms the boundary, is ordered after every such `cover`).
        let hooks = self.hooks_may_enqueue();
        // SAFETY: every stage is done and every pin is gone or kept by a later quantum: this thread is the only writer.
        unsafe {
            self.retire_lane
                .set((used != 0 || hooks).then(|| self.choose_retire_lane(used)));
        }
        if used != 0 {
            // A join this early covers the quantum's own markers; the boundary joins again for the markers later quanta
            // add while they pin it (an await of a marker that is already awaited orders nothing more).
            let _ = self.join_lanes(used);
        }
        let any = self.abandon_unsubmitted();
        // SAFETY: every stage is done and every pin is gone or kept by a later quantum: this thread is the only writer.
        unsafe { self.abandoned_on_lanes.set(any) };
        for index in 0..self.stages.len() {
            self.release_waiters(StageId(index), Sealed::Swept);
        }
        // SAFETY: every stage is done: no one releases a pin any more.
        let count = unsafe { self.ext.read(|ext| ext.active.len()) };
        for index in 0..count {
            // SAFETY: as above.
            let pin = unsafe {
                self.ext
                    .read(|ext| ext.active[index].pin.write(Option::take))
            };
            drop(pin);
        }
        // The quantum's own token: the last hold arms the boundary from here when no reference and no later quantum's
        // stage holds the quantum any more.
        if self.holds.fetch_sub(1, Ordering::AcqRel) == 1 {
            self.arm_boundary(ends);
        }
    }

    /// Whether the `abandoned` hook of any unsubmitted stage may enqueue device work on the home lane.
    fn hooks_may_enqueue(&self) -> bool {
        self.stages.iter().enumerate().any(|(index, state)| {
            // SAFETY: every stage is done: `submitted` is no longer written.
            !unsafe { state.submitted.get() } && self.core.abandoned_may_enqueue[index]
        })
    }

    /// The lane the quantum's retirement is armed on, and the others it used join. A quantum that used a lane retires
    /// on one it used, so its completion never waits behind work on a lane it never touched: its home lane when it used
    /// that (or when the `abandoned` hook of an unsubmitted stage may enqueue on the home lane, which the
    /// retirement must then cover), else the lowest lane it used that has control. With no lane used, or none with
    /// control, the home lane.
    fn choose_retire_lane(&self, used: u64) -> LaneId {
        let home = self.home_lane;
        if self.hooks_may_enqueue() || used & (1u64 << home.0) != 0 {
            return home;
        }
        let lanes = &self.core.runtime.lanes;
        let mut rest = used;
        while rest != 0 {
            let lane = rest.trailing_zeros() as u16;
            rest &= rest - 1;
            if lanes.lane(LaneId(lane)).control().is_some() {
                return LaneId(lane);
            }
        }
        home
    }

    /// The quantum's boundary takes over the markers its external edges brought (Java `awaitExternals`, which joins
    /// every slot's marker to the retire lane), so a later quantum released onto this one still follows the quanta before
    /// it. A stage that never submitted (killed, failed, a CPU stage) did not wait for them itself.
    fn take_over_external_waits(&self) {
        // SAFETY: every stage is done: the slots and their markers are no longer written.
        let count = unsafe { self.ext.read(|ext| ext.active.len()) };
        for index in 0..count {
            // SAFETY: as above.
            unsafe {
                self.ext.read(|ext| {
                    let slot = &ext.active[index];
                    slot.markers.read(|markers| {
                        for &marker in markers {
                            if self.is_lane_marker(marker) {
                                self.record(marker);
                            }
                        }
                    });
                });
            }
        }
    }

    /// Every pin is gone: Java `quiesce`. The lanes the quantum used join the retire lane (when it has control), the
    /// stages that never submitted are abandoned (with the home lane, behind the join), and the retirement is armed:
    /// one on the retire lane, or one completion per lane the quantum used.
    ///
    /// `ends` is where the last hold went: [`Ends::OwnFrame`] when it went in the call that dropped the quantum's last
    /// live count, a frame of the quantum.
    fn arm_boundary(self: &Arc<Self>, ends: Ends) {
        let used = self.lanes.used();
        // SAFETY: `quiesce` wrote it before this call, and this thread holds the last pin.
        if unsafe { self.retire_lane.get() }.is_none() {
            // SAFETY: as above.
            unsafe { self.retire_lane.set(Some(self.choose_retire_lane(used))) };
        }
        let joined = used != 0 && self.join_lanes(used);
        // SAFETY: written by `quiesce`, which happens before this call.
        let hooks_ran = unsafe { self.abandoned_on_lanes.get() };
        let retire_controls = self
            .core
            .runtime
            .lanes
            .lane(self.retire_lane())
            .control()
            .is_some();
        // Java always arms `home.notifyRetired` after `abandonUnsubmitted(home)`: here when a lane was used, or an
        // `abandoned` hook that may enqueue on `home` ran on a home lane that can arm one (the retire lane is then
        // home: what the hook submitted to home is covered before `retired` and `retire` drop anything; a query-only
        // home lane gives a hook nothing to enqueue). A quantum with
        // neither has nothing on a lane for a retirement to cover and arms none: it concludes in the frame that ended its
        // last stage, or else in a pooled frame.
        if used == 0 && (!hooks_ran || !retire_controls) {
            match ends {
                Ends::OwnFrame => self.conclude(),
                Ends::Elsewhere => self.offer_retirement(),
            }
            return;
        }
        if (used == 0 || joined) && self.arm_retirement() {
            return;
        }
        if used == 0 {
            // A hook that may enqueue on `home` ran and the home lane refused the retirement: the hooks' work is
            // uncovered, which the quantum reports (as `DeviceFailed` when no earlier cause was claimed; a hook ran,
            // so `retire` usually cannot tell covered work from uncovered).
            self.note(QuantumOutcome::DeviceFailed {
                cause: "the retirement covering the abandoned hooks' work could not be armed on the home lane".into(),
            });
            self.offer_retirement();
            return;
        }
        // The lanes are only a query side (or the join could not be made): one completion per lane.
        // One per lane, and one for this arming, so that the boundary cannot end before every lane is in.
        self.boundary_left
            .store(used.count_ones() as usize + 1, Ordering::Release);
        let mut lanes = used;
        while lanes != 0 {
            let lane = lanes.trailing_zeros() as usize;
            lanes &= lanes - 1;
            self.send(
                Kind::Boundary,
                self.header(None, false),
                Some(Wait::Marker(self.lane_marker(lane))),
                None,
                None,
            );
        }
        if self.boundary_left.fetch_sub(1, Ordering::AcqRel) == 1 {
            self.offer_retirement();
        }
    }

    /// Every other lane the quantum used joins the retire lane on the device (it awaits that lane's latest marker of the
    /// quantum). False when the lanes offer no control or a join was refused: the caller waits for each lane's marker
    /// instead.
    fn join_lanes(&self, used: u64) -> bool {
        let lanes = &self.core.runtime.lanes;
        let Some(retire) = lanes.lane(self.retire_lane()).control() else {
            return false;
        };
        let mut others = used & !(1u64 << self.retire_lane().0);
        while others != 0 {
            let lane = others.trailing_zeros() as usize;
            others &= others - 1;
            let marker = self.lane_marker(lane);
            // SAFETY: `quiesce` and then the boundary call this, one after the other, never at once.
            let seen = unsafe { self.joined_values.read(|v| v[lane]) };
            if seen == marker.value {
                continue;
            }
            if retire.await_marker(marker).is_err() {
                return false;
            }
            // SAFETY: as above.
            unsafe { self.joined_values.write(|v| v[lane] = marker.value) };
        }
        true
    }

    /// The lane `quiesce` chose for the retirement.
    fn retire_lane(&self) -> LaneId {
        // SAFETY: written by `quiesce` or the boundary, which happen before the retirement.
        unsafe { self.retire_lane.get() }.unwrap_or(self.home_lane)
    }

    /// Arms one retirement on the retire lane, whose callback leaves its status in this run's cell. A frame emitted when
    /// the cell is filled settles it and concludes the quantum. False when the arming was refused (nothing is then
    /// waiting on the cell).
    fn arm_retirement(self: &Arc<Self>) -> bool {
        let lanes = &self.core.runtime.lanes;
        let Some(retire) = lanes.lane(self.retire_lane()).control() else {
            return false;
        };
        self.retire_cell.rearm();
        if retire.notify_retired(&self.retire_cell).is_err() {
            return false;
        }
        self.send(
            Kind::Retired,
            self.header(None, false),
            Some(Wait::Retired(self.retire_cell.clone())),
            None,
            None,
        );
        true
    }

    /// Java `abandonUnsubmitted(home)`: every stage that never submitted (it never ran, or ran and failed) gets its hook,
    /// in stage order, once, receiving `Some(home)` when the stage names a lane and did not opt out via
    /// [`Stage::abandoned_may_enqueue`], and `None` otherwise (structurally preventing uncovered device enqueues). A hook
    /// that panics fails the quantum and the others still run. Returns whether any unsubmitted stage's `abandoned` hook
    /// may have enqueued device work on the home lane.
    fn abandon_unsubmitted(&self) -> bool {
        let home = self.core.runtime.lanes.lane(self.home_lane);
        let mut any = false;
        // SAFETY: every stage is done; the quantum is taken by the retirement, after the boundary.
        unsafe {
            self.quantum.read(|quantum| {
                let quantum = quantum.as_ref().expect("a quiescing quantum is bound");
                for (index, state) in self.stages.iter().enumerate() {
                    if state.submitted.get() {
                        continue;
                    }
                    let may_enqueue = self.core.abandoned_may_enqueue[index];
                    any |= may_enqueue;
                    let hook_home = may_enqueue.then_some(&**home);
                    let hook = catch_unwind(AssertUnwindSafe(|| {
                        self.core.stages[index].abandoned(quantum, hook_home);
                    }));
                    if hook.is_err() {
                        self.note(QuantumOutcome::Failed {
                            stage: StageId(index),
                            error: StageError::Fatal("the stage's abandoned hook panicked".into()),
                        });
                    }
                }
            });
        }
        any
    }

    /// The retire lane's retirement arrived: settles its status. A failure of the device work fails the quantum.
    fn settle_boundary(&self) {
        let lanes = &self.core.runtime.lanes;
        let Some(status) = self.retire_cell.status() else {
            return;
        };
        if let Some(control) = lanes.lane(self.retire_lane()).control()
            && let Some(error) = control.confirm_retired(status)
        {
            self.note(QuantumOutcome::DeviceFailed {
                cause: error.to_string(),
            });
        }
    }

    fn offer_retirement(self: &Arc<Self>) {
        self.send(Kind::Retire, self.header(None, false), None, None, None);
    }

    fn conclude(self: &Arc<Self>) {
        // SAFETY: the boundary is reached, every pin is gone and every frame is done: the retirement is the only
        // thread that touches the quantum and the cause.
        let Some(quantum) = (unsafe { self.quantum.write(Option::take) }) else {
            return;
        };
        self.run_retired(&quantum);
        // SAFETY: as above.
        let cause = unsafe { self.cause.take() };
        let outcome = cause.unwrap_or(QuantumOutcome::Completed);
        let retired = catch_unwind(AssertUnwindSafe(|| (self.core.retire)(quantum, outcome)));
        self.core.live.fetch_sub(1, Ordering::AcqRel);
        // SAFETY: as above. Taken before the run goes back to the pool, where the next quantum binds its own; dropped
        // after it, so that the lake sees the quantum gone only once everything of it is.
        let unit = unsafe { self.unit.write(Option::take) };
        self.unbind();
        drop(unit);
        if let Err(panic) = retired {
            resume_unwind(panic);
        }
    }
}

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> Run<Q, L> {
    /// Each stage that ran gets its `retired` hook, in stage order (Java `conclude`): `committed` is true while nothing
    /// failed or stopped the quantum and the stage submitted. A hook that panics fails the quantum and ends the commits.
    fn run_retired(&self, quantum: &Q) {
        let mut committed = !self.halted() && !self.cause.is_claimed();
        for (index, state) in self.stages.iter().enumerate() {
            // SAFETY: every stage is done, and `attempted` and `submitted` are final.
            let (attempted, submitted) = unsafe { (state.attempted.get(), state.submitted.get()) };
            if !attempted {
                continue;
            }
            let stage = &self.core.stages[index];
            let hook = catch_unwind(AssertUnwindSafe(|| {
                stage.retired(quantum, committed && submitted);
            }));
            if hook.is_err() {
                committed = false;
                self.note(QuantumOutcome::Failed {
                    stage: StageId(index),
                    error: StageError::Fatal("the stage's retired hook panicked".into()),
                });
            }
        }
    }
}

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> GateSource for Arc<Run<Q, L>> {
    fn hold_gate(&self, stage: StageId) -> Gate {
        self.stages[stage.0]
            .gate
            .store(GATE_HELD, Ordering::Release);
        Gate {
            held: Some((self.clone() as Arc<dyn GateTarget>, stage)),
        }
    }

    fn hold_gate_in_run(&self, stage: StageId) -> Gate {
        // Relaxed: the spender gets the gate from this thread by some hand-over of its own (a channel, a lock), which
        // orders this store before its exchange.
        self.stages[stage.0]
            .gate
            .store(GATE_RUNNING, Ordering::Relaxed);
        Gate {
            held: Some((self.clone() as Arc<dyn GateTarget>, stage)),
        }
    }
}

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> GateTarget for Run<Q, L> {
    fn release_gate(self: Arc<Self>, stage: StageId) {
        // A stage whose run is still going is published by that run's end, never beside it.
        if self.stages[stage.0].spend_gate(GATE_RELEASED) == Spend::Now {
            self.offer(stage);
        }
    }

    fn fail_gate(self: Arc<Self>, stage: StageId, error: StageError) {
        let spend = fail_gate_of(
            &self.cause,
            &self.stopped,
            &self.stages[stage.0],
            stage,
            error,
            self.kill_set(),
        );
        if spend == Spend::Now {
            self.finish_one(Ends::Elsewhere);
        }
    }
}

/// Fails the quantum for a gate of `stage_run` that is spent as failed, and spends it.
///
/// The cause is noted before the gate is spent: once it is, the end of the run may drop the stage's count, and with the
/// last count the quantum retires and reads the cause. A killed quantum ends as killed, whichever way its gate is spent
/// (unless it had failed already: the first cause stands). A function of its own so that the loom model runs this code.
fn fail_gate_of(
    cause: &FirstCause<QuantumOutcome>,
    stopped: &AtomicBool,
    stage_run: &StageRun,
    stage: StageId,
    error: StageError,
    killed: bool,
) -> Spend {
    if killed {
        cause.claim(QuantumOutcome::Killed);
    }
    cause.claim(QuantumOutcome::Failed { stage, error });
    stopped.store(true, Ordering::Release);
    stage_run.spend_gate(GATE_FAILED)
}

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> Upstream for Run<Q, L> {
    fn has_stage(&self, stage: StageId) -> bool {
        stage.0 < self.stages.len()
    }

    fn subscribe(&self, stage: StageId, node: NonNull<ExtSlot>) {
        debug_assert!(
            stage.0 < self.stages.len(),
            "start validated from_stage {}",
            stage.0
        );
        // SAFETY: the node is a later quantum's slot, valid until its edge arrives, and in no stack.
        if let Err(why) = unsafe { self.stages[stage.0].waiters.push(node) } {
            self.deliver(stage, why, node);
        }
    }

    fn cover(&self, marker: Marker) {
        // A later quantum of another graph may run on another pool of lanes; its markers are no lane of this one.
        if self.is_lane_marker(marker) {
            self.record(marker);
        }
    }

    fn add_hold(&self) {
        self.holds.fetch_add(1, Ordering::Relaxed);
    }

    fn release_hold(self: Arc<Self>) {
        if self.holds.fetch_sub(1, Ordering::AcqRel) == 1 {
            self.arm_boundary(Ends::Elsewhere);
        }
    }
}

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> Downstream for Run<Q, L> {
    fn external_arrived(self: Arc<Self>, index: usize) {
        // SAFETY: the slots do not change while the quantum runs; the thread that satisfied the edge wrote the markers
        // before this call.
        let (to, kind, count) = unsafe {
            self.ext.read(|ext| {
                let slot = &ext.active[index];
                (slot.to_stage, slot.kind, slot.markers.read(Vec::len))
            })
        };
        if kind == EdgeKind::Completion && count > 0 && !self.halted() {
            // The edge's live count passes to the frames that arrive once the markers are reached.
            // SAFETY: as above.
            unsafe {
                self.ext
                    .read(|ext| ext.active[index].left.store(count, Ordering::Release))
            };
            for at in 0..count {
                // SAFETY: as above.
                let marker = unsafe {
                    self.ext
                        .read(|ext| ext.active[index].markers.read(|m| m[at]))
                };
                self.send(
                    Kind::External(index),
                    self.header(None, true),
                    Some(Wait::Marker(marker)),
                    None,
                    None,
                );
            }
            return;
        }
        self.arrive(to);
        self.finish_one(Ends::Elsewhere);
    }
}

/// A stage's completion that waits for a marker and for a host completion.
struct MarkerAndHost<L: DeviceQueue + ?Sized> {
    lanes: Arc<LanePool<L>>,
    marker: Marker,
    marker_reached: bool,
    host: Arc<HostBack>,
    host_ready: bool,
}

impl<L: DeviceQueue + ?Sized + 'static> Ready for MarkerAndHost<L> {
    fn is_ready(&mut self) -> bool {
        if !self.marker_reached {
            self.marker_reached = self.lanes.reached(self.marker);
        }
        if !self.host_ready {
            self.host_ready = Wake::is_ready(&*self.host);
        }
        self.marker_reached && self.host_ready
    }
}

/// A stage's host completion, held by the pooled frame of its completion and polled through the source's entry (a
/// [`Wake`], so a `Completions` entry holds a clone of the frame's `Arc` and allocates nothing). One per pooled frame.
///
/// The entry only polls it: when a kill ends the entry (dropping its clone) before the host work is ready, the `Ready`
/// is still here for the frame's `do_finally` to take and wait for again (`hold_host_work`). Ready, it is dropped and the
/// slot is empty, which polls as ready.
///
/// The slot is plain state: the polling thread is the only one to touch it from the registration until the frame is
/// emitted (or the entry ended), and the thread that runs the frame afterwards is ordered after it by the queue the
/// frame goes out through.
struct HostBack(Owned<Option<Box<dyn Ready>>>);

// SAFETY: the slot is touched by one thread at a time, in the hand-over order above; the `Ready` moves between threads
// and is `Send`.
unsafe impl Sync for HostBack {}

impl HostBack {
    fn new() -> Self {
        Self(Owned::new(None))
    }

    /// Before the registration, by the thread that owns the frame.
    fn set(&self, host: Box<dyn Ready>) {
        // SAFETY: the frame is not registered yet: no other thread reaches the slot.
        unsafe { self.0.write(|slot| *slot = Some(host)) }
    }

    /// The host work if it was not found ready (and dropped).
    fn take(&self) -> Option<Box<dyn Ready>> {
        // SAFETY: the entry that polled it is gone, and the frame's hand-over ordered its polls before this.
        unsafe { self.0.write(Option::take) }
    }
}

impl Wake for HostBack {
    fn is_ready(&self) -> bool {
        // SAFETY: only the polling thread reaches the slot while the entry is registered.
        unsafe {
            self.0.write(|slot| match slot {
                None => true,
                Some(ready) => {
                    let done = ready.is_ready();
                    if done {
                        *slot = None;
                    }
                    done
                }
            })
        }
    }
}

/// A stage's completion that waits for a lane's retirement and a host completion.
struct RetiredAndHost {
    cell: Arc<RetireCell>,
    host: Arc<HostBack>,
    host_ready: bool,
}

impl Ready for RetiredAndHost {
    fn is_ready(&mut self) -> bool {
        if !self.host_ready {
            self.host_ready = Wake::is_ready(&*self.host);
        }
        self.host_ready && self.cell.arrived()
    }
}

/// A retried stage's wake-up: any lane of the pool past where it was at the retry, or the backstop's deadline.
///
/// One per stage of a run, made with the run and prepared again by each retry: the completions hold a clone of its
/// `Arc`, so a retry allocates nothing.
struct RetryWake<L: DeviceQueue + ?Sized> {
    lanes: Arc<LanePool<L>>,
    counts: Arc<RetryCounts>,
    backstop: Duration,
    /// Each lane's completed count at the retry, and the deadline. Written by the thread that retries the stage before
    /// it registers the wake; read by the completions' polls until the wake fires. The registration queue hands them
    /// over, and the next retry comes only after the frame the wake was registered with has been emitted.
    seen: Owned<Vec<u64>>,
    deadline: Owned<Instant>,
}

impl<L: DeviceQueue + ?Sized> RetryWake<L> {
    fn new(lanes: Arc<LanePool<L>>, counts: Arc<RetryCounts>, backstop: Duration) -> Self {
        let seen = Vec::with_capacity(lanes.len());
        Self {
            lanes,
            counts,
            backstop,
            seen: Owned::new(seen),
            deadline: Owned::new(Instant::now()),
        }
    }

    /// Notes where the lanes are and when the backstop falls due.
    ///
    /// # Safety
    ///
    /// The previous registration of this wake fired and its frame was emitted (or the wake was never registered), and
    /// this wake is registered after this call.
    unsafe fn prepare(&self) {
        // SAFETY: the caller's contract: no poll reads the wake, and this thread owns it until it registers it.
        unsafe {
            self.seen.write(|seen| {
                seen.clear();
                seen.extend(
                    (0..self.lanes.len()).map(|i| self.lanes.lane(LaneId(i as u16)).completed()),
                );
            });
            self.deadline.set(Instant::now() + self.backstop);
        }
    }
}

impl<L: DeviceQueue + ?Sized + 'static> Wake for RetryWake<L> {
    fn is_ready(&self) -> bool {
        // SAFETY: `prepare` wrote these before the registration, which handed them to the polling thread; only that
        // thread reads them until the wake fires, and nothing prepares it again before then.
        let progressed = unsafe {
            self.seen.read(|seen| {
                seen.iter()
                    .enumerate()
                    .any(|(i, &v)| self.lanes.lane(LaneId(i as u16)).completed() > v)
            })
        };
        if progressed {
            self.counts.progress.fetch_add(1, Ordering::Relaxed);
            return true;
        }
        // SAFETY: as above.
        if Instant::now() >= unsafe { self.deadline.get() } {
            self.counts.backstops.fetch_add(1, Ordering::Relaxed);
            return true;
        }
        false
    }
}

/// What a frame of a graph does.
#[derive(Clone, Copy, Debug)]
enum Kind {
    /// In the pool.
    Idle,
    /// Runs the stage in `execute_step`, hands on to its successors when it ends.
    Stage(StageId),
    /// The completion of this stage's work: its completion-edge successors arrive (a stage with none only holds the
    /// quantum live until its host completion is ready). One a kill ended hands its count to a `DeviceWork` frame
    /// while the stage's marker is not reached.
    Completions(StageId),
    /// The device work of a stage whose completion a kill ended was reached, or the latest marker of a lane a killed
    /// quantum used (`hold_killed_work`): drops the live count it held.
    DeviceWork,
    /// The host completion of a stage whose completion a kill ended is ready: holds the quantum for the stage's marker
    /// if that is not reached, else drops the live count it held.
    HostWork(StageId),
    /// One marker of an external completion edge (the slot's index) was reached; the last arrives at the stage.
    External(usize),
    /// A retried stage runs again (its live count is the arrival's).
    Retry(StageId),
    /// One lane's marker of the retirement boundary was reached; the last retires the quantum.
    Boundary,
    /// The quantum's end when its home lane refused the retirement of the hooks' work, or cannot arm one: hands it and its
    /// outcome to `retire`.
    Retire,
    /// The home lane's retirement arrived: settles its status, then retires the quantum.
    Retired,
    /// A live count a given-up frame held: drops it.
    Release,
}

impl Kind {
    /// Whether a frame of this kind holds one of its run's live counts.
    fn counted(self) -> bool {
        !matches!(
            self,
            Self::Idle | Self::Boundary | Self::Retire | Self::Retired | Self::Release
        )
    }
}

/// A frame's claim on its run, and on the quantum's live count when the frame holds one.
///
/// Every normal end takes the run out first ([`take`](Self::take)), and then drops the count itself. A frame that is
/// dropped while it still holds a count (a source gave it up, the lattice that held it closed) cannot drop the count
/// where it is: the drop fails the quantum and hands the count to a [`StageWork::Release`], whose frame drops it.
struct Live<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> {
    run: Option<Arc<Run<Q, L>>>,
    counted: bool,
}

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> Default for Live<Q, L> {
    fn default() -> Self {
        Self {
            run: None,
            counted: false,
        }
    }
}

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> Live<Q, L> {
    fn new(run: Arc<Run<Q, L>>, counted: bool) -> Self {
        Self {
            run: Some(run),
            counted,
        }
    }

    fn run(&self) -> Option<&Arc<Run<Q, L>>> {
        self.run.as_ref()
    }

    /// The run, with the count (if any) now the caller's to drop.
    fn take(&mut self) -> Option<Arc<Run<Q, L>>> {
        self.counted = false;
        self.run.take()
    }
}

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> Drop for Live<Q, L> {
    fn drop(&mut self) {
        if self.counted
            && let Some(run) = self.run.take()
        {
            run.give_up();
        }
    }
}

/// What a frame waits for before it ends, when it waits.
#[derive(Clone)]
enum Wait {
    /// A marker is reached.
    Marker(Marker),
    /// A lane's retirement arrived.
    Retired(Arc<RetireCell>),
    /// A retried stage's wake-up.
    Wake(Arc<dyn Wake>),
    /// The frame's own host completion is ready.
    Host,
    /// A marker is reached and the frame's host completion is ready.
    MarkerHost(Marker),
    /// A lane's retirement arrived and the frame's host completion is ready.
    RetiredHost(Arc<RetireCell>),
    /// Nothing: the next poll emits the frame.
    Now,
}

/// Where a frame of a graph is in its steps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    /// Runs its work, then ends or goes to wait.
    Run,
    /// On its way to the park sink: if the sink hands it back, the wait was refused.
    Parking,
    /// Registered with the completions: whatever dispatches it next ended the wait.
    Parked,
}

/// What a graph's frame is made of: the frame's header, what it does and what it waits for.
struct Work<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> {
    header: FrameHeader,
    live: Live<Q, L>,
    kind: Kind,
    wait: Option<Wait>,
    /// A completion's: the marker of its stage's work.
    holds: Option<Marker>,
    /// A completion's host work.
    host: Option<Box<dyn Ready>>,
}

/// The work items of a graph's lake.
enum StageWork<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> {
    /// A frame to make.
    Frame(Work<Q, L>),
    /// The live count of a frame that was given up, as a plain value: dropping it drops nothing, so a lake that
    /// refuses it cannot loop.
    Release(Arc<Run<Q, L>>),
}

// SAFETY: a work item is a frame's header, plain values and `Send` boxes, and an `Arc` of a run, which the graph's
// threads share. The compiler cannot see it by itself: a run holds its graph's lake, whose items are work items, and
// the check of `Send` for the lake's shard loops through that cycle.
unsafe impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> Send for StageWork<Q, L> {}

/// The one frame type of a graph, pooled: a stage, an arrival, a boundary or a retirement, by its [`Kind`].
type GraphFrame<Q, L> = StepFrame<GraphStep<Q, L>>;
type GraphShard<Q, L> = WorkShard<StageWork<Q, L>, GraphFrame<Q, L>>;

/// The steps of a graph's frame.
struct GraphStep<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> {
    /// Where the frame goes to wait. Holds nothing of the graph.
    park: Arc<dyn FrameSink>,
    live: Live<Q, L>,
    kind: Kind,
    phase: Phase,
    wait: Option<Wait>,
    result: Option<Result<Submitted, StageError>>,
    /// Whether the stage's run took a gate (`StageCx::hold`): its count is then the gate's.
    held: AtomicBool,
    /// A stage's scratch: the markers it ran after, and those of them on other lanes. Their capacity stays with the
    /// frame.
    inputs: Vec<Marker>,
    waits: Vec<Marker>,
    /// A completion's: the marker of its stage's work, which holds the quantum live if a kill ends the completion
    /// before it is reached.
    holds: Option<Marker>,
    /// A completion's: the slot its host completion is kept and polled in.
    host: Arc<HostBack>,
}

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> GraphStep<Q, L> {
    fn new(park: Arc<dyn FrameSink>) -> Self {
        Self {
            park,
            live: Live::default(),
            kind: Kind::Idle,
            phase: Phase::Run,
            wait: None,
            result: None,
            held: AtomicBool::new(false),
            inputs: Vec::new(),
            waits: Vec::new(),
            holds: None,
            host: Arc::new(HostBack::new()),
        }
    }

    /// Makes the stepper serve `work`.
    fn fill(&mut self, work: Work<Q, L>) {
        self.live = work.live;
        self.kind = work.kind;
        self.phase = Phase::Run;
        self.wait = work.wait;
        self.holds = work.holds;
        if let Some(host) = work.host {
            self.host.set(host);
        }
    }

    /// Ends a frame that ran, waited, or was skipped dead: settles its run.
    fn end(&mut self, alive: bool) {
        let Some(run) = self.live.take() else {
            return;
        };
        // A completion a kill ended, and the marker of its stage's work: the quantum is held until it is reached.
        let mut device_work = None;
        // A host completion a kill ended before it was ready, with the marker of its stage's work.
        let mut host_work = None;
        let finish = match self.kind {
            Kind::Stage(stage) => {
                let held = self.held.load(Ordering::Relaxed);
                run.stage_ended(stage, self.result.take(), &self.inputs, alive, held)
            }
            Kind::Completions(stage) => {
                run.completed(stage, alive);
                if !alive {
                    match self.host.take() {
                        Some(host) => host_work = Some((stage, host, self.holds)),
                        None => device_work = self.holds.map(|marker| (stage, marker)),
                    }
                }
                true
            }
            Kind::HostWork(stage) => {
                device_work = self.holds.map(|marker| (stage, marker));
                true
            }
            Kind::DeviceWork => true,
            Kind::External(index) => run.external_reached(index, alive),
            Kind::Retry(stage) => run.retry_woke(stage, alive),
            Kind::Boundary => {
                if run.boundary_left.fetch_sub(1, Ordering::AcqRel) == 1 {
                    run.conclude();
                }
                return;
            }
            Kind::Retire => {
                run.conclude();
                return;
            }
            Kind::Retired => {
                run.settle_boundary();
                run.conclude();
                return;
            }
            Kind::Release => true,
            Kind::Idle => false,
        };
        if let Some((stage, host, holds)) = host_work {
            // The quantum's live count passes to the wait.
            run.hold_host_work(stage, host, holds);
            return;
        }
        if let Some((stage, marker)) = device_work
            && run.hold_device_work(stage, marker, false)
        {
            return;
        }
        if finish {
            run.finish_one(Ends::OwnFrame);
        }
    }

    /// The park sink handed the frame back: its wait could not be registered.
    fn wait_refused(&mut self) {
        let Some(run) = self.live.run().cloned() else {
            return;
        };
        let completions = &run.core.runtime.completions;
        // A marker not reached, or a retirement not arrived, means the device may still use what the frame holds: the
        // frame's claim on the quantum is leaked, never dropped, and counted, as a source leaks one it ends.
        let unreached = match &self.wait {
            Some(Wait::Marker(marker)) => !completions.reached(*marker),
            Some(Wait::Retired(cell)) => !cell.arrived(),
            _ => false,
        };
        self.phase = Phase::Run;
        if unreached {
            completions
                .leaked_unreached()
                .fetch_add(1, Ordering::Relaxed);
            mem::forget(mem::take(&mut self.live));
            return;
        }
        run.fail_device("the completions source no longer takes frames".into());
        drop(run);
        self.end(false);
    }
}

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> Stepper for GraphStep<Q, L> {
    type Terminal = ();

    fn execute_step(&mut self) -> Result<(), FrameError> {
        if self.phase == Phase::Run
            && let (Kind::Stage(stage), Some(run)) = (self.kind, self.live.run())
        {
            self.result = run.run_stage(stage, &mut self.inputs, &mut self.waits, &self.held);
        }
        Ok(())
    }

    fn next_step(&mut self, header: &FrameHeader) -> NextStep<Self> {
        if self.phase == Phase::Run && self.wait.is_some() {
            self.phase = Phase::Parking;
            return NextStep::Advance {
                routing_hash: header.routing_hash(),
                placement: None,
            };
        }
        self.end(true);
        NextStep::Finish(())
    }

    fn sink(&self) -> Arc<dyn FrameSink> {
        self.park.clone()
    }

    fn abandoned(&mut self, alive: bool) {
        if self.phase == Phase::Parking {
            self.wait_refused();
        } else {
            self.end(alive);
        }
    }

    fn failed(&mut self, error: FrameError) {
        let Kind::Stage(stage) = self.kind else {
            return self.end(true);
        };
        let Some(run) = self.live.take() else {
            return;
        };
        let held = self.held.load(Ordering::Relaxed);
        if run.stage_errored(stage, error, held) {
            run.finish_one(Ends::OwnFrame);
        }
    }

    fn reset(&mut self, header: &mut FrameHeader) {
        // Ordered, with no kill switch, the default policy and no origin: what the next work's header replaces, and
        // what an ordered frame refilled from an unordered one needs to stay ordered.
        *header = FrameHeader::new(0);
        self.live = Live::default();
        self.kind = Kind::Idle;
        self.phase = Phase::Run;
        self.wait = None;
        self.result = None;
        self.holds = None;
        drop(self.host.take());
        self.held.store(false, Ordering::Relaxed);
    }
}

/// The sink a waiting frame goes to: registers its wait with the graph's completions, or hands it back untouched.
/// Holds nothing, so the pooled frames that point at it keep nothing of the graph alive.
struct Park<Q, L: ?Sized>(PhantomData<fn(&Q, &L)>);

impl<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static> FrameSink for Park<Q, L> {
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        let mut frame = match frame.downcast::<GraphFrame<Q, L>>() {
            Ok(frame) => frame,
            Err(frame) => return Err(frame),
        };
        let step = frame.stepper_mut();
        let (Some(run), Some(wait)) = (step.live.run(), step.wait.clone()) else {
            return Err(frame.into_box());
        };
        let completions = run.core.runtime.completions.clone();
        let lanes = matches!(wait, Wait::MarkerHost(_)).then(|| run.core.runtime.lanes.clone());
        let host = step.host.clone();
        step.phase = Phase::Parked;
        let outcome = match wait {
            Wait::Marker(marker) => completions
                .after_marker(marker, frame.into_box())
                .map_err(|refused| refused.into_inner().1),
            Wait::Retired(cell) => completions
                .after_retired(cell, frame.into_box())
                .map_err(|refused| refused.into_inner().1),
            Wait::Wake(wake) => completions
                .after_wake(wake, frame.into_box())
                .map_err(|refused| refused.into_inner().1),
            Wait::Host => completions
                .after_wake(host, frame.into_box())
                .map_err(|refused| refused.into_inner().1),
            Wait::MarkerHost(marker) => completions
                .after(
                    Box::new(MarkerAndHost {
                        lanes: lanes.expect("a marker and host wait took the lanes"),
                        marker,
                        marker_reached: false,
                        host,
                        host_ready: false,
                    }),
                    frame.into_box(),
                )
                .map_err(|refused| refused.into_inner().1),
            Wait::RetiredHost(cell) => completions
                .after(
                    Box::new(RetiredAndHost {
                        cell,
                        host,
                        host_ready: false,
                    }),
                    frame.into_box(),
                )
                .map_err(|refused| refused.into_inner().1),
            Wait::Now => completions
                .at(completions.now(), frame.into_box())
                .map(drop)
                .map_err(|refused| refused.into_inner()),
        };
        outcome.map_err(|refused| {
            match refused.downcast::<GraphFrame<Q, L>>() {
                Ok(mut frame) => {
                    frame.stepper_mut().phase = Phase::Parking;
                    frame.into_box()
                }
                Err(other) => other,
            }
        })
    }
}

/// Makes the frames of a graph's work items, for one lane of the lake.
fn frame_factory<Q: Send + Sync + 'static, L: DeviceQueue + ?Sized + 'static>(
    recycler: Recycler<GraphFrame<Q, L>>,
) -> FrameFactory<StageWork<Q, L>, GraphFrame<Q, L>> {
    let park: Arc<dyn FrameSink> = Arc::new(Park::<Q, L>(PhantomData));
    FrameFactory::without_origin(
        move |_, work| match work {
            StageWork::Frame(mut work) => {
                let header = mem::replace(&mut work.header, FrameHeader::new(0));
                let mut step = GraphStep::new(park.clone());
                step.fill(work);
                StepFrame::new(header, step, recycler.clone())
            }
            StageWork::Release(run) => {
                let header = run.header(None, false);
                let mut step = GraphStep::new(park.clone());
                step.live = Live::new(run, false);
                step.kind = Kind::Release;
                StepFrame::new(header, step, recycler.clone())
            }
        },
        |work, frame: &mut TypedFrame<GraphFrame<Q, L>>| match work {
            StageWork::Frame(mut work) => {
                *frame.header_mut() = mem::replace(&mut work.header, FrameHeader::new(0));
                frame.stepper_mut().fill(work);
            }
            StageWork::Release(run) => {
                *frame.header_mut() = run.header(None, false);
                let step = frame.stepper_mut();
                step.live = Live::new(run, false);
                step.kind = Kind::Release;
            }
        },
    )
}

/// The pieces a run's phases are handed over by, under every interleaving the memory model allows: the first cause,
/// the final arrival that reads what the other predecessors wrote, and the lane table. (The run itself is not modelled:
/// its queues, `Arc`s and the completions use `std`'s atomics.)
#[cfg(all(loom, test))]
mod loom_tests {
    use super::*;
    use crate::QueueId;
    use loom::sync::Arc;
    use loom::thread;

    #[test]
    fn loom_the_first_cause_stands_whoever_races() {
        loom::model(|| {
            let cause = Arc::new(FirstCause::<u32>::new());
            let other = {
                let cause = cause.clone();
                thread::spawn(move || cause.claim(1))
            };
            let mine = cause.claim(2);
            let theirs = other.join().unwrap();
            assert_ne!(mine, theirs, "exactly one claim wins");
            // SAFETY: both claimants joined.
            let taken = unsafe { cause.take() };
            assert_eq!(taken, Some(if mine { 2 } else { 1 }));
        });
    }

    // A stage held at its gate: the gating thread writes what the stage will read and takes the gate (the gate state); a
    // releaser that spends the gate (however the gate reached it) sees the write, and a second party racing for the same
    // gate (a fail against a release) loses. The stage is published at most once, and exactly once when the gate was
    // taken before both looked.
    #[test]
    fn loom_a_held_stage_is_published_once_and_the_releaser_sees_what_the_gating_thread_wrote() {
        loom::model(|| {
            let stage = Arc::new(StageRun::new());
            let data = Arc::new(Owned::new(0u32));
            let published = Arc::new(crate::sync::AtomicUsize::new(0));
            let spend = |stage: Arc<StageRun>,
                         data: Arc<Owned<u32>>,
                         published: Arc<crate::sync::AtomicUsize>| {
                move || {
                    if stage.spend_gate(GATE_RELEASED) == Spend::Now {
                        // SAFETY: the swap made this the only party past the gate, after the write.
                        assert_eq!(unsafe { data.read(|d| *d) }, 7);
                        published.fetch_add(1, Ordering::AcqRel);
                    }
                }
            };
            let release = thread::spawn(spend(stage.clone(), data.clone(), published.clone()));
            let fail = thread::spawn(spend(stage.clone(), data.clone(), published.clone()));
            // SAFETY: no one reads the cell before the flag is set.
            unsafe { data.write(|d| *d = 7) };
            stage.gate.store(GATE_HELD, Ordering::Release);
            release.join().unwrap();
            fail.join().unwrap();
            assert!(
                published.load(Ordering::Acquire) <= 1,
                "published at most once"
            );
        });
    }

    // A gate taken in `run`: the end of the run and the spender of the gate each arrive once, in either order, and the
    // second to arrive publishes the stage (or drops its count), seeing what the first wrote before it. Exactly one of
    // them acts, so the stage is published exactly once, never beside its running `run`.
    #[test]
    fn loom_the_second_of_a_runs_end_and_its_gates_release_publishes_the_stage_and_sees_both_writes()
     {
        loom::model(|| {
            let stage = Arc::new(StageRun::new());
            let by_run = Arc::new(Owned::new(0u32));
            let by_releaser = Arc::new(Owned::new(0u32));
            stage.gate.store(GATE_RUNNING, Ordering::Relaxed);
            let releaser = {
                let (stage, by_run, by_releaser) =
                    (stage.clone(), by_run.clone(), by_releaser.clone());
                thread::spawn(move || {
                    // SAFETY: only this thread writes the cell, and the other reads it after the exchange orders it.
                    unsafe { by_releaser.write(|d| *d = 8) };
                    match stage.spend_gate(GATE_RELEASED) {
                        Spend::Now => {
                            // SAFETY: the exchange that found the stage parked follows the run's writes.
                            assert_eq!(unsafe { by_run.read(|d| *d) }, 7);
                            true
                        }
                        Spend::AtRunEnd => false,
                        Spend::Nothing => panic!("the gate was out"),
                    }
                })
            };
            // SAFETY: only this thread writes the cell, and the other reads it after the exchange orders it.
            unsafe { by_run.write(|d| *d = 7) };
            let ended = match stage.run_ended_with_gate() {
                RunEnd::Released => {
                    // SAFETY: the exchange that found the gate released follows the releaser's write.
                    assert_eq!(unsafe { by_releaser.read(|d| *d) }, 8);
                    true
                }
                RunEnd::Parked => false,
                other => panic!("a release left {other:?}"),
            };
            let released = releaser.join().unwrap();
            assert_ne!(ended, released, "exactly one of them publishes");
            assert_eq!(stage.gate.load(Ordering::Acquire), GATE_IDLE);
        });
    }

    // The same for a gate that fails, through the code `fail_gate` runs (`fail_gate_of`): the failer notes the cause
    // before it spends the gate, and the party that acts drops the stage's count, once. The end of the run that finds the
    // gate failed sees the cause claimed, whenever it sees `GATE_FAILED`.
    #[test]
    fn loom_the_second_of_a_runs_end_and_its_gates_failure_drops_the_count_once_and_sees_the_cause()
    {
        loom::model(|| {
            let stage = Arc::new(StageRun::new());
            let cause = Arc::new(FirstCause::<QuantumOutcome>::new());
            let stopped = Arc::new(std::sync::atomic::AtomicBool::new(false));
            let drops = Arc::new(crate::sync::AtomicUsize::new(0));
            stage.gate.store(GATE_RUNNING, Ordering::Relaxed);
            let failer = {
                let (stage, cause, stopped, drops) =
                    (stage.clone(), cause.clone(), stopped.clone(), drops.clone());
                thread::spawn(move || {
                    let error = StageError::Corrupt("the artifact would not read".into());
                    if fail_gate_of(&cause, &stopped, &stage, StageId(0), error, false)
                        == Spend::Now
                    {
                        drops.fetch_add(1, Ordering::AcqRel);
                    }
                })
            };
            if stage.run_ended_with_gate() == RunEnd::Failed {
                assert!(cause.is_claimed(), "the run's end sees the cause");
                assert!(
                    stopped.load(std::sync::atomic::Ordering::Acquire),
                    "and that the quantum stopped"
                );
                drops.fetch_add(1, Ordering::AcqRel);
            }
            failer.join().unwrap();
            assert_eq!(
                drops.load(Ordering::Acquire),
                1,
                "the count is dropped once"
            );
        });
    }

    // The in-run gate is stored with Relaxed, and the gate then reaches the spender by a hand-over of the stage's own
    // (here a flag stored with Release and loaded with Acquire, as a lock or a channel would): the spender sees the gate
    // out, so exactly one of the run's end and the spender acts.
    #[test]
    fn loom_a_gate_stored_in_run_and_handed_to_another_thread_is_spent_by_exactly_one_party() {
        loom::model(|| {
            let stage = Arc::new(StageRun::new());
            let handed = Arc::new(crate::sync::AtomicBool::new(false));
            let spender = {
                let (stage, handed) = (stage.clone(), handed.clone());
                thread::spawn(move || {
                    while !handed.load(Ordering::Acquire) {
                        thread::yield_now();
                    }
                    stage.spend_gate(GATE_RELEASED)
                })
            };
            // What `hold_gate_in_run` stores, then the hand-over.
            stage.gate.store(GATE_RUNNING, Ordering::Relaxed);
            handed.store(true, Ordering::Release);
            let ended = stage.run_ended_with_gate();
            let spent = spender.join().unwrap();
            match (ended, spent) {
                (RunEnd::Parked, Spend::Now) | (RunEnd::Released, Spend::AtRunEnd) => {}
                other => panic!("a gate out in run was spent twice or not at all: {other:?}"),
            }
        });
    }

    // A gate that is spent twice (a release and a fail both reach the stage) acts once, whichever of the run's end and
    // the two spenders comes first.
    #[test]
    fn loom_a_gate_spent_twice_while_its_run_ends_acts_once() {
        loom::model(|| {
            let stage = Arc::new(StageRun::new());
            let acts = Arc::new(crate::sync::AtomicUsize::new(0));
            stage.gate.store(GATE_RUNNING, Ordering::Relaxed);
            let spenders: Vec<_> = [GATE_RELEASED, GATE_FAILED]
                .into_iter()
                .map(|to| {
                    let (stage, acts) = (stage.clone(), acts.clone());
                    thread::spawn(move || {
                        if stage.spend_gate(to) == Spend::Now {
                            acts.fetch_add(1, Ordering::AcqRel);
                        }
                    })
                })
                .collect();
            if matches!(
                stage.run_ended_with_gate(),
                RunEnd::Released | RunEnd::Failed
            ) {
                acts.fetch_add(1, Ordering::AcqRel);
            }
            for spender in spenders {
                spender.join().unwrap();
            }
            assert_eq!(acts.load(Ordering::Acquire), 1, "a gate acts once");
        });
    }

    // A join with two predecessors: each writes its output, then arrives. The arrival that finds it was the last
    // reads both outputs, whichever thread it is on.
    #[test]
    fn loom_the_last_arrival_sees_every_predecessors_markers() {
        loom::model(|| {
            let stages: Arc<[StageRun; 3]> =
                Arc::new([StageRun::new(), StageRun::new(), StageRun::new()]);
            stages[2].pending.store(2, Ordering::Relaxed);
            let queue = QueueId::next();
            let arrive = move |stages: &[StageRun; 3], which: usize| -> bool {
                // SAFETY: this thread owns predecessor `which`'s output until it arrives.
                unsafe {
                    stages[which]
                        .out
                        .write(|out| out.push(Marker::new(queue, LaneId(which as u16), 1)))
                };
                if !stages[2].arrive() {
                    return false;
                }
                for predecessor in &stages[..2] {
                    // SAFETY: the last arrival follows both predecessors' writes.
                    let seen = unsafe { predecessor.out.read(Vec::len) };
                    assert_eq!(seen, 1, "the last arrival sees every output");
                }
                true
            };
            let other = {
                let stages = stages.clone();
                thread::spawn(move || arrive(&stages, 1))
            };
            let mine = arrive(&stages, 0);
            let theirs = other.join().unwrap();
            assert_ne!(mine, theirs, "exactly one arrival is the last");
        });
    }

    // A reader that sees a lane in the table sees at least the value recorded before the bit; the latest of two
    // recorders stands.
    #[test]
    fn loom_a_reader_that_sees_a_lane_sees_its_value() {
        loom::model(|| {
            let table = Arc::new(LaneTable::new(2));
            let recorders: Vec<_> = [5u64, 7]
                .into_iter()
                .map(|value| {
                    let table = table.clone();
                    thread::spawn(move || table.record(1, value))
                })
                .collect();
            let used = table.used();
            if used & 0b10 != 0 {
                assert!(table.value(1) >= 5, "a lane in the table has its value");
            }
            for recorder in recorders {
                recorder.join().unwrap();
            }
            assert_eq!(table.used(), 0b10);
            assert_eq!(table.value(1), 7);
            table.clear();
            assert_eq!((table.used(), table.value(1)), (0, 0));
        });
    }
}

/// The port of the upstream `StageGraphTest`, `StageGraphHostStageTest` and
/// `CrossGraphEdgesTest` (the parts that apply: CUDA capture, transfer lanes, workspaces and graph
/// recycling have no counterpart here). Frames are run by hand, the way an executor runs them, from
/// the stage sink and the completions.
#[cfg(all(test, not(loom)))]
mod tests {
    use std::sync::atomic::{AtomicBool, AtomicI32, AtomicU32, AtomicU64};
    use std::sync::{Barrier, Mutex, MutexGuard, OnceLock, PoisonError};

    use euhedral_core::generics::{AbstractExecutor, LatticeSource};
    use euhedral_core::impls::DefaultExecutor;
    use euhedral_core::ingest::{IngestSink, QueueIngestSink};
    use euhedral_hardware_utils::affinity::AffinityCapability;
    use euhedral_hardware_utils::topology::CpuInfo;

    use super::*;
    use crate::{ControlError, DeviceQueue, LaneControl, QueueId};

    fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
        mutex.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// A lane whose work completes when the test says so. With `controlled`, it also takes a retirement and a wait on
    /// another lane's marker, as a driver's stream does; the retirement arrives at [`finish`](Self::finish).
    #[derive(Debug)]
    struct HandLane {
        id: QueueId,
        submitted: AtomicU64,
        completed: AtomicU64,
        controlled: bool,
        /// The markers other lanes awaited on this one, in order.
        awaits: Mutex<Vec<Marker>>,
        /// The retirements armed and not yet arrived.
        cells: Mutex<Vec<Arc<RetireCell>>>,
        armed: AtomicU32,
        /// The status the next arrivals carry.
        status: AtomicI32,
        /// Refuses the next arming (`Busy`).
        refuse: AtomicBool,
    }

    impl Default for HandLane {
        fn default() -> Self {
            Self::with(false)
        }
    }

    struct DropCount(Arc<AtomicUsize>);

    impl Frame for DropCount {}

    impl Drop for DropCount {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::AcqRel);
        }
    }

    #[test]
    fn a_refused_retirement_frame_is_leaked_only_while_its_cell_has_not_arrived() {
        let (completions, _lane_pool) = {
            let lane = Arc::new(HandLane::default());
            let pool = Arc::new(LanePool::new(vec![lane as Arc<dyn DeviceQueue>]));
            (Completions::new(&pool), pool)
        };
        let leaks = completions.leaked_unreached();
        completions.complete();
        let drops = Arc::new(AtomicUsize::new(0));
        let frame = || FrameBox::new(FrameHeader::new(1), DropCount(drops.clone()));

        let arrived = Arc::new(RetireCell::new());
        arrived.arrive(0);
        keep_refused_cell(&completions, completions.after_retired(arrived, frame()));
        assert_eq!(
            drops.load(Ordering::Acquire),
            1,
            "an arrived cell's frame is dropped"
        );
        assert_eq!(leaks.load(Ordering::Acquire), 0, "and not counted");

        let waiting = Arc::new(RetireCell::new());
        keep_refused_cell(&completions, completions.after_retired(waiting, frame()));
        assert_eq!(
            drops.load(Ordering::Acquire),
            1,
            "a cell not arrived keeps its frame"
        );
        assert_eq!(leaks.load(Ordering::Acquire), 1, "and counts it");
    }

    #[test]
    fn a_refused_marker_frame_is_leaked_only_while_its_marker_is_unreached() {
        let lane = Arc::new(HandLane::default());
        let pool = Arc::new(LanePool::new(vec![lane.clone() as Arc<dyn DeviceQueue>]));
        let completions = Completions::new(&pool);
        let leaks = completions.leaked_unreached();
        completions.complete();
        lane.completed.store(1, Ordering::Release);
        let drops = Arc::new(AtomicUsize::new(0));
        let frame = || FrameBox::new(FrameHeader::new(1), DropCount(drops.clone()));

        let reached = Marker::new(lane.id, LaneId(0), 1);
        keep_refused_marker(&completions, completions.after_marker(reached, frame()));
        assert_eq!(
            drops.load(Ordering::Acquire),
            1,
            "a reached marker's frame is dropped"
        );
        assert_eq!(leaks.load(Ordering::Acquire), 0, "and not counted");

        let unreached = Marker::new(lane.id, LaneId(0), 9);
        keep_refused_marker(&completions, completions.after_marker(unreached, frame()));
        assert_eq!(
            drops.load(Ordering::Acquire),
            1,
            "an unreached marker's frame is kept"
        );
        assert_eq!(leaks.load(Ordering::Acquire), 1, "and counted");
    }

    impl HandLane {
        fn with(controlled: bool) -> Self {
            Self {
                id: QueueId::next(),
                submitted: AtomicU64::new(0),
                completed: AtomicU64::new(0),
                controlled,
                awaits: Mutex::default(),
                cells: Mutex::default(),
                armed: AtomicU32::new(0),
                status: AtomicI32::new(0),
                refuse: AtomicBool::new(false),
            }
        }

        fn submit(&self) -> u64 {
            self.submitted.fetch_add(1, Ordering::AcqRel) + 1
        }

        /// Completes what was submitted, and tells every retirement armed so far.
        fn finish(&self) {
            self.completed
                .store(self.submitted.load(Ordering::Acquire), Ordering::Release);
            let status = self.status.load(Ordering::Acquire);
            for cell in lock(&self.cells).drain(..) {
                cell.arrive(status);
            }
        }

        fn armed(&self) -> u32 {
            self.armed.load(Ordering::Acquire)
        }

        /// Completes the work up to marker `value` only (no retirement is told: for a query-only lane).
        fn reach(&self, value: u64) {
            self.completed.store(value, Ordering::Release);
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
            self.controlled.then_some(self as &dyn LaneControl)
        }
    }

    impl LaneControl for HandLane {
        fn await_marker(&self, marker: Marker) -> Result<(), ControlError> {
            lock(&self.awaits).push(marker);
            Ok(())
        }

        fn notify_retired(&self, cell: &Arc<RetireCell>) -> Result<(), ControlError> {
            if self.refuse.swap(false, Ordering::AcqRel) {
                return Err(ControlError::Busy);
            }
            self.armed.fetch_add(1, Ordering::AcqRel);
            lock(&self.cells).push(cell.clone());
            Ok(())
        }

        fn confirm_retired(&self, status: i32) -> Option<ControlError> {
            (status != 0).then(|| ControlError::Failed(format!("device status {status}")))
        }
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    enum Event {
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
    type RanWith = (Option<u16>, Vec<(u16, u64)>);

    #[derive(Clone, Default)]
    struct Token(Arc<AtomicBool>);

    impl Ready for Token {
        fn is_ready(&mut self) -> bool {
            self.0.load(Ordering::Acquire)
        }
    }

    #[derive(Clone)]
    enum Act {
        Submit,
        Cpu,
        Fail,
        Panic,
        Host(Token),
        /// Answers `Retry` while the count is above 0 (counting down), then submits.
        Retry(Arc<AtomicU32>),
    }

    /// What a probe does at its gate.
    #[derive(Clone)]
    enum GateAct {
        Pass,
        /// Holds the stage: the gate goes to the list, for the test to release.
        Hold(Arc<Mutex<Vec<Gate>>>),
        /// Panics.
        Panic,
        /// Answers `false` without taking a gate.
        HoldNothing,
        /// Takes a gate and drops it unreleased.
        DropIt,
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
            match &self.act {
                Act::Submit | Act::Retry(_) => Ok(Submitted {
                    marker,
                    completion: None,
                }),
                Act::Cpu => Ok(Submitted::done()),
                Act::Fail => Err(StageError::Corrupt("a bad packet".into())),
                Act::Panic => panic!("the stage broke"),
                Act::Host(token) => Ok(Submitted {
                    marker,
                    completion: Some(Box::new(token.clone())),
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
            }
        }

        fn abandoned(&self, q: &u64, _home: Option<&dyn DeviceQueue>) {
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

    /// A receiver that never asks for frames: the harness pulls them.
    struct Unattended;

    impl euhedral_core::generics::LatticeTerminal for Unattended {
        fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
    }

    impl euhedral_core::generics::LatticeReceiver for Unattended {
        fn push(&self, frame: FrameBox) {
            run_frame(frame);
        }

        fn on_complete(&self) {}

        fn on_error(&self, _: euhedral_core::frames::Failure) {}
    }

    /// The stage sink of the harness: a queue its tests pull from.
    struct QueueStages(Arc<QueueIngestSink>);

    impl FrameSink for QueueStages {
        fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
            self.0.offer(frame)
        }
    }

    struct Harness {
        runtime: GraphRuntime,
        /// Where the runtime's stage frames queue.
        sink: Arc<QueueIngestSink>,
        hands: Vec<Arc<HandLane>>,
        log: Log,
        /// The id hashes and orderedness of the stage frames run, in order.
        headers: Mutex<Vec<(u64, bool)>>,
    }

    impl Harness {
        fn new(lanes: usize) -> Self {
            Self::with_backstop(lanes, DEFAULT_RETRY_BACKSTOP)
        }

        /// A harness with `Placement::Fixed`: every stage takes `allowed[lane_of(stage) % allowed.len()]`, whatever lane it
        /// continues.
        fn fixed(lanes: usize, lane_of: fn(usize) -> usize) -> Self {
            Self::build_with(
                lanes,
                DEFAULT_RETRY_BACKSTOP,
                crate::Placement::Fixed(lane_of),
                false,
            )
        }

        fn with_backstop(lanes: usize, retry_backstop: Duration) -> Self {
            Self::build_with(lanes, retry_backstop, crate::Placement::Random, false)
        }

        /// A harness whose lanes take retirements and waits (a lane of a driver's stream), with `lane_of` placement.
        fn controlled(lanes: usize, lane_of: fn(usize) -> usize) -> Self {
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
                        .map(|h| h.clone() as Arc<dyn DeviceQueue>)
                        .collect(),
                )
                .with_placement(placement),
            );
            let stages = Arc::new(QueueIngestSink::new());
            // A queue ingest sink hands out frames only once something is attached; this one asks
            // for nothing.
            stages.delegate().add_downstream(Arc::new(Unattended));
            Self {
                runtime: GraphRuntime {
                    stages: Arc::new(QueueStages(stages.clone())),
                    completions: Completions::new(&pool),
                    lanes: pool,
                    retries: Arc::default(),
                    retry_backstop,
                },
                sink: stages,
                hands,
                log: Arc::default(),
                headers: Mutex::default(),
            }
        }

        /// A graph of `stages` (name, ordered, lanes, act) and `edges`.
        fn graph(
            &self,
            stages: &[(Option<u64>, &[u16], Act)],
            edges: &[(usize, usize, EdgeKind)],
        ) -> Arc<StageGraph<u64>> {
            self.gated_graph(stages, edges, &[])
        }

        /// As `graph`, stage `i` passing its gate as `gates[i]` (`Pass` past the end).
        fn gated_graph(
            &self,
            stages: &[(Option<u64>, &[u16], Act)],
            edges: &[(usize, usize, EdgeKind)],
            gates: &[GateAct],
        ) -> Arc<StageGraph<u64>> {
            let mut spec = StageGraphSpec::new();
            let mut impls: Vec<Arc<dyn Stage<u64>>> = Vec::new();
            for (i, (ordered, lanes, act)) in stages.iter().enumerate() {
                spec.stage(StageSpec {
                    name: "probe",
                    ordered: *ordered,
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
            StageGraph::new(spec, impls, self.runtime.clone(), move |q, outcome| {
                lock(&log).push(Event::Retired { q, outcome });
            })
            .unwrap()
        }

        /// As `gated_graph`, with `retire` after the log entry of each retired quantum.
        fn graph_with_retire(
            &self,
            stages: &[(Option<u64>, &[u16], Act)],
            edges: &[(usize, usize, EdgeKind)],
            gates: &[GateAct],
            retire: impl Fn(u64) + Send + Sync + 'static,
        ) -> Arc<StageGraph<u64>> {
            let mut spec = StageGraphSpec::new();
            let mut impls: Vec<Arc<dyn Stage<u64>>> = Vec::new();
            for (i, (ordered, lanes, act)) in stages.iter().enumerate() {
                spec.stage(StageSpec {
                    name: "probe",
                    ordered: *ordered,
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
            StageGraph::new(spec, impls, self.runtime.clone(), move |q, outcome| {
                lock(&log).push(Event::Retired { q, outcome });
                retire(q);
            })
            .unwrap()
        }

        /// Runs one frame, as an executor does, from the stage sink or else the completions.
        fn pump_once(&self) -> bool {
            let mut frame = None;
            self.sink
                .delegate()
                .pull(&mut |f| frame = Some(f), &mut |_| false, 1);
            if frame.is_none() {
                self.runtime.completions.reap();
                self.runtime
                    .completions
                    .pull(&mut |f| frame = Some(f), &mut |_| false, 1);
            }
            let Some(frame) = frame else { return false };
            let header = frame.header();
            lock(&self.headers).push((header.id_hash(), header.is_ordered()));
            run_frame(frame);
            true
        }

        fn pump(&self) -> usize {
            let mut ran = 0;
            while self.pump_once() {
                ran += 1;
            }
            ran
        }

        fn finish_lanes(&self) {
            self.hands.iter().for_each(|h| h.finish());
        }

        fn events(&self) -> Vec<Event> {
            lock(&self.log).clone()
        }

        fn ran(&self, q: u64) -> Vec<usize> {
            self.events()
                .into_iter()
                .filter_map(|e| match e {
                    Event::Ran { q: eq, stage, .. } if eq == q => Some(stage),
                    _ => None,
                })
                .collect()
        }

        fn ran_with(&self, q: u64, stage: usize) -> Option<RanWith> {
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

        fn abandoned(&self, q: u64) -> Vec<usize> {
            self.events()
                .into_iter()
                .filter_map(|e| match e {
                    Event::Abandoned { q: eq, stage } if eq == q => Some(stage),
                    _ => None,
                })
                .collect()
        }

        fn retired(&self, q: u64) -> Vec<QuantumOutcome> {
            self.events()
                .into_iter()
                .filter_map(|e| match e {
                    Event::Retired { q: eq, outcome } if eq == q => Some(outcome),
                    _ => None,
                })
                .collect()
        }
    }

    fn run_frame(frame: FrameBox) {
        DefaultExecutor::new().run(frame);
    }

    fn alive() -> Arc<AtomicBool> {
        Arc::new(AtomicBool::new(false))
    }

    use EdgeKind::{Completion, Submission};

    #[test]
    fn the_topology_rejects_cycles_unknown_stages_and_mismatched_stage_counts() {
        let mut spec = StageGraphSpec::new();
        let ids: Vec<StageId> = (0..3)
            .map(|_| {
                spec.stage(StageSpec {
                    name: "s",
                    ordered: None,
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
        let result = StageGraph::<u64>::new(spec, Vec::new(), harness.runtime.clone(), |_, _| {});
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
                (None, &[0], Act::Submit),
                (None, &[0], Act::Submit),
                (None, &[0], Act::Submit),
            ],
            &[(0, 1, Submission), (1, 2, Submission)],
        );
        let _ = graph.start(7, alive(), Vec::new());
        assert_eq!(h.sink.size(), 1, "only the root is published");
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
                (None, both, Act::Submit),
                (None, both, Act::Submit),
                (None, &[1], Act::Submit),
                (None, both, Act::Submit),
                (None, both, Act::Submit),
            ],
            &[
                (0, 1, Submission),
                (1, 3, Submission),
                (3, 4, Submission),
                (0, 2, Submission),
                (2, 4, Submission),
            ],
        );
        let _ = graph.start(1, alive(), Vec::new());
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
        let _ = graph.start(1, alive(), Vec::new());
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
        let stages: Vec<(Option<u64>, &[u16], Act)> = (0..stages)
            .map(|_| (None, allowed.as_slice(), Act::Submit))
            .collect();
        h.graph(&stages, edges)
    }

    /// A graph whose stage `i` may run on the lanes `allowed[i]`.
    fn graph_allowed(
        h: &Harness,
        allowed: &[&[u16]],
        edges: &[(usize, usize, EdgeKind)],
    ) -> Arc<StageGraph<u64>> {
        let stages: Vec<(Option<u64>, &[u16], Act)> = allowed
            .iter()
            .map(|lanes| (None, *lanes, Act::Submit))
            .collect();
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
        let _ = graph.start(1, alive(), Vec::new());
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
        let _ = graph.start(1, alive(), Vec::new());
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
        let _ = graph.start(1, alive(), Vec::new());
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
        let _ = graph.start(1, alive(), Vec::new());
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
                ordered: None,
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
                (Some(0xdec0), &[0], Act::Submit),
                (None, &[1], Act::Submit),
                (None, &[1], Act::Submit),
            ],
            &[(0, 1, Submission), (1, 2, Submission)],
        );
        let _ = graph.start(3, alive(), Vec::new());
        h.pump();
        assert_eq!(
            h.ran_with(3, 1),
            Some((Some(1), vec![(0, 1)])),
            "the compute waits for the parse on the device"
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

    /// StageGraphTest.submissionEdgeReleasesTheSuccessorBeforeTheProducersDeviceWorkRetires and
    /// deviceCompletionEdgeWaitsForTheProducersRetirement
    #[test]
    fn a_completion_edge_waits_for_the_producers_work_and_a_submission_edge_does_not() {
        let h = Harness::new(1);
        let graph = h.graph(
            &[
                (None, &[0], Act::Submit),
                (None, &[], Act::Cpu),
                (None, &[], Act::Cpu),
            ],
            &[(0, 1, Completion), (0, 2, Submission)],
        );
        let _ = graph.start(1, alive(), Vec::new());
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
            "a completed predecessor needs no device wait"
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
                (None, &[], Act::Host(gated.clone())),
                (None, &[], Act::Cpu),
                (None, &[], Act::Host(unconsumed.clone())),
            ],
            &[(0, 1, Completion)],
        );
        let _ = graph.start(1, alive(), Vec::new());
        h.pump();
        assert_eq!(h.ran(1), [0, 2]);
        gated.0.store(true, Ordering::Release);
        h.pump();
        assert_eq!(h.ran(1), [0, 2, 1]);
        assert!(
            h.retired(1).is_empty(),
            "the unconsumed host completion is in the boundary"
        );
        unconsumed.0.store(true, Ordering::Release);
        h.pump();
        assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
    }

    /// StageGraphHostStageTest.aSkippedStageStillJoinsTheDeviceOrderOfItsPredecessors
    #[test]
    fn a_cpu_stage_passes_its_predecessors_device_order_on() {
        let h = Harness::new(2);
        let graph = h.graph(
            &[
                (None, &[0], Act::Submit),
                (None, &[], Act::Cpu),
                (None, &[1], Act::Submit),
            ],
            &[(0, 1, Submission), (1, 2, Submission)],
        );
        let _ = graph.start(1, alive(), Vec::new());
        h.pump();
        assert_eq!(h.ran_with(1, 1), Some((None, vec![(0, 1)])));
        assert_eq!(
            h.ran_with(1, 2),
            Some((Some(1), vec![(0, 1)])),
            "the kernel still waits for the parse"
        );
    }

    /// StageGraphTest.failedSubmissionReleasesNoDescendantAndRetiresSubmittedWorkOnce and
    /// stagesThatNeverSubmittedAreAbandonedInOrderBeforeTheBoundary
    #[test]
    fn a_failure_part_way_releases_no_descendant_and_retires_the_submitted_work_once() {
        let h = Harness::new(1);
        let graph = h.graph(
            &[
                (None, &[0], Act::Submit),
                (None, &[0], Act::Fail),
                (None, &[0], Act::Submit),
                (None, &[0], Act::Submit),
            ],
            &[(0, 1, Submission), (1, 2, Submission), (2, 3, Submission)],
        );
        let _ = graph.start(1, alive(), Vec::new());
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
        let graph = h.graph(
            &[(None, &[], Act::Panic), (None, &[], Act::Cpu)],
            &[(0, 1, Submission)],
        );
        let _ = graph.start(1, alive(), Vec::new());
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
                (None, &[], Act::Cpu),
                (None, &[], Act::Fail),
                (None, &[], Act::Cpu),
                (None, &[], Act::Cpu),
            ],
            &[
                (0, 1, Submission),
                (0, 2, Submission),
                (1, 3, Submission),
                (2, 3, Submission),
            ],
        );
        let _ = graph.start(1, alive(), Vec::new());
        h.pump();
        assert!(!h.ran(1).contains(&3), "the join never runs");
        // The failure stops the quantum: the failed stage, and the other branch, published but not yet run, are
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
                (None, &[0], Act::Submit),
                (None, &[0], Act::Retry(Arc::new(AtomicU32::new(2)))),
                (None, &[0], Act::Submit),
            ],
            &[(0, 1, Submission), (1, 2, Submission)],
        );
        let _ = graph.start(1, alive(), Vec::new());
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
                    (None, &[0], Act::Submit),
                    (None, &[0], Act::Retry(Arc::new(AtomicU32::new(1)))),
                ],
                &[(0, 1, Submission)],
            );
            let _ = graph.start(1, alive(), Vec::new());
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
    fn a_retry_wake_is_prepared_again_by_each_retry_and_fires_once_by_progress_or_by_the_backstop()
    {
        // Progress only: the backstop is an hour away.
        let h = Harness::with_backstop(1, Duration::from_secs(3600));
        let graph = h.graph(
            &[
                (None, &[], Act::Cpu),
                (None, &[], Act::Retry(Arc::new(AtomicU32::new(3)))),
            ],
            &[],
        );
        let _ = graph.start(1, alive(), Vec::new());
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
        assert_eq!(h.runtime.completions.pending(), 0);

        // Backstop only: it is already due, and no lane moves.
        let h = Harness::with_backstop(1, Duration::ZERO);
        let graph = h.graph(&[(None, &[], Act::Retry(Arc::new(AtomicU32::new(3))))], &[]);
        let _ = graph.start(1, alive(), Vec::new());
        h.pump();
        let counts = &h.runtime.retries;
        assert_eq!(
            (counts.retries(), counts.progress(), counts.backstops()),
            (3, 0, 3)
        );
        assert_eq!(h.ran(1), [0, 0, 0, 0]);
        assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
        assert_eq!(h.runtime.completions.pending(), 0);
    }

    #[test]
    fn a_kill_while_a_retry_waits_abandons_the_stage_and_retires_killed() {
        let h = Harness::new(1);
        let graph = h.graph(
            &[
                (None, &[0], Act::Submit),
                (None, &[0], Act::Retry(Arc::new(AtomicU32::new(5)))),
                (None, &[0], Act::Submit),
            ],
            &[(0, 1, Submission), (1, 2, Submission)],
        );
        let kill = alive();
        let _ = graph.start(1, kill.clone(), Vec::new());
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
                (None, &[0], Act::Submit),
                (None, &[0], Act::Submit),
                (None, &[0], Act::Submit),
            ],
            &[(0, 1, Submission), (1, 2, Submission)],
        );
        let kill = alive();
        let _ = graph.start(1, kill.clone(), Vec::new());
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
            &[(None, &[0], Act::Submit), (None, &[0], Act::Submit)],
            &[(0, 1, Submission)],
        );
        let _ = graph.start(1, Arc::new(AtomicBool::new(true)), Vec::new());
        h.pump();
        assert!(h.ran(1).is_empty());
        assert_eq!(h.abandoned(1), [0, 1]);
        assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
    }

    /// StageGraphTest.rejectedStageFailsTheQuantumWithoutTouchingEuhedralsSharedRejection and
    /// rejectedRetirementFrameStillRetiresTheQuantumOnce
    #[test]
    fn a_refused_stage_frame_fails_the_quantum_and_it_still_retires_once() {
        let h = Harness::new(1);
        let graph = h.graph(&[(None, &[], Act::Cpu)], &[]);
        h.sink.complete();
        let _ = graph.start(1, alive(), Vec::new());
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
        assert_eq!(graph.live(), 0);
    }

    /// A quantum started on a sink that already refuses frames concludes, whatever the graph's shape: every stage is
    /// abandoned, it retires once as failed (the refusal is the cause), and `live` returns to 0.
    #[test]
    fn a_quantum_started_on_a_refusing_sink_retires_whatever_the_graphs_shape() {
        type Shape = (
            &'static str,
            Vec<(Option<u64>, Vec<u16>)>,
            Vec<(usize, usize, EdgeKind)>,
        );
        let shapes: Vec<Shape> = vec![
            ("lane root", vec![(None, vec![0])], vec![]),
            (
                "two lane stages",
                vec![(None, vec![0]), (None, vec![0])],
                vec![(0, 1, Submission)],
            ),
            (
                "completion edge",
                vec![(None, vec![0]), (None, vec![0])],
                vec![(0, 1, Completion)],
            ),
            ("ordered root", vec![(Some(7), vec![0])], vec![]),
            ("two roots", vec![(None, vec![0]), (None, vec![])], vec![]),
        ];
        for (name, stages, edges) in shapes {
            let h = Harness::new(1);
            let stages: Vec<(Option<u64>, &[u16], Act)> = stages
                .iter()
                .map(|(o, l)| (*o, l.as_slice(), Act::Submit))
                .collect();
            let graph = h.graph(&stages, &edges);
            h.sink.complete();
            let _ = graph.start(1, alive(), Vec::new());
            h.pump();
            assert_eq!(graph.live(), 0, "{name}");
            assert!(
                matches!(
                    &h.retired(1)[..],
                    [QuantumOutcome::Failed {
                        stage: StageId(0),
                        error: StageError::Fatal(_)
                    }]
                ),
                "{name}: {:?}",
                h.retired(1)
            );
            assert_eq!(h.abandoned(1).len(), stages.len(), "{name}");
        }
    }

    /// On a lane that takes retirements, the abandoned hooks' work is covered by a retirement, so the quantum retires
    /// when the device reaches it (not before), even though the sink refused every stage.
    #[test]
    fn a_quantum_started_on_a_refusing_sink_retires_when_its_hooks_retirement_arrives() {
        let h = Harness::controlled(1, |_| 0);
        let graph = h.graph(&[(None, &[0], Act::Submit)], &[]);
        h.sink.complete();
        let _ = graph.start(1, alive(), Vec::new());
        h.pump();
        assert_eq!(h.hands[0].armed(), 1);
        assert_eq!(graph.live(), 1, "the retirement has not arrived");
        h.finish_lanes();
        h.pump();
        assert_eq!(graph.live(), 0);
        assert!(matches!(
            &h.retired(1)[..],
            [QuantumOutcome::Failed {
                error: StageError::Fatal(_),
                ..
            }]
        ));
    }

    #[test]
    fn ordered_stages_run_on_their_lane_and_the_others_are_unordered() {
        let h = Harness::new(1);
        let graph = h.graph(
            &[(Some(0xec0d), &[], Act::Cpu), (None, &[], Act::Cpu)],
            &[(0, 1, Submission)],
        );
        let _ = graph.start(1, alive(), Vec::new());
        h.pump();
        let headers = lock(&h.headers).clone();
        assert_eq!(headers[0], (0xec0d, true));
        assert!(!headers[1].1, "an unordered stage's frame is stealable");
    }

    /// The order of an ordered stage carries over a completion edge: the arrival runs on the
    /// predecessor's lane.
    #[test]
    fn a_completion_edges_arrival_runs_on_its_predecessors_ordered_lane() {
        let h = Harness::new(1);
        let graph = h.graph(
            &[
                (Some(0x50e1), &[0], Act::Submit),
                (Some(0xdec0), &[], Act::Cpu),
            ],
            &[(0, 1, Completion)],
        );
        let _ = graph.start(1, alive(), Vec::new());
        h.finish_lanes();
        h.pump();
        h.finish_lanes();
        h.pump();
        assert_eq!(
            lock(&h.headers)[..3],
            [(0x50e1, true), (0x50e1, true), (0xdec0, true)]
        );
    }

    /// StageGraphTest.concurrentIncomingEdgesPublishTheJoinExactlyOnce
    #[test]
    #[allow(clippy::disallowed_methods)] // The test's own threads run frames, as lattice workers do.
    fn concurrent_incoming_edges_publish_the_join_exactly_once() {
        let h = Arc::new(Harness::new(4));
        let branches = 32usize;
        let mut stages: Vec<(Option<u64>, &[u16], Act)> = vec![(None, &[], Act::Cpu)];
        let lanes: &[u16] = &[0, 1, 2, 3];
        stages.extend((0..branches).map(|_| (None, lanes, Act::Submit)));
        stages.push((None, lanes, Act::Submit));
        let mut edges = Vec::new();
        for b in 1..=branches {
            edges.push((0, b, Submission));
            edges.push((b, branches + 1, Submission));
        }
        let graph = h.graph(&stages, &edges);
        let pull = Arc::new(Mutex::new(()));
        for round in 0..if cfg!(miri) { 2 } else { 20 } {
            let _ = graph.start(round, alive(), Vec::new());
            let threads: Vec<_> = (0..4)
                .map(|_| {
                    let (h, pull) = (h.clone(), pull.clone());
                    std::thread::spawn(move || {
                        loop {
                            let mut frame = None;
                            {
                                let _one = lock(&pull);
                                h.sink
                                    .delegate()
                                    .pull(&mut |f| frame = Some(f), &mut |_| false, 1);
                            }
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
            &[(None, &[1], Act::Submit), (None, &[0], kind_out)],
            &[(0, 1, Submission)],
        )
    }

    /// CrossGraphEdgesTest.aSecondGraphsFirstAccessorWaitsForTheFirstGraphsLastAccessor and
    /// aGraphCannotRetireBeforeItsExternalArrivals
    #[test]
    fn a_later_quantums_stage_waits_for_the_earlier_quantums_stage_on_the_device() {
        let h = Harness::new(2);
        let graph = crossed(&h, Act::Submit);
        let a = graph.start(1, alive(), Vec::new()).unwrap();
        let edge = ExternalEdge {
            from: a.clone(),
            from_stage: StageId(1),
            to_stage: StageId(0),
            kind: Submission,
        };
        let _ = graph.start(2, alive(), vec![edge]).unwrap();
        assert_eq!(
            h.sink.size(),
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
        let a = graph.start(1, alive(), Vec::new()).unwrap();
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
        let b = graph.start(2, alive(), vec![edge]).unwrap();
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
        let earlier = h.graph(&[(None, &[], Act::Cpu)], &[]);
        let later = h.graph(&[(None, &[1], Act::Submit)], &[]);
        let a = earlier.start(1, alive(), Vec::new()).unwrap();
        let edge = ExternalEdge {
            from: a,
            from_stage: StageId(0),
            to_stage: StageId(0),
            kind: Submission,
        };
        let _ = later.start(2, alive(), vec![edge]).unwrap();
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
        let earlier = h.graph(&[(None, &[0], Act::Submit)], &[]);
        let later = h.graph(&[(None, &[1], Act::Submit)], &[]);
        let a = earlier.start(1, alive(), Vec::new()).unwrap();
        let edge = ExternalEdge {
            from: a,
            from_stage: StageId(0),
            to_stage: StageId(0),
            kind: Submission,
        };
        let _ = later.start(2, alive(), vec![edge]).unwrap();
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
            &[(None, &[0], Act::Submit), (None, &[0], Act::Fail)],
            &[(0, 1, Submission)],
        );
        let later = h.graph(&[(None, &[1], Act::Submit)], &[]);
        let a = failing.start(1, alive(), Vec::new()).unwrap();
        let edge = ExternalEdge {
            from: a,
            from_stage: StageId(1),
            to_stage: StageId(0),
            kind: Submission,
        };
        let _ = later.start(2, alive(), vec![edge]).unwrap();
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

        // Killed before it ran anything: the edge arrives with nothing to wait for.
        let killed = graph
            .start(3, Arc::new(AtomicBool::new(true)), Vec::new())
            .unwrap();
        let edge = ExternalEdge {
            from: killed,
            from_stage: StageId(1),
            to_stage: StageId(0),
            kind: Submission,
        };
        let _ = graph.start(4, alive(), vec![edge]).unwrap();
        h.pump();
        assert_eq!(h.ran_with(4, 0).unwrap().1, []);
        h.finish_lanes();
        h.pump();
        assert_eq!(h.retired(3), [QuantumOutcome::Killed]);
        assert_eq!(h.retired(4), [QuantumOutcome::Completed]);
        assert_eq!(graph.live(), 0);
    }

    #[test]
    fn an_external_completion_edge_waits_until_the_earlier_stages_work_completed() {
        let h = Harness::new(2);
        let graph = crossed(&h, Act::Submit);
        let a = graph.start(1, alive(), Vec::new()).unwrap();
        let edge = ExternalEdge {
            from: a,
            from_stage: StageId(1),
            to_stage: StageId(0),
            kind: Completion,
        };
        let _ = graph.start(2, alive(), vec![edge]).unwrap();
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
            "completed work needs no device wait"
        );
        h.finish_lanes();
        h.pump();
        assert_eq!(graph.live(), 0);
    }

    #[test]
    fn live_counts_the_quanta_started_and_not_retired() {
        let h = Harness::new(1);
        let graph = h.graph(&[(None, &[0], Act::Submit)], &[]);
        for q in 0..5 {
            let _ = graph.start(q, alive(), Vec::new());
        }
        assert_eq!(graph.live(), 5);
        h.pump();
        assert_eq!(graph.live(), 5, "every boundary is still ahead");
        h.finish_lanes();
        h.pump();
        assert_eq!(graph.live(), 0);
        assert!((0..5).all(|q| h.retired(q) == [QuantumOutcome::Completed]));
        assert_eq!(h.runtime.completions.pending(), 0);
    }

    /// Runs frames from the harness's sink on `workers` threads, and its completions, until `stop` says so.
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
                        let mut frame = None;
                        {
                            let _one = lock(&pull);
                            h.sink
                                .delegate()
                                .pull(&mut |f| frame = Some(f), &mut |_| false, 1);
                            if frame.is_none() {
                                h.runtime.completions.reap();
                                h.runtime.completions.pull(
                                    &mut |f| frame = Some(f),
                                    &mut |_| false,
                                    1,
                                );
                            }
                        }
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
        let pool = Arc::new(LanePool::typed(hands.clone()));
        // The source holds the pool weakly: this test holds it.
        let queues = pool.as_queues();
        let completions = Completions::new(&queues);
        let sink = Arc::new(QueueIngestSink::new());
        sink.delegate().add_downstream(Arc::new(Unattended));
        let mut spec = StageGraphSpec::new();
        let on_lane_one = spec.stage(StageSpec {
            name: "device",
            ordered: None,
            lanes: vec![LaneId(1)],
        });
        let cpu = spec.stage(StageSpec {
            name: "cpu",
            ordered: None,
            lanes: vec![],
        });
        spec.edge(on_lane_one, cpu, Submission).unwrap();
        let seen = Arc::new(Mutex::new(Vec::new()));
        let retired = Arc::new(Mutex::new(Vec::new()));
        let log = retired.clone();
        let graph = StageGraph::new(
            spec,
            vec![
                Arc::new(Submits(seen.clone())) as Arc<dyn Stage<u64, HandLane>>,
                Arc::new(Submits(seen.clone())),
            ],
            GraphRuntime {
                stages: Arc::new(QueueStages(sink.clone())),
                completions: completions.clone(),
                lanes: pool,
                retries: Arc::default(),
                retry_backstop: DEFAULT_RETRY_BACKSTOP,
            },
            move |q, outcome| lock(&log).push((q, outcome)),
        )
        .unwrap();
        let _ = graph.start(1, alive(), Vec::new());
        let pump = || loop {
            let mut frame = None;
            sink.delegate()
                .pull(&mut |f| frame = Some(f), &mut |_| false, 1);
            if frame.is_none() {
                completions.reap();
                completions.pull(&mut |f| frame = Some(f), &mut |_| false, 1);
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

    /// Java `continuedLane`: a root continues its graph's home lane, taken in turn over the pool's lanes when the run is
    /// made. Quanta that overlap use different runs, so different homes; a run keeps its home for the quanta it serves
    /// after, as a Java graph does.
    #[test]
    fn a_root_continues_its_runs_home_lane() {
        let h = Harness::new(2);
        let graph = h.graph(
            &[(None, &[0, 1], Act::Submit), (None, &[0, 1], Act::Submit)],
            &[(0, 1, Submission)],
        );
        // Two quanta at once: two runs, homes 0 and 1.
        let _ = graph.start(1, alive(), Vec::new());
        let _ = graph.start(2, alive(), Vec::new());
        h.pump();
        h.finish_lanes();
        h.pump();
        let lane = |q, s| h.ran_with(q, s).unwrap().0.unwrap();
        assert_eq!(lane(1, 0), 0, "the first run's home");
        assert_eq!(lane(1, 1), 0, "its chain continues the root's lane");
        assert_eq!(lane(2, 0), 1, "the second run's home");
        assert_eq!(lane(2, 1), 1);
        // The runs are pooled: quanta after them reuse a run, and so its home.
        let _ = graph.start(3, alive(), Vec::new());
        h.pump();
        h.finish_lanes();
        h.pump();
        assert!(
            [0, 1].contains(&lane(3, 0)) && lane(3, 1) == lane(3, 0),
            "a pooled run keeps its home"
        );
    }

    /// Java `AbstractQuantum.failure.compareAndSet(null, cause)`: the first cause stands.
    #[test]
    fn the_first_failure_wins_among_8_failing_stages() {
        let h = Arc::new(Harness::new(1));
        let stages: Vec<(Option<u64>, &[u16], Act)> =
            (0..8).map(|_| (None, &[][..], Act::Fail)).collect();
        let graph = h.graph(&stages, &[]);
        for q in 0..if cfg!(miri) { 3 } else { 50 } {
            let _ = graph.start(q, alive(), Vec::new());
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
        let graph = h.graph(
            &[(None, &[], Act::Fail), (None, &[], Act::Cpu)],
            &[(0, 1, Submission)],
        );
        let kill = alive();
        let _ = graph.start(1, kill.clone(), Vec::new());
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
        let run = h.graph(
            &[(None, &[], Act::Cpu), (None, &[], Act::Fail)],
            &[(0, 1, Submission)],
        );
        let kill = alive();
        let _ = run.start(2, kill.clone(), Vec::new());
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
                (None, &[0], Act::Submit),
                (None, &[1], Act::Submit),
                (None, &[2], Act::Submit),
                (None, &[3], Act::Submit),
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
            let _ = graph.start(q, alive(), Vec::new());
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
        let a = graph.start(1, alive(), Vec::new()).unwrap();
        let _ = graph.start(2, alive(), vec![edge(&a)]).unwrap();
        assert!(h.pump_once(), "the earlier quantum's root");
        let _ = graph.start(3, alive(), vec![edge(&a)]).unwrap();
        assert!(
            h.pump_once(),
            "the earlier quantum's stage 1 seals its stack"
        );
        let _ = graph.start(4, alive(), vec![edge(&a)]).unwrap();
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
        let a = graph.start(1, alive(), Vec::new()).unwrap();
        let edge = |from: &QuantumRef| ExternalEdge {
            from: from.clone(),
            from_stage: StageId(1),
            to_stage: StageId(0),
            kind: Submission,
        };
        let _ = graph.start(2, alive(), vec![edge(&a)]).unwrap();
        let _ = graph
            .start(3, Arc::new(AtomicBool::new(true)), vec![edge(&a)])
            .unwrap();
        drop(a);
        h.pump();
        h.finish_lanes();
        h.pump();
        assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
        assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
        assert_eq!(h.retired(3), [QuantumOutcome::Killed]);
        assert_eq!(h.abandoned(3), [0, 1]);
        assert_eq!(graph.live(), 0);
        assert_eq!(h.runtime.completions.pending(), 0);
    }

    /// Java `CrossGraphEdgesTest.aCancelledGraphBetweenTwoOthersPassesTheEarlierOnesOrderOn`: a quantum killed before
    /// its stage ran passes on the order of what its external edge named.
    #[test]
    fn a_cancelled_quantum_between_two_others_passes_the_earlier_ones_order_on() {
        let h = Harness::new(2);
        let first = h.graph(&[(None, &[0], Act::Submit)], &[]);
        let middle = h.graph(&[(None, &[1], Act::Submit)], &[]);
        let last = h.graph(&[(None, &[1], Act::Submit)], &[]);
        let a = first.start(1, alive(), Vec::new()).unwrap();
        let edge = |from: QuantumRef| ExternalEdge {
            from,
            from_stage: StageId(0),
            to_stage: StageId(0),
            kind: Submission,
        };
        let b = middle
            .start(2, Arc::new(AtomicBool::new(true)), vec![edge(a)])
            .unwrap();
        let _ = last.start(3, alive(), vec![edge(b)]).unwrap();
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

    /// Java `StageGraphHostStageTest.aFailedQuantumStillWaitsForADeferredStageAndNeverPublishesPastIt`.
    #[test]
    fn a_failed_quantum_still_waits_for_a_host_completion_and_publishes_nothing_past_it() {
        let h = Harness::new(1);
        let token = Token::default();
        let graph = h.graph(
            &[
                (None, &[], Act::Host(token.clone())),
                (None, &[], Act::Fail),
                (None, &[], Act::Cpu),
            ],
            &[(0, 1, Submission), (1, 2, Submission)],
        );
        let _ = graph.start(1, alive(), Vec::new());
        h.pump();
        assert_eq!(h.ran(1), [0, 1], "nothing runs past the failure");
        assert!(
            h.retired(1).is_empty(),
            "the host completion holds the retirement back"
        );
        assert_eq!(h.abandoned(1), [], "the quantum has not quiesced");
        token.0.store(true, Ordering::Release);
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
    fn hooks(h: &Harness, q: u64) -> Vec<(usize, bool)> {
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

    /// Java `quiesce`: every other lane the quantum used joins the home lane on the device, and one retirement is armed
    /// on the home lane, which ends the quantum.
    #[test]
    fn a_quantum_joins_its_lanes_to_the_home_lane_and_retires_on_one_retirement() {
        let h = Harness::controlled(2, |s| s.saturating_sub(1));
        // Stage 0 continues the home lane (0); stage 1 is the other branch, on lane 1.
        let graph = h.graph(
            &[
                (None, &[0, 1], Act::Submit),
                (None, &[0, 1], Act::Submit),
                (None, &[0, 1], Act::Submit),
            ],
            &[(0, 1, Submission), (0, 2, Submission)],
        );
        let _ = graph.start(1, alive(), Vec::new());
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
            "no hook runs before the device work ended"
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
    fn a_device_failure_on_the_retirement_fails_the_quantum_and_its_hooks_are_not_committed() {
        let h = Harness::controlled(1, usize::from);
        let graph = h.graph(
            &[(None, &[0], Act::Submit), (None, &[0], Act::Submit)],
            &[(0, 1, Submission)],
        );
        h.hands[0].status.store(7, Ordering::Release);
        let _ = graph.start(1, alive(), Vec::new());
        h.pump();
        assert!(h.retired(1).is_empty());
        h.finish_lanes();
        h.pump();
        // The failure is the device's: it names no stage (Java `retire(ticket)` fails the quantum without one).
        assert_eq!(
            h.retired(1),
            [QuantumOutcome::DeviceFailed {
                cause: "device status 7".into()
            }]
        );
        assert_eq!(hooks(&h, 1), [(0, false), (1, false)]);
        assert_eq!(graph.live(), 0);
    }

    #[test]
    fn a_hook_runs_for_each_stage_that_was_attempted_and_for_no_other() {
        let h = Harness::controlled(1, usize::from);
        let graph = h.graph(
            &[
                (None, &[0], Act::Submit),
                (None, &[0], Act::Fail),
                (None, &[0], Act::Submit),
            ],
            &[(0, 1, Submission), (1, 2, Submission)],
        );
        let _ = graph.start(1, alive(), Vec::new());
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
        let graph = h.graph(&[(None, &[], Act::Cpu)], &[]);
        let _ = graph.start(1, alive(), Vec::new());
        h.pump();
        assert_eq!(h.hands[0].armed(), 0);
        assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
        assert_eq!(hooks(&h, 1), [(0, true)]);
    }

    #[test]
    fn a_refused_retirement_falls_back_to_waiting_for_each_lanes_marker() {
        let h = Harness::controlled(1, usize::from);
        let graph = h.graph(&[(None, &[0], Act::Submit)], &[]);
        h.hands[0].refuse.store(true, Ordering::Release);
        let _ = graph.start(1, alive(), Vec::new());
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
            &[(None, &[0], Act::Submit), (None, &[0], Act::Submit)],
            &[(0, 1, Completion)],
        );
        let _ = graph.start(1, alive(), Vec::new());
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
    fn a_device_failure_on_a_completion_edge_fails_the_quantum_and_releases_no_successor() {
        let h = Harness::controlled(1, usize::from);
        let graph = h.graph(
            &[(None, &[0], Act::Submit), (None, &[0], Act::Submit)],
            &[(0, 1, Completion)],
        );
        h.hands[0].status.store(3, Ordering::Release);
        let _ = graph.start(1, alive(), Vec::new());
        h.pump();
        h.finish_lanes();
        h.pump();
        h.finish_lanes();
        h.pump();
        assert_eq!(h.ran(1), [0], "the successor never ran");
        assert!(
            matches!(&h.retired(1)[..], [QuantumOutcome::DeviceFailed { cause }] if !cause.is_empty()),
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
            &[
                (None, &[], Act::Cpu),
                (None, &[], Act::Cpu),
                (None, &[], Act::Cpu),
            ],
            &[(0, 1, Submission), (1, 2, Submission)],
            &[GateAct::Pass, GateAct::Hold(held.clone()), GateAct::Pass],
        );
        let _ = graph.start(1, alive(), Vec::new());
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
                (None, &[], Act::Cpu),
                (None, &[], Act::Cpu),
                (None, &[], Act::Cpu),
                (None, &[], Act::Cpu),
                (None, &[], Act::Cpu),
                (None, &[], Act::Cpu),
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
        let _ = graph.start(1, alive(), Vec::new());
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
            &[
                (None, &[], Act::Cpu),
                (None, &[], Act::Cpu),
                (None, &[], Act::Cpu),
            ],
            &[(0, 1, Submission), (1, 2, Submission)],
            &[GateAct::Pass, GateAct::Hold(held.clone())],
        );
        let _ = graph.start(1, alive(), Vec::new());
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
            &[(None, &[], Act::Cpu), (None, &[], Act::Cpu)],
            &[(0, 1, Submission)],
            &[GateAct::Pass, GateAct::Panic],
        );
        let _ = graph.start(1, alive(), Vec::new());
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
                &[(None, &[], Act::Cpu), (None, &[], Act::Cpu)],
                &[(0, 1, Submission)],
                &[GateAct::Pass, act],
            );
            let _ = graph.start(1, alive(), Vec::new());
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
            &[(None, &[], Act::Cpu), (None, &[], Act::Cpu)],
            &[(0, 1, Submission)],
            &[GateAct::Pass, GateAct::Hold(held.clone())],
        );
        let kill = alive();
        let _ = graph.start(1, kill.clone(), Vec::new());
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
    /// device work and covered by its retirement.
    #[test]
    fn a_stage_is_abandoned_after_the_lanes_joined_home_and_before_the_retirement_is_armed() {
        let h = Harness::controlled(2, usize::from);
        // 0 (home lane) -> 1 (the other lane, submits) and 0 -> 2 (home lane, fails: it never submits).
        let graph = h.graph(
            &[
                (None, &[0, 1], Act::Submit),
                (None, &[0, 1], Act::Submit),
                (None, &[0], Act::Fail),
            ],
            &[(0, 1, Submission), (0, 2, Submission)],
        );
        let _ = graph.start(1, alive(), Vec::new());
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
                (None, &[0], Act::Submit),
                (None, &[0], Act::Fail),
                (None, &[0], Act::Submit),
                (None, &[], Act::Cpu),
            ],
            &[(0, 1, Submission), (1, 2, Submission), (1, 3, Submission)],
        );
        let _ = graph.start(1, alive(), Vec::new());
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

    fn one_stage_graph(
        h: &Harness,
        stage: Arc<dyn Stage<u64>>,
        ordered: Option<u64>,
    ) -> Arc<StageGraph<u64>> {
        let mut spec = StageGraphSpec::new();
        spec.stage(StageSpec {
            name: "g",
            ordered,
            lanes: vec![],
        });
        let log = h.log.clone();
        StageGraph::new(spec, vec![stage], h.runtime.clone(), move |q, outcome| {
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
        (one_stage_graph(h, stage, None), owner_only, seen)
    }

    /// The graph handle's drop (no quantum in flight) lets go of the lanes before its stage's state drops.
    #[test]
    fn a_dropped_graph_holds_no_lane_once_its_stage_state_drops() {
        let h = Harness::new(1);
        let (graph, owner_only, seen) = watched_graph(&h, false);
        let _ = graph.start(1, alive(), Vec::new());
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
        let _ = graph.start(1, alive(), Vec::new());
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
        let _ = graph.start(1, alive(), Vec::new());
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
        let graph = one_stage_graph(&h, stage, None);
        let _ = graph.start(1, alive(), Vec::new());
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
        let short = h.graph(&[(None, &[1], Act::Submit)], &[]);
        let long = h.graph(&[(None, &[0], Act::Submit)], &[]);
        // The runs are made as they start: the short one takes home lane 0, the long one lane 1.
        let _ = short.start(1, alive(), Vec::new());
        let _ = long.start(2, alive(), Vec::new());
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
        let graph = h.graph(&[(None, &[1], Act::Submit), (None, &[2], Act::Submit)], &[]);
        let _ = graph.start(1, alive(), Vec::new());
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
            &[(None, &[1], Act::Submit), (None, &[1], Act::Fail)],
            &[(0, 1, Submission)],
        );
        let _ = graph.start(1, alive(), Vec::new());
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
            &[
                (None, &[1], Act::Host(token.clone())),
                (None, &[1], Act::Cpu),
            ],
            &[(0, 1, Completion)],
        );
        let kill = alive();
        let _ = graph.start(1, kill.clone(), Vec::new());
        h.pump();
        kill.store(true, Ordering::Release);
        h.pump();
        token.0.store(true, Ordering::Release);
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
            &[
                (None, &[1], Act::Host(token.clone())),
                (None, &[], Act::Cpu),
            ],
            &[(0, 1, Completion)],
        );
        let kill = alive();
        let _ = graph.start(1, kill.clone(), Vec::new());
        h.pump();
        kill.store(true, Ordering::Release);
        h.pump();
        assert!(h.retired(1).is_empty());
        token.0.store(true, Ordering::Release);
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
            &[(None, &[0], Act::Submit), (None, &[0], Act::Submit)],
            &[(0, 1, Submission)],
        );
        let _ = graph.start(1, Arc::new(AtomicBool::new(true)), Vec::new());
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
        let graph = h.graph(&[(None, &[0], Act::Submit)], &[]);
        h.hands[0].refuse.store(true, Ordering::Release);
        let _ = graph.start(1, Arc::new(AtomicBool::new(true)), Vec::new());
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
        let graph = h.graph(&[(None, &[], Act::Cpu)], &[]);
        let _ = graph.start(1, alive(), Vec::new());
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
                &[
                    (None, &[], Act::Cpu),
                    (None, &[], Act::Cpu),
                    (None, &[], Act::Cpu),
                ],
                &[(0, 1, Submission), (1, 2, Submission)],
            );
            let _ = graph.start(1, alive(), Vec::new());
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
            let graph = h.graph(&[(None, &[], Act::Host(token.clone()))], &[]);
            let _ = graph.start(1, alive(), Vec::new());
            assert_eq!(h.pump(), 1, "the stage's frame");
            assert!(h.retired(1).is_empty(), "the completion holds it live");
            token.0.store(true, Ordering::Release);
            assert_eq!(h.pump(), 1, "the completion's frame is the last");
            assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
            assert_eq!(h.hands[0].armed(), 0);
        }
    }

    /// A killed quantum whose stages name no lane: its abandon hooks run in the frame that ends it, which concludes it.
    #[test]
    fn a_killed_quantum_that_used_no_lane_and_names_none_concludes_in_its_abandon_frame() {
        for h in both_kinds_of_lane() {
            let graph = h.graph(
                &[(None, &[], Act::Cpu), (None, &[], Act::Cpu)],
                &[(0, 1, Submission)],
            );
            // A refusal waiting on the home lane is never used: nothing is armed.
            h.hands[0].refuse.store(true, Ordering::Release);
            let _ = graph.start(1, Arc::new(AtomicBool::new(true)), Vec::new());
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
            let graph = h.graph(
                &[(None, &[], Act::Fail), (None, &[], Act::Cpu)],
                &[(0, 1, Submission)],
            );
            let _ = graph.start(1, alive(), Vec::new());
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
            let graph = h.graph(&[(None, &[], Act::Cpu)], &[]);
            let failing = h.graph(&[(None, &[], Act::Fail)], &[]);
            for q in 0..if cfg!(miri) { 3 } else { 30 } {
                let _ = graph.start(3 * q, alive(), Vec::new());
                assert_eq!(h.pump(), 1, "run, quantum {q}");
                let _ = graph.start(3 * q + 1, Arc::new(AtomicBool::new(true)), Vec::new());
                assert_eq!(h.pump(), 1, "kill, quantum {q}");
                let _ = failing.start(3 * q + 2, alive(), Vec::new());
                assert_eq!(h.pump(), 1, "abandon, quantum {q}");
                for n in 0..3 {
                    assert_eq!(h.retired(3 * q + n).len(), 1, "quantum {}", 3 * q + n);
                }
            }
            assert_eq!(h.hands[0].armed(), 0);
            assert_eq!((graph.live(), failing.live()), (0, 0));
        }
    }

    /// A reference to a quantum that ended keeps it open: the drop of the last reference is not a frame of the quantum,
    /// so it offers a pooled frame, which concludes the quantum (retire never runs on the dropping thread).
    #[test]
    fn a_quantum_that_used_no_lane_concludes_in_a_frame_when_its_last_reference_is_dropped() {
        for h in both_kinds_of_lane() {
            let graph = h.graph(&[(None, &[], Act::Cpu)], &[]);
            let held = graph.start(1, alive(), Vec::new());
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
            let graph = h.gated_graph(
                &[(None, &[], Act::Cpu)],
                &[],
                &[GateAct::Hold(held.clone())],
            );
            let _ = graph.start(1, alive(), Vec::new());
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
            let earlier = h.graph_with_retire(&[(None, &[], Act::Cpu)], &[], &[], move |q| {
                if q == 1 {
                    counted.fetch_add(1, Ordering::AcqRel);
                }
                assert_ne!(q, 1, "the retire of quantum 1 panics");
            });
            let later = h.graph(&[(None, &[], Act::Cpu)], &[]);
            let first = earlier.start(1, alive(), Vec::new()).unwrap();
            assert_eq!(h.pump(), 1);
            let edge = ExternalEdge {
                from: first.clone(),
                from_stage: StageId(0),
                to_stage: StageId(0),
                kind: Submission,
            };
            drop(first);
            let _ = later.start(2, alive(), vec![edge]).unwrap();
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

    /// The panic scenario with a sink that refuses the pooled frame: the frame ends in place on the thread that dropped the
    /// hold (a later quantum's stage), and the panic of `retire` is contained there, so the later quantum still retires.
    #[test]
    fn a_quantum_that_used_no_lane_whose_retire_panics_in_place_on_a_refusing_sink_strands_nothing()
    {
        for mut h in both_kinds_of_lane() {
            let sink = Arc::new(Refuses {
                inner: h.sink.clone(),
                refuse: AtomicBool::new(false),
            });
            h.runtime.stages = sink.clone();
            let retires_of_one = Arc::new(AtomicU64::new(0));
            let counted = retires_of_one.clone();
            let earlier = h.graph_with_retire(&[(None, &[], Act::Cpu)], &[], &[], move |q| {
                if q == 1 {
                    counted.fetch_add(1, Ordering::AcqRel);
                }
                assert_ne!(q, 1, "the retire of quantum 1 panics");
            });
            let later = h.graph(&[(None, &[], Act::Cpu)], &[]);
            let first = earlier.start(1, alive(), Vec::new()).unwrap();
            assert_eq!(h.pump(), 1);
            let edge = ExternalEdge {
                from: first.clone(),
                from_stage: StageId(0),
                to_stage: StageId(0),
                kind: Submission,
            };
            drop(first);
            let _ = later.start(2, alive(), vec![edge]).unwrap();
            sink.refuse.store(true, Ordering::Release);
            let mut panics = 0;
            loop {
                match catch_unwind(AssertUnwindSafe(|| h.pump_once())) {
                    Ok(true) => {}
                    Ok(false) => break,
                    Err(_) => panics += 1,
                }
            }
            assert_eq!(panics, 0, "the panic stayed where the frame ended");
            assert_eq!(h.retired(2), [QuantumOutcome::Completed], "not stranded");
            let order: Vec<u64> = h
                .events()
                .into_iter()
                .filter_map(|e| match e {
                    Event::Retired { q, .. } => Some(q),
                    _ => None,
                })
                .collect();
            assert_eq!(
                order,
                [1, 2],
                "quantum 1 retired in place, inside quantum 2's frame"
            );
            assert_eq!((earlier.live(), later.live()), (0, 0));
        }
    }

    /// A gate released into a sink that refuses the stage's frame (the stage, ordered or not, ends in place on the
    /// releasing thread): the quantum concludes there, and a panic of `retire` does not unwind into the releaser.
    #[test]
    fn a_quantum_that_used_no_lane_whose_retire_panics_after_a_gate_released_into_a_refusing_sink_returns_to_the_releaser()
     {
        for ordered in [None, Some(7)] {
            for mut h in both_kinds_of_lane() {
                let sink = Arc::new(Refuses {
                    inner: h.sink.clone(),
                    refuse: AtomicBool::new(false),
                });
                h.runtime.stages = sink.clone();
                let held = Arc::new(Mutex::new(Vec::new()));
                let graph = h.graph_with_retire(
                    &[(ordered, &[], Act::Cpu)],
                    &[],
                    &[GateAct::Hold(held.clone())],
                    |q| assert_ne!(q, 1, "the retire of quantum 1 panics"),
                );
                let _ = graph.start(1, alive(), Vec::new());
                assert_eq!(h.pump(), 0, "the stage is held at its gate");
                sink.refuse.store(true, Ordering::Release);
                let gate = lock(&held).pop().unwrap();
                let released = catch_unwind(AssertUnwindSafe(|| gate.release()));
                assert!(
                    released.is_ok(),
                    "the panic of retire stayed in the frame's end"
                );
                assert_eq!(h.retired(1).len(), 1, "retired once, in place");
                assert_eq!(graph.live(), 0);
            }
        }
    }

    /// Quanta that hold each other: each quantum's state holds the reference of the one before. Dropping the last reference
    /// concludes the chain one pooled frame at a time, so the stack stays flat however long the chain is.
    #[test]
    fn a_quantum_that_used_no_lane_held_by_the_next_ones_state_retires_a_long_chain_in_a_flat_stack()
     {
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
                    ordered: None,
                    lanes: Vec::new(),
                });
                // The quanta retire in the reverse of the order they started.
                let next = Arc::new(AtomicU64::new(length as u64));
                let counted = next.clone();
                let graph = StageGraph::new(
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
                        .start(Chain(previous.take(), index), alive(), Vec::new())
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
    fn a_killed_quantum_that_used_no_lane_but_names_one_on_a_query_only_lane_costs_its_stage_frames()
     {
        let h = Harness::new(1);
        let graph = h.graph(
            &[(None, &[0], Act::Submit), (None, &[0], Act::Submit)],
            &[(0, 1, Submission)],
        );
        let _ = graph.start(1, Arc::new(AtomicBool::new(true)), Vec::new());
        assert_eq!(h.pump(), 1, "the root's frame ends the quantum");
        assert_eq!(h.abandoned(1), [0, 1]);
        assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
        assert_eq!(graph.live(), 0);
    }

    /// A stage that enqueued work and failed leaves no marker (`used` is 0), but the device may still read what the
    /// quantum holds: with the completions source closed the quantum is not retired early (its retirement frame can
    /// never be emitted, which the source documents as a leak), so nothing is released under the device's work.
    #[test]
    fn a_quantum_whose_stage_enqueued_and_failed_is_not_retired_early_when_the_source_closes() {
        let h = Harness::controlled(1, |_| 0);
        let graph = h.graph(&[(None, &[0], Act::Fail)], &[]);
        h.runtime.completions.complete();
        // Debug builds panic where the closed source refuses the registration (and the frame's end contains it).
        let _ = catch_unwind(AssertUnwindSafe(|| {
            let _ = graph.start(1, alive(), Vec::new());
            h.pump();
        }));
        assert_eq!(
            h.hands[0].submitted.load(Ordering::Acquire),
            1,
            "the stage enqueued"
        );
        assert!(h.retired(1).is_empty(), "{:?}", h.retired(1));
        assert_eq!(graph.live(), 1);
    }

    /// Quanta started after the sink closed (the completions source still takes registrations), each held by the next
    /// one's state, retire one retirement frame at a time when the last reference is dropped: the stack stays flat.
    #[test]
    fn a_long_chain_of_lane_quanta_started_on_a_closed_sink_retires_in_a_flat_stack() {
        struct Chain(Option<QuantumRef>);

        struct Never;

        impl Stage<Chain> for Never {
            fn run(&self, _: &Chain, _: &StageCx<'_>) -> Result<Submitted, StageError> {
                Ok(Submitted::done())
            }
        }

        let length: usize = if cfg!(miri) { 40 } else { 100_000 };
        let worker = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || {
                let h = Harness::controlled(1, |_| 0);
                let mut spec = StageGraphSpec::new();
                spec.stage(StageSpec {
                    name: "never",
                    ordered: None,
                    lanes: vec![LaneId(0)],
                });
                let retired = Arc::new(AtomicU64::new(0));
                let counted = retired.clone();
                let graph = StageGraph::new(
                    spec,
                    vec![Arc::new(Never) as Arc<dyn Stage<Chain>>],
                    h.runtime.clone(),
                    move |link: Chain, _| {
                        counted.fetch_add(1, Ordering::AcqRel);
                        drop(link.0);
                    },
                )
                .unwrap();
                h.sink.complete();
                let mut previous = None;
                for _ in 0..length {
                    previous = Some(
                        graph
                            .start(Chain(previous.take()), alive(), Vec::new())
                            .unwrap(),
                    );
                }
                assert_eq!(
                    retired.load(Ordering::Acquire),
                    0,
                    "each is held by the next"
                );
                drop(previous);
                while graph.live() > 0 {
                    h.finish_lanes();
                    assert!(h.pump() > 0, "a retirement frame is due");
                }
                assert_eq!(retired.load(Ordering::Acquire), length as u64);
            })
            .unwrap();
        worker.join().expect("the chain ended in a flat stack");
    }

    /// The chain of held references again, with the sink refusing before the last reference is dropped: every Retire
    /// frame ends in place, and the ends are drained in a loop, not nested one inside the other.
    #[test]
    fn a_long_chain_of_held_quanta_retires_in_a_flat_stack_when_the_sink_refuses_the_retirements() {
        struct Chain(Option<QuantumRef>);

        struct Host;

        impl Stage<Chain> for Host {
            fn run(&self, _: &Chain, _: &StageCx<'_>) -> Result<Submitted, StageError> {
                Ok(Submitted::done())
            }
        }

        let length: usize = if cfg!(miri) { 40 } else { 100_000 };
        let worker = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || {
                let h = Harness::new(1);
                let sink = Arc::new(Refuses {
                    inner: h.sink.clone(),
                    refuse: AtomicBool::new(false),
                });
                let mut runtime = h.runtime.clone();
                runtime.stages = sink.clone();
                let mut spec = StageGraphSpec::new();
                spec.stage(StageSpec {
                    name: "host",
                    ordered: None,
                    lanes: Vec::new(),
                });
                let retired = Arc::new(AtomicU64::new(0));
                let counted = retired.clone();
                let graph = StageGraph::new(
                    spec,
                    vec![Arc::new(Host) as Arc<dyn Stage<Chain>>],
                    runtime,
                    move |link: Chain, _| {
                        counted.fetch_add(1, Ordering::AcqRel);
                        drop(link.0);
                    },
                )
                .unwrap();
                let mut previous = None;
                for _ in 0..length {
                    previous = Some(
                        graph
                            .start(Chain(previous.take()), alive(), Vec::new())
                            .unwrap(),
                    );
                    assert_eq!(h.pump(), 1, "a quantum runs its one frame");
                }
                assert_eq!(
                    retired.load(Ordering::Acquire),
                    0,
                    "each is held by the next"
                );
                sink.refuse.store(true, Ordering::Release);
                drop(previous);
                assert_eq!(h.pump(), 0, "every retirement ended in place");
                assert_eq!(retired.load(Ordering::Acquire), length as u64);
                assert_eq!(graph.live(), 0);
                assert_eq!(graph.contained_panics(), 0);
            })
            .unwrap();
        worker.join().expect("the chain ended in a flat stack");
    }

    /// A stage that panics in the run a refusing sink had it do in place: the panic stays there and is counted, the stage
    /// fails the quantum, and the quantum retires with its count dropped.
    #[test]
    fn a_stage_that_panics_in_an_in_place_run_on_a_refusing_sink_still_retires_its_quantum() {
        for mut h in both_kinds_of_lane() {
            let sink = Arc::new(Refuses {
                inner: h.sink.clone(),
                refuse: AtomicBool::new(false),
            });
            h.runtime.stages = sink.clone();
            let held = Arc::new(Mutex::new(Vec::new()));
            let graph = h.gated_graph(
                &[(None, &[], Act::Panic)],
                &[],
                &[GateAct::Hold(held.clone())],
            );
            let _ = graph.start(1, alive(), Vec::new());
            assert_eq!(h.pump(), 0, "the stage is held at its gate");
            assert_eq!(graph.contained_panics(), 0);
            sink.refuse.store(true, Ordering::Release);
            let gate = lock(&held).pop().unwrap();
            let released = catch_unwind(AssertUnwindSafe(|| gate.release()));
            assert!(released.is_ok(), "the panic stayed where the stage ran");
            assert!(
                matches!(
                    &h.retired(1)[..],
                    [QuantumOutcome::Failed {
                        stage: StageId(0),
                        ..
                    }]
                ),
                "{:?}",
                h.retired(1)
            );
            assert_eq!(graph.live(), 0, "the count was dropped");
            assert_eq!(graph.contained_panics(), 1);
        }
    }

    /// A stage that takes its gate and releases it before it returns is published again by the end of its run, which a
    /// refusing sink has run in place: the runs follow one another in a loop, not one inside the other.
    #[test]
    fn a_stage_that_releases_itself_on_a_refusing_sink_runs_again_in_a_flat_stack() {
        let runs: u32 = if cfg!(miri) { 40 } else { 20_000 };
        let worker = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || {
                let h = Harness::new(1);
                let sink = Arc::new(Refuses {
                    inner: h.sink.clone(),
                    refuse: AtomicBool::new(false),
                });
                let mut runtime = h.runtime.clone();
                runtime.stages = sink.clone();
                let mid = Holds::new(&h, 1, HoldAct::ReleaseAtOnce(runs));
                let mut spec = StageGraphSpec::new();
                spec.stage(StageSpec {
                    name: "g",
                    ordered: None,
                    lanes: vec![],
                });
                let log = h.log.clone();
                let graph = StageGraph::new(
                    spec,
                    vec![mid.clone() as Arc<dyn Stage<u64>>],
                    runtime,
                    move |q, outcome| {
                        lock(&log).push(Event::Retired { q, outcome });
                    },
                )
                .unwrap();
                let _ = graph.start(1, alive(), Vec::new());
                sink.refuse.store(true, Ordering::Release);
                h.pump();
                assert_eq!(mid.runs(), runs + 1);
                assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
                assert_eq!(graph.live(), 0);
            })
            .unwrap();
        worker
            .join()
            .expect("the runs followed one another in a flat stack");
    }

    /// A quantum whose state holds the references of several others: the references drop in order inside one in-place
    /// end, and the frames they cause end after it, newest first.
    #[test]
    fn a_fan_out_of_held_quanta_ends_in_place_newest_first_after_the_one_that_dropped_them() {
        struct Fan(Vec<QuantumRef>, u64);

        struct Host;

        impl Stage<Fan> for Host {
            fn run(&self, _: &Fan, _: &StageCx<'_>) -> Result<Submitted, StageError> {
                Ok(Submitted::done())
            }
        }

        let h = Harness::new(1);
        let sink = Arc::new(Refuses {
            inner: h.sink.clone(),
            refuse: AtomicBool::new(false),
        });
        let mut runtime = h.runtime.clone();
        runtime.stages = sink.clone();
        let mut spec = StageGraphSpec::new();
        spec.stage(StageSpec {
            name: "host",
            ordered: None,
            lanes: Vec::new(),
        });
        let order = Arc::new(Mutex::new(Vec::new()));
        let log = order.clone();
        let graph = StageGraph::new(
            spec,
            vec![Arc::new(Host) as Arc<dyn Stage<Fan>>],
            runtime,
            move |fan: Fan, _| {
                lock(&log).push(fan.1);
                drop(fan.0);
            },
        )
        .unwrap();
        let mut held = Vec::new();
        for id in 1..=3 {
            held.push(
                graph
                    .start(Fan(Vec::new(), id), alive(), Vec::new())
                    .unwrap(),
            );
            assert_eq!(h.pump(), 1);
        }
        let last = graph.start(Fan(held, 4), alive(), Vec::new()).unwrap();
        assert_eq!(h.pump(), 1);
        sink.refuse.store(true, Ordering::Release);
        drop(last);
        assert_eq!(*lock(&order), [4, 3, 2, 1]);
        assert_eq!(graph.live(), 0);
        assert_eq!(graph.contained_panics(), 0);
    }

    /// A stage whose drop panics, dropped with the last run inside an in-place end, while another frame waits on the
    /// list: neither the panic nor the other frame is lost.
    #[test]
    fn a_last_run_whose_stage_drop_panics_in_an_in_place_end_leaves_no_frame_pending() {
        struct Fan(Vec<QuantumRef>, u64);

        struct Bomb(Arc<AtomicBool>);

        impl Stage<Fan> for Bomb {
            fn run(&self, _: &Fan, _: &StageCx<'_>) -> Result<Submitted, StageError> {
                Ok(Submitted::done())
            }
        }

        impl Drop for Bomb {
            fn drop(&mut self) {
                self.0.store(true, Ordering::Release);
                if !std::thread::panicking() {
                    panic!("the stage's drop broke");
                }
            }
        }

        let h = Harness::new(1);
        let sink = Arc::new(Refuses {
            inner: h.sink.clone(),
            refuse: AtomicBool::new(false),
        });
        let mut runtime = h.runtime.clone();
        runtime.stages = sink.clone();
        let one = || {
            let mut spec = StageGraphSpec::new();
            spec.stage(StageSpec {
                name: "host",
                ordered: None,
                lanes: Vec::new(),
            });
            spec
        };
        let order = Arc::new(Mutex::new(Vec::new()));
        let retire = |order: &Arc<Mutex<Vec<u64>>>| {
            let log = order.clone();
            move |fan: Fan, _| {
                lock(&log).push(fan.1);
                drop(fan.0);
            }
        };
        let dropped = Arc::new(AtomicBool::new(false));
        let doomed = StageGraph::new(
            one(),
            vec![Arc::new(Bomb(dropped.clone())) as Arc<dyn Stage<Fan>>],
            runtime.clone(),
            retire(&order),
        )
        .unwrap();
        let other = StageGraph::new(
            one(),
            vec![Arc::new(Bomb(Arc::new(AtomicBool::new(false)))) as Arc<dyn Stage<Fan>>],
            runtime.clone(),
            retire(&order),
        )
        .unwrap();
        let holder = StageGraph::new(
            one(),
            vec![Arc::new(Bomb(Arc::new(AtomicBool::new(false)))) as Arc<dyn Stage<Fan>>],
            runtime,
            retire(&order),
        )
        .unwrap();
        // 1 is the other graph's, 2 the doomed graph's, 3 holds them in this order: the doomed one ends first.
        let first = other
            .start(Fan(Vec::new(), 1), alive(), Vec::new())
            .unwrap();
        assert_eq!(h.pump(), 1);
        let second = doomed
            .start(Fan(Vec::new(), 2), alive(), Vec::new())
            .unwrap();
        assert_eq!(h.pump(), 1);
        let third = holder
            .start(Fan(vec![first, second], 3), alive(), Vec::new())
            .unwrap();
        assert_eq!(h.pump(), 1);
        drop(doomed);
        sink.refuse.store(true, Ordering::Release);
        let dropped_ref = catch_unwind(AssertUnwindSafe(|| drop(third)));
        assert!(dropped_ref.is_ok(), "nothing escaped the in-place ends");
        assert!(dropped.load(Ordering::Acquire), "the last run dropped it");
        assert_eq!(*lock(&order), [3, 2, 1], "the frame behind it still ended");
        assert_eq!((other.live(), holder.live()), (0, 0));
        // The frame ended on a thread that holds no list afterwards.
        let _ = catch_unwind(AssertUnwindSafe(|| drop(other)));
        let _ = catch_unwind(AssertUnwindSafe(|| drop(holder)));
    }

    /// A sink that hands back some other frame than the one it was given: nothing is cast, the frame it handed back is
    /// dropped plainly (none of its lifecycle methods run), and the thread goes on.
    #[test]
    fn a_sink_that_hands_back_another_frame_has_that_frame_ended_and_nothing_else() {
        /// Counts the frame's drop and each lifecycle method.
        #[derive(Clone, Default)]
        struct Counts {
            dropped: Arc<AtomicU64>,
            lifecycle: Arc<AtomicU64>,
        }

        struct Foreign(Counts);

        impl Frame for Foreign {
            fn execute(&mut self, _: &mut FrameHeader) -> Result<(), FrameError> {
                self.0.lifecycle.fetch_add(1, Ordering::AcqRel);
                Ok(())
            }

            fn do_finally(frame: TypedFrame<Self>) {
                frame.0.lifecycle.fetch_add(1, Ordering::AcqRel);
            }

            fn do_finally_with_error(frame: TypedFrame<Self>, _: FrameError) {
                frame.0.lifecycle.fetch_add(1, Ordering::AcqRel);
            }

            fn recycle(frame: TypedFrame<Self>) {
                frame.0.lifecycle.fetch_add(1, Ordering::AcqRel);
            }
        }

        impl Drop for Foreign {
            fn drop(&mut self) {
                self.0.dropped.fetch_add(1, Ordering::AcqRel);
            }
        }

        struct Swaps(Counts);

        impl FrameSink for Swaps {
            fn offer(&self, _: FrameBox) -> Result<(), FrameBox> {
                Err(FrameBox::new(FrameHeader::new(0), Foreign(self.0.clone())))
            }
        }

        let h = Harness::new(1);
        let counts = Counts::default();
        let mut runtime = h.runtime.clone();
        runtime.stages = Arc::new(Swaps(counts.clone()));
        let mut spec = StageGraphSpec::new();
        spec.stage(StageSpec {
            name: "host",
            ordered: None,
            lanes: Vec::new(),
        });
        let graph = StageGraph::new(
            spec,
            vec![Arc::new(Probe {
                act: Act::Cpu,
                gate: GateAct::Pass,
                log: h.log.clone(),
                hands: Vec::new(),
            }) as Arc<dyn Stage<u64>>],
            runtime,
            |_, _| {},
        )
        .unwrap();
        let _ = graph.start(1, alive(), Vec::new());
        assert_eq!(
            counts.dropped.load(Ordering::Acquire),
            1,
            "the handed-back frame was dropped"
        );
        assert_eq!(
            counts.lifecycle.load(Ordering::Acquire),
            0,
            "no lifecycle method of the foreign frame ran"
        );
        assert_eq!(graph.contained_panics(), 0);
        assert_eq!(graph.refused_foreign(), 1);
        assert_eq!(graph.live(), 1, "the graph's own frame is lost");
    }

    /// A later quantum's stage that submitted on a lane after this one ran covers its marker with this quantum's
    /// boundary: that quantum touched a lane, and keeps its retirement (and one that touched none still concludes at its
    /// last frame, side by side).
    #[test]
    fn a_quantum_that_used_no_lane_until_a_later_stage_covered_it_keeps_its_retirement() {
        let h = Harness::controlled(1, usize::from);
        let host = h.graph(&[(None, &[], Act::Cpu)], &[]);
        let device = h.graph(&[(None, &[0], Act::Submit)], &[]);
        let _ = host.start(9, alive(), Vec::new());
        assert_eq!(h.pump(), 1);
        assert_eq!(h.retired(9), [QuantumOutcome::Completed], "touched no lane");
        let first = host.start(1, alive(), Vec::new()).unwrap();
        assert_eq!(h.pump(), 1);
        let edge = ExternalEdge {
            from: first.clone(),
            from_stage: StageId(0),
            to_stage: StageId(0),
            kind: Submission,
        };
        drop(first);
        let _ = device.start(2, alive(), vec![edge]).unwrap();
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
        let host = h.graph(&[(None, &[], Act::Cpu)], &[]);
        let _ = host.start(9, alive(), Vec::new());
        assert_eq!(h.pump(), 1);
        assert_eq!(h.retired(9), [QuantumOutcome::Completed], "touched no lane");
        let graph = h.graph(
            &[(None, &[], Act::Cpu), (None, &[0], Act::Submit)],
            &[(0, 1, Submission)],
        );
        let kill = Arc::new(AtomicBool::new(false));
        let _ = graph.start(1, kill.clone(), Vec::new());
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
    /// runs after the hook (and what the hook released).
    #[test]
    fn a_later_quantum_on_an_abandoned_stage_runs_after_the_abandoned_hook() {
        let h = Harness::controlled(1, usize::from);
        let graph = h.graph(&[(None, &[0], Act::Submit)], &[]);
        let a = graph
            .start(1, Arc::new(AtomicBool::new(true)), Vec::new())
            .unwrap();
        let edge = ExternalEdge {
            from: a.clone(),
            from_stage: StageId(0),
            to_stage: StageId(0),
            kind: Submission,
        };
        drop(a);
        let _ = graph.start(2, alive(), vec![edge]).unwrap();
        h.pump();
        let events = h.events();
        let abandoned = events
            .iter()
            .position(|e| matches!(e, Event::Abandoned { q: 1, .. }));
        let ran = events
            .iter()
            .position(|e| matches!(e, Event::Ran { q: 2, .. }));
        assert!(abandoned.is_some() && ran.is_some(), "{events:?}");
        assert!(
            abandoned < ran,
            "q1's abandoned hook ran before q2's stage: {events:?}"
        );
    }

    /// A sink that takes frames until told to refuse them.
    struct Refuses {
        inner: Arc<QueueIngestSink>,
        refuse: AtomicBool,
    }

    impl FrameSink for Refuses {
        fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
            if self.refuse.load(Ordering::Acquire) {
                Err(frame)
            } else {
                self.inner.offer(frame)
            }
        }
    }

    /// Java `publishOrRun`: a lake that refuses the stage a gate held has it run right there, so the held count is dropped
    /// and the stage still does its work.
    #[test]
    fn a_stage_released_into_a_sink_that_refuses_it_runs_where_it_was_released() {
        let h = Harness::new(1);
        let sink = Arc::new(Refuses {
            inner: h.sink.clone(),
            refuse: AtomicBool::new(false),
        });
        let mut runtime = h.runtime.clone();
        runtime.stages = sink.clone();
        let held = gates();
        let mut spec = StageGraphSpec::new();
        for _ in 0..2 {
            spec.stage(StageSpec {
                name: "g",
                ordered: None,
                lanes: vec![],
            });
        }
        spec.edge(StageId(0), StageId(1), Submission).unwrap();
        let log = h.log.clone();
        let stages: Vec<Arc<dyn Stage<u64>>> = [GateAct::Pass, GateAct::Hold(held.clone())]
            .into_iter()
            .enumerate()
            .map(|(i, gate)| {
                Arc::new(Named(
                    i,
                    Probe {
                        act: Act::Cpu,
                        gate,
                        log: h.log.clone(),
                        hands: h.hands.clone(),
                    },
                )) as Arc<dyn Stage<u64>>
            })
            .collect();
        let graph = StageGraph::new(spec, stages, runtime, move |q, outcome| {
            lock(&log).push(Event::Retired { q, outcome });
        })
        .unwrap();
        let _ = graph.start(1, alive(), Vec::new());
        h.pump();
        assert_eq!(h.ran(1), [0]);
        sink.refuse.store(true, Ordering::Release);
        lock(&held).pop().unwrap().release();
        assert_eq!(h.ran(1), [0, 1], "the refused stage ran in place");
        assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
        assert_eq!(graph.live(), 0);
    }

    /// An ordered stage cannot be run beside its sink (its order is the sink\'s to keep): a refused one fails the quantum
    /// and drops its count.
    #[test]
    fn an_ordered_stage_released_into_a_sink_that_refuses_it_fails_the_quantum() {
        let h = Harness::new(1);
        let sink = Arc::new(Refuses {
            inner: h.sink.clone(),
            refuse: AtomicBool::new(false),
        });
        let mut runtime = h.runtime.clone();
        runtime.stages = sink.clone();
        let held: Arc<Mutex<Vec<Gate>>> = Arc::default();
        let k = held.clone();
        let mut spec = StageGraphSpec::new();
        spec.stage(StageSpec {
            name: "g",
            ordered: Some(9),
            lanes: vec![],
        });
        let log = h.log.clone();
        let stage = Arc::new(GateFn(h.log.clone(), move |gate: GateRef<'_>| {
            lock(&k).push(gate.hold());
            false
        }));
        let graph = StageGraph::new(spec, vec![stage], runtime, move |q, outcome| {
            lock(&log).push(Event::Retired { q, outcome });
        })
        .unwrap();
        let _ = graph.start(1, alive(), Vec::new());
        sink.refuse.store(true, Ordering::Release);
        lock(&held).pop().unwrap().release();
        assert!(h.ran(1).is_empty());
        assert!(matches!(
            &h.retired(1)[..],
            [QuantumOutcome::Failed {
                stage: StageId(0),
                ..
            }]
        ));
        assert_eq!(graph.live(), 0);
    }

    /// Java `StageGraphTest.repeatedQuantaReuseTheSameGraphFramesAndResetReadiness`: quanta one after another reuse
    /// one run and the same frames, and each starts with its readiness reset.
    #[test]
    fn repeated_quanta_reuse_the_pooled_run_and_frames_and_reset_readiness() {
        let h = Harness::new(2);
        let graph = h.graph(
            &[
                (None, &[0], Act::Submit),
                (None, &[1], Act::Submit),
                (None, &[], Act::Cpu),
                (None, &[0], Act::Submit),
            ],
            &[
                (0, 1, Submission),
                (0, 2, Completion),
                (1, 3, Submission),
                (2, 3, Submission),
            ],
        );
        let mut pooled = None;
        for q in 0..if cfg!(miri) { 4 } else { 20 } {
            let _ = graph.start(q, alive(), Vec::new());
            for _ in 0..4 {
                h.pump();
                h.finish_lanes();
            }
            h.pump();
            assert_eq!(h.retired(q), [QuantumOutcome::Completed], "quantum {q}");
            let now = (
                graph.runs.consumer.size_long(),
                graph.core.frames.consumer.size_long(),
            );
            assert_eq!(now.0, 1, "one run serves every quantum");
            match pooled {
                None => pooled = Some(now),
                Some(first) => assert_eq!(now, first, "no new frame after the first quantum"),
            }
            assert_eq!(h.ran(q).len(), 4, "every stage ran in quantum {q}");
        }
    }

    /// A run recycled with a stack sealed `Submitted` and a stage's old markers opens clean for its next quantum.
    #[test]
    fn a_rebound_run_starts_with_clean_stacks_and_markers() {
        let h = Harness::new(2);
        let graph = crossed(&h, Act::Submit);
        let _ = graph.start(1, alive(), Vec::new());
        h.pump();
        h.finish_lanes();
        h.pump();
        assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
        // The same run again: a later quantum names its stage 1 before it submitted.
        let second = graph.start(2, alive(), Vec::new()).unwrap();
        let edge = ExternalEdge {
            from: second.clone(),
            from_stage: StageId(1),
            to_stage: StageId(0),
            kind: Submission,
        };
        let _ = graph.start(3, alive(), vec![edge]).unwrap();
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
            &[
                (None, &[0], Act::Submit),
                (None, &[1], Act::Submit),
                (None, &[], Act::Cpu),
            ],
            &[(0, 1, Submission), (1, 2, Completion)],
        );
        let per_thread = if cfg!(miri) { 5 } else { 100u64 };
        let started = Arc::new(AtomicU64::new(0));
        let starters: Vec<_> = (0..4u64)
            .map(|t| {
                let (graph, started) = (graph.clone(), started.clone());
                std::thread::spawn(move || {
                    for i in 0..per_thread {
                        let _ = graph.start(t * per_thread + i, alive(), Vec::new());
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
        assert_eq!(h.runtime.completions.pending(), 0);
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
                ordered: None,
                lanes: vec![],
            });
            spec
        };
        let built = StageGraph::new(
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
                    let _ = next.start(q + 1, alive(), Vec::new());
                }
            },
        )
        .unwrap();
        graph.set(Arc::downgrade(&built)).ok().unwrap();
        let _ = built.start(0, alive(), Vec::new());
        h.pump();
        for q in 0..=3 {
            assert_eq!(h.retired(q), [QuantumOutcome::Completed], "quantum {q}");
        }
        assert_eq!(built.live(), 0);
    }

    /// Java `awaitExternals` joins every external slot's marker at quiesce: a middle quantum whose stage ran and
    /// failed (so it never waited on the device for its external markers) still passes the earlier order on.
    #[test]
    fn a_failed_middle_stage_passes_the_earlier_order_on() {
        let h = Harness::new(2);
        let first = h.graph(&[(None, &[0], Act::Submit)], &[]);
        let middle = h.graph(&[(None, &[1], Act::Fail)], &[]);
        let last = h.graph(&[(None, &[1], Act::Submit)], &[]);
        let a = first.start(1, alive(), Vec::new()).unwrap();
        let edge = |from: QuantumRef| ExternalEdge {
            from,
            from_stage: StageId(0),
            to_stage: StageId(0),
            kind: Submission,
        };
        let b = middle.start(2, alive(), vec![edge(a)]).unwrap();
        let _ = last.start(3, alive(), vec![edge(b)]).unwrap();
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
        let first = h.graph(&[(None, &[0], Act::Submit)], &[]);
        let middle = h.graph(&[(None, &[], Act::Cpu)], &[]);
        let last = h.graph(&[(None, &[1], Act::Submit)], &[]);
        let a = first.start(1, alive(), Vec::new()).unwrap();
        let edge = |from: QuantumRef| ExternalEdge {
            from,
            from_stage: StageId(0),
            to_stage: StageId(0),
            kind: Submission,
        };
        let b = middle.start(2, alive(), vec![edge(a)]).unwrap();
        let _ = last.start(3, alive(), vec![edge(b)]).unwrap();
        h.pump();
        assert_eq!(h.ran_with(3, 0).unwrap().1, [(0, 1)]);
    }

    /// A stage that sets its own quantum's kill switch while it runs, then returns a host completion and has a
    /// completion-edge successor: Java's deferral keeps the quantum live until the host work ends.
    struct KillsThenDefers {
        kill: Arc<AtomicBool>,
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
            self.kill.store(true, Ordering::Release);
            Ok(Submitted {
                marker: None,
                completion: Some(Box::new(self.token.clone())),
            })
        }
    }

    #[test]
    fn a_halted_quantum_keeps_a_host_completion_that_feeds_a_completion_edge() {
        let h = Harness::new(1);
        let kill = alive();
        let token = Token::default();
        let mut spec = StageGraphSpec::new();
        for _ in 0..2 {
            spec.stage(StageSpec {
                name: "probe",
                ordered: None,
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
        let graph = StageGraph::new(spec, stages, h.runtime.clone(), move |q, outcome| {
            lock(&log).push(Event::Retired { q, outcome });
        })
        .unwrap();
        let _ = graph.start(1, kill, Vec::new());
        h.pump();
        assert_eq!(h.ran(1), [0]);
        assert!(
            h.retired(1).is_empty(),
            "the host completion is not ready: the quantum must not retire yet"
        );
        assert_eq!(h.abandoned(1), [], "nor quiesce");
        token.0.store(true, Ordering::Release);
        h.pump();
        assert_eq!(h.ran(1), [0], "nothing runs past a killed quantum");
        assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
        assert_eq!(h.abandoned(1), [1]);
    }

    /// The ordered lane the tests of a killed ordered stage put their completions on: one chain.
    const ORDERED: u64 = 0x0d3e;

    /// An ordered stage's completion is a chain entry, which a kill ends at once (its chain moves on), but the stage's
    /// device work may still use what the quantum holds: the quantum does not quiesce (no `abandoned` hook, no
    /// retirement) until that work is reached. Over a query-only lane (the marker) and a lane with control (the
    /// completion edge's retirement), with and without a host completion that never gets ready.
    #[test]
    fn a_killed_quantum_waits_for_its_ordered_stages_device_work_before_it_quiesces() {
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
                let graph = h.graph(
                    &[(Some(ORDERED), &[0], act), (None, &[0], Act::Submit)],
                    &[(0, 1, Completion)],
                );
                let kill = alive();
                let _ = graph.start(1, kill.clone(), Vec::new());
                h.pump();
                assert_eq!(h.ran(1), [0], "{case}");
                kill.store(true, Ordering::Release);
                h.pump();
                assert_eq!(
                    h.abandoned(1),
                    [],
                    "{case}: the device has not reached the ordered stage's work"
                );
                assert!(h.retired(1).is_empty(), "{case}");
                token.0.store(true, Ordering::Release);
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

    /// A stage that returned a host completion and no marker (a model request, a driver call polled on the host):
    /// a kill that comes before the work is ready does not run the `abandoned` hooks until it is, whether the stage's
    /// completion is a chain entry (ordered) or not.
    #[test]
    fn a_killed_quantum_waits_for_a_host_completion_with_no_marker_before_it_quiesces() {
        for ordered in [Some(ORDERED), None] {
            let h = Harness::new(1);
            let token = Token::default();
            let graph = h.graph(
                &[
                    (ordered, &[], Act::Host(token.clone())),
                    (None, &[0], Act::Submit),
                ],
                &[(0, 1, Completion)],
            );
            let kill = alive();
            let _ = graph.start(1, kill.clone(), Vec::new());
            h.pump();
            assert_eq!(h.ran(1), [0], "{ordered:?}");
            kill.store(true, Ordering::Release);
            h.pump();
            h.pump();
            assert_eq!(
                h.abandoned(1),
                [],
                "{ordered:?}: the host work is not ready"
            );
            assert!(h.retired(1).is_empty(), "{ordered:?}");
            token.0.store(true, Ordering::Release);
            h.pump();
            h.finish_lanes();
            h.pump();
            assert_eq!(h.abandoned(1), [1], "{ordered:?}: once it is ready");
            assert_eq!(h.retired(1), [QuantumOutcome::Killed], "{ordered:?}");
            assert_eq!(graph.live(), 0, "{ordered:?}");
        }
    }

    /// A kill of the chain's head still lets the next of its chain go at once (another quantum's completion on the same
    /// ordered lane, its work on another device lane): the killed quantum alone waits for its own work.
    #[test]
    fn a_killed_head_lets_its_chain_go_on_and_its_quantum_waits_for_its_own_work() {
        let h = Harness::fixed(2, |_| 0);
        let (first, second) = (Token::default(), Token::default());
        let a = h.graph(
            &[
                (Some(ORDERED), &[0], Act::Host(first.clone())),
                (None, &[0], Act::Submit),
            ],
            &[(0, 1, Completion)],
        );
        let b = h.graph(
            &[
                (Some(ORDERED), &[1], Act::Host(second.clone())),
                (None, &[1], Act::Submit),
            ],
            &[(0, 1, Completion)],
        );
        let kill = alive();
        let _ = a.start(1, kill.clone(), Vec::new());
        let _ = b.start(2, alive(), Vec::new());
        h.pump();
        assert_eq!((h.ran(1), h.ran(2)), (vec![0], vec![0]));
        kill.store(true, Ordering::Release);
        second.0.store(true, Ordering::Release);
        h.hands[1].reach(1);
        h.pump();
        assert_eq!(h.ran(2), [0, 1], "the next of the chain went out");
        assert_eq!(
            h.abandoned(1),
            [],
            "lane 0 has not reached the killed stage's work"
        );
        assert!(h.retired(1).is_empty());
        h.hands[0].reach(1);
        h.pump();
        assert_eq!(
            h.abandoned(1),
            [],
            "the killed stage's host completion is not ready"
        );
        first.0.store(true, Ordering::Release);
        h.pump();
        assert_eq!(h.abandoned(1), [1]);
        assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
        h.finish_lanes();
        h.pump();
        assert_eq!(h.retired(2), [QuantumOutcome::Completed]);
        assert_eq!(h.ran(1), [0]);
        assert_eq!(a.live() + b.live(), 0);
    }

    /// The kill comes after the quantum's completion became the head of its chain (the one before it went out).
    #[test]
    fn a_quantum_killed_once_its_completion_heads_the_chain_waits_for_its_device_work() {
        let h = Harness::new(1);
        let (first, second) = (Token::default(), Token::default());
        let graph = |token: &Token| {
            h.graph(
                &[
                    (Some(ORDERED), &[0], Act::Host(token.clone())),
                    (None, &[0], Act::Submit),
                ],
                &[(0, 1, Completion)],
            )
        };
        let (a, b) = (graph(&first), graph(&second));
        let kill = alive();
        let _ = a.start(1, alive(), Vec::new());
        let _ = b.start(2, kill.clone(), Vec::new());
        h.pump();
        assert_eq!((h.ran(1), h.ran(2)), (vec![0], vec![0]));
        // The first quantum's work (marker 1) is reached and its host completion ready: it goes out, and the second's
        // completion (marker 2) heads the chain.
        first.0.store(true, Ordering::Release);
        h.hands[0].reach(1);
        h.pump();
        assert_eq!(h.ran(1), [0, 1]);
        kill.store(true, Ordering::Release);
        h.pump();
        assert_eq!(h.abandoned(2), [], "marker 2 is not reached");
        assert!(h.retired(2).is_empty());
        h.hands[0].reach(2);
        h.pump();
        assert_eq!(h.abandoned(2), [], "its host completion is not ready");
        second.0.store(true, Ordering::Release);
        h.pump();
        assert_eq!(h.abandoned(2), [1]);
        assert_eq!(h.retired(2), [QuantumOutcome::Killed]);
        h.finish_lanes();
        h.pump();
        assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
        assert_eq!(h.ran(2), [0]);
        assert_eq!(a.live() + b.live(), 0);
    }

    /// Two ordered stages of one quantum queued in one chain: the kill ends both completions, and the quantum waits for
    /// the work of both.
    #[test]
    fn a_quantum_killed_with_two_ordered_stages_queued_waits_for_the_work_of_both() {
        let h = Harness::new(1);
        let tokens = (Token::default(), Token::default());
        let graph = h.graph(
            &[
                (Some(ORDERED), &[0], Act::Host(tokens.0.clone())),
                (Some(ORDERED), &[0], Act::Host(tokens.1.clone())),
                (None, &[0], Act::Submit),
            ],
            &[(0, 1, Submission), (1, 2, Completion)],
        );
        let kill = alive();
        let _ = graph.start(1, kill.clone(), Vec::new());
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
        tokens.0.0.store(true, Ordering::Release);
        h.pump();
        assert_eq!(
            h.abandoned(1),
            [],
            "the second host completion is not ready"
        );
        tokens.1.0.store(true, Ordering::Release);
        h.pump();
        assert_eq!(h.abandoned(1), [2]);
        assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
        assert_eq!(graph.live(), 0);
    }

    /// A stage that sets its own quantum's kill switch while it runs, then submits a marker on its lane (and a host
    /// completion that never gets ready, if it has one).
    struct KillsThenSubmits {
        kill: Arc<AtomicBool>,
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
            self.kill.store(true, Ordering::Release);
            let lane = cx.lane.expect("the stage names a lane");
            let hand = &self.hands[usize::from(lane.0)];
            Ok(Submitted {
                marker: Some(Marker::new(hand.id, lane, hand.submit())),
                completion: self
                    .host
                    .as_ref()
                    .map(|token| Box::new(token.clone()) as Box<dyn Ready>),
            })
        }
    }

    /// The kill is set inside the stage's run, so it submits to a halted quantum: its completion edge is never
    /// registered (no host completion), or its host completion is cancelled at once (ordered) or ends dead once it is
    /// ready (unordered). Either way the quantum waits for the marker before it quiesces.
    #[test]
    fn a_stage_that_submits_into_its_killed_quantum_holds_it_until_its_marker() {
        for ordered in [Some(ORDERED), None] {
            for host in [false, true] {
                let case = format!("ordered {}, host {host}", ordered.is_some());
                let h = Harness::new(1);
                let kill = alive();
                let token = Token::default();
                let mut spec = StageGraphSpec::new();
                spec.stage(StageSpec {
                    name: "kills",
                    ordered,
                    lanes: vec![LaneId(0)],
                });
                spec.stage(StageSpec {
                    name: "probe",
                    ordered: None,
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
                let graph = StageGraph::new(spec, stages, h.runtime.clone(), move |q, outcome| {
                    lock(&log).push(Event::Retired { q, outcome });
                })
                .unwrap();
                let _ = graph.start(1, kill, Vec::new());
                h.pump();
                assert_eq!(h.ran(1), [0], "{case}");
                assert_eq!(h.abandoned(1), [], "{case}: the marker is not reached");
                token.0.store(true, Ordering::Release);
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
    }

    /// A stage that returns a marker of a queue that is no lane of the pool, with a host completion.
    struct ForeignWithHost(Token);

    impl Stage<u64> for ForeignWithHost {
        fn run(&self, _: &u64, _: &StageCx<'_>) -> Result<Submitted, StageError> {
            Ok(Submitted {
                marker: Some(Marker::new(QueueId::next(), LaneId(0), 1)),
                completion: Some(Box::new(self.0.clone())),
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
            ordered: None,
            lanes: Vec::new(),
        });
        let log = h.log.clone();
        let graph = StageGraph::new(
            spec,
            vec![Arc::new(ForeignWithHost(token.clone())) as Arc<dyn Stage<u64>>],
            h.runtime.clone(),
            move |q, outcome| lock(&log).push(Event::Retired { q, outcome }),
        )
        .unwrap();
        let _ = graph.start(1, alive(), Vec::new());
        h.pump();
        assert!(
            h.retired(1).is_empty(),
            "the host completion still holds the quantum"
        );
        token.0.store(true, Ordering::Release);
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
        let earlier = small.graph(&[(None, &[0], Act::Submit)], &[]);
        let later = big.graph(&[(None, &[1], Act::Submit)], &[]);
        let a = earlier.start(1, alive(), Vec::new()).unwrap();
        let edge = ExternalEdge {
            from: a,
            from_stage: StageId(0),
            to_stage: StageId(0),
            kind: Submission,
        };
        let _ = later.start(2, alive(), vec![edge]).unwrap();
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
            &[
                (None, &[], Act::Cpu),
                (None, &[], Act::Fail),
                (None, &[], Act::Cpu),
            ],
            &[(0, 1, Submission), (1, 2, Submission)],
        );
        let _ = graph.start(1, alive(), Vec::new());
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
        KillThenPark(Arc<AtomicBool>, Arc<Mutex<Vec<Gate>>>),
        /// The first run answers `Held` with no gate taken.
        HeldWithoutGate,
        /// The first run sets the kill switch, takes the gate and fails it before it answers `Held`.
        KillThenFail(Arc<AtomicBool>),
        /// The first run sets the kill switch, takes the gate and drops it before it answers `Held`.
        KillThenDrop(Arc<AtomicBool>),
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
        /// The harness's stage sink: nothing is published there while a run goes on.
        sink: Arc<QueueIngestSink>,
    }

    impl Holds {
        fn new(h: &Harness, id: usize, act: HoldAct) -> Arc<Self> {
            Arc::new(Self {
                id,
                act,
                log: h.log.clone(),
                runs: AtomicU32::new(0),
                sink: h.sink.clone(),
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
                    assert_eq!(self.sink.size(), 0, "published while its run goes on");
                    return Err(StageError::Held);
                }
                HoldAct::ReleaseOnAThread if n == 0 => {
                    let gate = cx.hold();
                    let sink = self.sink.clone();
                    std::thread::spawn(move || {
                        gate.release();
                        assert_eq!(sink.size(), 0, "published while its run goes on");
                    })
                    .join()
                    .unwrap();
                    return Err(StageError::Held);
                }
                HoldAct::KillThenFail(kill) if n == 0 => {
                    kill.store(true, Ordering::Release);
                    cx.hold().fail(StageError::Corrupt("a bad packet".into()));
                    return Err(StageError::Held);
                }
                HoldAct::KillThenDrop(kill) if n == 0 => {
                    kill.store(true, Ordering::Release);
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
                    kill.store(true, Ordering::Release);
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

        fn abandoned(&self, q: &u64, _home: Option<&dyn DeviceQueue>) {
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
        let mut spec = StageGraphSpec::new();
        for _ in &stages {
            spec.stage(StageSpec {
                name: "g",
                ordered: None,
                lanes: vec![],
            });
        }
        for &(from, to) in edges {
            spec.edge(StageId(from), StageId(to), Submission).unwrap();
        }
        let log = h.log.clone();
        StageGraph::new(spec, stages, h.runtime.clone(), move |q, outcome| {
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
        assert_eq!(h.runtime.completions.pending(), 0, "nothing was registered");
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
        let _ = graph.start(1, alive(), Vec::new());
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
        assert_eq!(h.sink.size(), 1, "the release published the stage once");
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
            let _ = graph.start(1, alive(), Vec::new());
            assert!(h.pump_once(), "stage 0");
            assert!(
                h.pump_once(),
                "stage 1: takes its gate, releases it, returns Held"
            );
            assert_eq!(mid.runs(), 1);
            assert_eq!(h.sink.size(), 1, "published when run returned");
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
        let _ = graph.start(1, alive(), Vec::new());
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
            let _ = graph.start(1, alive(), Vec::new());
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
            let _ = graph.start(1, alive(), Vec::new());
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
        let kill = alive();
        let _ = graph.start(1, kill.clone(), Vec::new());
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
        let kill = alive();
        let mid = Holds::new(&h, 1, HoldAct::KillThenPark(kill.clone(), held.clone()));
        let graph = holding_chain(&h, mid.clone());
        let _ = graph.start(1, kill, Vec::new());
        h.pump();
        assert_eq!(graph.live(), 1);
        lock(&held).pop().unwrap().release();
        h.pump();
        assert_eq!(mid.runs(), 1);
        assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
        assert_eq!(h.abandoned(1), [1, 2]);
        assert_eq!(graph.live(), 0);
    }

    /// Once the quantum's kill switch is set, spending its gate any way (release, `fail`, drop) ends the quantum as killed,
    /// and the stage is abandoned once: the kill is noted whichever spend comes first.
    #[test]
    fn a_gate_taken_in_run_and_spent_after_a_kill_ends_the_quantum_as_killed() {
        for spend in ["release", "fail", "drop"] {
            let h = Harness::new(1);
            let held = gates();
            let mid = Holds::new(&h, 1, HoldAct::Park(1, held.clone()));
            let graph = holding_chain(&h, mid.clone());
            let kill = alive();
            let _ = graph.start(1, kill.clone(), Vec::new());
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
            let kill = alive();
            let act = if fail {
                HoldAct::KillThenFail(kill.clone())
            } else {
                HoldAct::KillThenDrop(kill.clone())
            };
            let mid = Holds::new(&h, 1, act);
            let graph = holding_chain(&h, mid.clone());
            let _ = graph.start(1, kill, Vec::new());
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
                &[(None, &[], Act::Cpu), (None, &[], Act::Cpu)],
                &[(0, 1, Submission)],
                &[GateAct::Pass, GateAct::Hold(held.clone())],
            );
            let kill = alive();
            let _ = graph.start(1, kill.clone(), Vec::new());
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
                        &[
                            (None, &[], Act::Cpu),
                            (None, &[], Act::Cpu),
                            (None, &[], Act::Cpu),
                        ],
                        &[(0, 1, Submission), (1, 2, Submission)],
                        &[GateAct::Pass, GateAct::Hold(held.clone())],
                    )
                };
                let _ = graph.start(1, alive(), Vec::new());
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

    /// A stage that took a gate and answered `Ok` has submitted device work and a host completion all the same: the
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
                    completion: Some(Box::new(self.token.clone())),
                })
            }
        }
        let h = Harness::new(1);
        let held = gates();
        let token = Token::default();
        let mut spec = StageGraphSpec::new();
        spec.stage(StageSpec {
            name: "g",
            ordered: None,
            lanes: vec![LaneId(0)],
        });
        let log = h.log.clone();
        let stage = TakesAndSubmits {
            hand: h.hands[0].clone(),
            token: token.clone(),
            gates: held.clone(),
        };
        let graph = StageGraph::new(
            spec,
            vec![Arc::new(stage) as Arc<dyn Stage<u64>>],
            h.runtime.clone(),
            move |q, outcome| lock(&log).push(Event::Retired { q, outcome }),
        )
        .unwrap();
        let _ = graph.start(1, alive(), Vec::new());
        h.pump();
        lock(&held).pop().unwrap().release();
        h.pump();
        assert!(
            h.retired(1).is_empty(),
            "its host completion is not ready: {:?}",
            h.retired(1)
        );
        token.0.store(true, Ordering::Release);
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
            let _ = graph.start(1, alive(), Vec::new());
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
            let _ = graph.start(1, alive(), Vec::new());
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
        let _ = graph.start(1, alive(), Vec::new());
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
        let _ = graph.start(1, alive(), Vec::new());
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

    /// A sink that refuses the stage when its gate is released: an unordered stage runs where it was released, the count is
    /// dropped. Released before `run` returns, that is where `run` returns.
    #[test]
    fn a_gate_taken_in_run_and_released_into_a_sink_that_refuses_the_stage_runs_it_in_place() {
        for before_return in [false, true] {
            let h = Harness::new(1);
            let sink = Arc::new(Refuses {
                inner: h.sink.clone(),
                refuse: AtomicBool::new(false),
            });
            let mut runtime = h.runtime.clone();
            runtime.stages = sink.clone();
            let held = gates();
            let act = if before_return {
                // Refuses from the moment the run starts, so the release at its end is refused.
                HoldAct::ReleaseAtOnce(1)
            } else {
                HoldAct::Park(1, held.clone())
            };
            let mid = Holds::new(&h, 1, act);
            let mut spec = StageGraphSpec::new();
            spec.stage(StageSpec {
                name: "g",
                ordered: None,
                lanes: vec![],
            });
            let log = h.log.clone();
            let graph = StageGraph::new(
                spec,
                vec![mid.clone() as Arc<dyn Stage<u64>>],
                runtime,
                move |q, outcome| {
                    lock(&log).push(Event::Retired { q, outcome });
                },
            )
            .unwrap();
            let _ = graph.start(1, alive(), Vec::new());
            if before_return {
                // The run asserts the sink is empty while it goes on; the sink refuses what is published at its end.
                sink.refuse.store(true, Ordering::Release);
            }
            h.pump();
            if !before_return {
                assert_eq!(mid.runs(), 1);
                sink.refuse.store(true, Ordering::Release);
                lock(&held).pop().unwrap().release();
            }
            assert_eq!(mid.runs(), 2, "ran again where the refusal was found");
            assert_eq!(h.retired(1), [QuantumOutcome::Completed]);
            assert_eq!(graph.live(), 0);
        }
    }

    /// An ordered stage cannot be run beside its sink: released into a sink that refuses it, the quantum fails and the
    /// count is dropped, as for a gate taken in `pass_gate`.
    #[test]
    fn a_gate_taken_in_run_by_an_ordered_stage_and_released_into_a_refusing_sink_fails_the_quantum()
    {
        let h = Harness::new(1);
        let sink = Arc::new(Refuses {
            inner: h.sink.clone(),
            refuse: AtomicBool::new(false),
        });
        let mut runtime = h.runtime.clone();
        runtime.stages = sink.clone();
        let held = gates();
        let mid = Holds::new(&h, 0, HoldAct::Park(1, held.clone()));
        let mut spec = StageGraphSpec::new();
        spec.stage(StageSpec {
            name: "g",
            ordered: Some(9),
            lanes: vec![],
        });
        let log = h.log.clone();
        let graph = StageGraph::new(
            spec,
            vec![mid.clone() as Arc<dyn Stage<u64>>],
            runtime,
            move |q, outcome| {
                lock(&log).push(Event::Retired { q, outcome });
            },
        )
        .unwrap();
        let _ = graph.start(1, alive(), Vec::new());
        h.pump();
        assert_eq!(mid.runs(), 1);
        sink.refuse.store(true, Ordering::Release);
        lock(&held).pop().unwrap().release();
        assert_eq!(mid.runs(), 1, "an ordered stage is not run beside its sink");
        assert!(matches!(
            &h.retired(1)[..],
            [QuantumOutcome::Failed {
                stage: StageId(0),
                ..
            }]
        ));
        assert_eq!(graph.live(), 0);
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
        let _ = graph.start(1, alive(), Vec::new());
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
            let _ = graph.start(round, alive(), Vec::new());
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

        type DeviceSeen = Arc<Mutex<Vec<(u64, StageId, Option<LaneId>, Vec<(u16, u64)>)>>>;

        struct DeviceStage {
            hands: Vec<Arc<HandLane>>,
            seen: DeviceSeen,
        }
        impl Stage<u64> for DeviceStage {
            fn run(&self, q: &u64, cx: &StageCx<'_>) -> Result<Submitted, StageError> {
                let waits = cx.waits.iter().map(|m| (m.lane.0, m.value)).collect();
                lock(&self.seen).push((*q, cx.stage, cx.lane, waits));
                let lane = cx.lane.expect("the stage names device lanes");
                let hand = &self.hands[usize::from(lane.0)];
                Ok(Submitted::marker(Marker::new(hand.id, lane, hand.submit())))
            }
        }

        // Fixed placement over 3 lanes: 65_536 % 3 == 1, whereas (65_536 as u16) % 3 == 0.
        let h = Harness::fixed(3, |stage| stage);
        let mut spec = StageGraphSpec::new();
        for i in 0..STAGES {
            let lanes = if i == 0 || i == SINK {
                vec![LaneId(0), LaneId(1), LaneId(2)]
            } else {
                Vec::new()
            };
            let id = spec.stage(StageSpec {
                name: if i == SINK { "sink" } else { "step" },
                ordered: None,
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
        let device: Arc<dyn Stage<u64>> = Arc::new(DeviceStage {
            hands: h.hands.clone(),
            seen: seen.clone(),
        });
        let mut impls: Vec<Arc<dyn Stage<u64>>> = vec![noop; STAGES];
        impls[0] = device.clone();
        impls[SINK] = device;
        let log = h.log.clone();
        let graph = StageGraph::new(spec, impls, h.runtime.clone(), move |q, outcome| {
            lock(&log).push(Event::Retired { q, outcome });
        })
        .unwrap();

        // q2's root (stage 0, LaneId(0)) waits on q1's sink (stage 65_536, LaneId(1)).
        let q1 = graph.start(1, alive(), Vec::new()).unwrap();
        let edge = ExternalEdge {
            from: q1.clone(),
            from_stage: StageId(SINK),
            to_stage: StageId(0),
            kind: Submission,
        };
        let q2 = graph.start(2, alive(), [edge]).unwrap();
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
            ordered: None,
            lanes: Vec::new(),
        });
        let b = spec.stage(StageSpec {
            name: "b",
            ordered: None,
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
        let upstream = h.graph(
            &[(None, &[], Act::Cpu), (None, &[], Act::Cpu)],
            &[(0, 1, Submission)],
        );
        let downstream = h.graph(&[(None, &[], Act::Cpu)], &[]);
        let up = upstream.start(1, alive(), Vec::new()).unwrap();

        let bad_to = downstream
            .start(
                99,
                alive(),
                [ExternalEdge {
                    from: up.clone(),
                    from_stage: StageId(0),
                    to_stage: StageId(1),
                    kind: Submission,
                }],
            )
            .unwrap_err();
        assert_eq!(bad_to.quantum, 99);
        assert_eq!(bad_to.error, GraphError::UnknownStage(StageId(1)));
        assert_eq!(downstream.live(), 0);

        let bad_from = downstream
            .start(
                100,
                alive(),
                [ExternalEdge {
                    from: up.clone(),
                    from_stage: StageId(2),
                    to_stage: StageId(0),
                    kind: Submission,
                }],
            )
            .unwrap_err();
        assert_eq!(bad_from.quantum, 100);
        assert_eq!(bad_from.error, GraphError::UnknownStage(StageId(2)));
        assert_eq!(downstream.live(), 0);

        // A valid edge followed by an invalid one rolls back the earlier pin cleanly.
        let rolled_back = downstream
            .start(
                101,
                alive(),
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
        let _ = downstream.start(2, alive(), Vec::new()).unwrap();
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
                ordered: None,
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
            fn abandoned(&self, _: &u64, _: Option<&dyn DeviceQueue>) {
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
                    ordered: None,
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
            let graph = StageGraph::new(make_spec(false), impls, h.runtime.clone(), move |q, o| {
                lock(&log).push(Event::Retired { q, outcome: o });
            })
            .unwrap();
            let _ = graph.start(1, alive(), Vec::new()).unwrap();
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
            let graph = StageGraph::new(make_spec(true), impls, h.runtime.clone(), move |q, o| {
                lock(&log).push(Event::Retired { q, outcome: o });
            })
            .unwrap();
            let _ = graph
                .start(1, Arc::new(AtomicBool::new(true)), Vec::new())
                .unwrap();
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
            let graph = StageGraph::new(make_spec(true), impls, h.runtime.clone(), move |q, o| {
                lock(&log).push(Event::Retired { q, outcome: o });
            })
            .unwrap();
            let _ = graph.start(1, alive(), Vec::new()).unwrap();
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
            }
        }

        fn abandoned(&self, q: &u64, _home: Option<&dyn DeviceQueue>) {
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
            }
        }

        fn abandoned(&self, q: &u64, _home: Option<&dyn DeviceQueue>) {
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
        stages: &[(Option<u64>, &[u16], Act, GateAct, Option<Arc<AtomicUsize>>)],
        edges: &[(usize, usize, EdgeKind)],
    ) -> Arc<StageGraph<u64>> {
        let mut spec = StageGraphSpec::new();
        let mut impls: Vec<Arc<dyn Stage<u64>>> = Vec::new();
        for (i, (ordered, lanes, act, gate, arrivals)) in stages.iter().enumerate() {
            spec.stage(StageSpec {
                name: "up",
                ordered: *ordered,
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
        StageGraph::new(spec, impls, h.runtime.clone(), move |q, outcome| {
            lock(&log).push(Event::Retired { q, outcome });
        })
        .unwrap()
    }

    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    fn build_downstream_check_graph(
        h: &Harness,
        stages: &[(Option<u64>, &[u16], Act, GateAct)],
        edges: &[(usize, usize, EdgeKind)],
        arrivals: &Arc<AtomicUsize>,
        expected_arrivals: usize,
        expected_completed_on_lane0: u64,
        premature: &Arc<AtomicUsize>,
        verified: &Arc<AtomicUsize>,
    ) -> Arc<StageGraph<u64>> {
        let mut spec = StageGraphSpec::new();
        let mut impls: Vec<Arc<dyn Stage<u64>>> = Vec::new();
        for (i, (ordered, lanes, act, gate)) in stages.iter().enumerate() {
            spec.stage(StageSpec {
                name: "down",
                ordered: *ordered,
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
        StageGraph::new(spec, impls, h.runtime.clone(), move |q, outcome| {
            lock(&log).push(Event::Retired { q, outcome });
        })
        .unwrap()
    }

    /// While an `ExternalEdge` targeting a quantum is still outstanding, none of that quantum's `Stage::abandoned`
    /// hooks run — whether the quantum is pre-killed, killed mid-flight, or fails in an earlier stage.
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
                    None,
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
                    (None, &[], Act::Cpu, GateAct::Pass),
                    (None, &[], Act::Cpu, GateAct::Pass),
                ],
                &[(0, 1, Submission)],
                &arrivals,
                1,
                0,
                &premature,
                &verified,
            );

            let u_ref = up.start(1, alive(), Vec::new()).unwrap();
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

            // Pre-killed quantum: stage 0 is skipped on kill, stage 1 waits on external edge.
            let _ = down
                .start(10, Arc::new(AtomicBool::new(true)), [edge_for_pre_killed])
                .unwrap();
            // Mid-flight killed quantum: stage 0 runs and submits, then kill switch is set before external edge arrives.
            let kill_mid = alive();
            let _ = down
                .start(20, kill_mid.clone(), [edge_for_mid_killed])
                .unwrap();

            h.pump();
            assert_eq!(h.ran(10), Vec::<usize>::new());
            assert_eq!(h.ran(20), vec![0]);

            kill_mid.store(true, Ordering::Release);
            h.pump();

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
                    None,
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
                    (None, &[], Act::Fail, GateAct::Pass),
                    (None, &[], Act::Cpu, GateAct::Pass),
                ],
                &[(0, 1, Submission)],
                &arrivals,
                1,
                0,
                &premature,
                &verified,
            );

            let u_ref = up.start(1, alive(), Vec::new()).unwrap();
            let edge = ExternalEdge {
                from: u_ref,
                from_stage: StageId(0),
                to_stage: StageId(1),
                kind: Submission,
            };
            let _ = down.start(30, alive(), [edge]).unwrap();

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

    /// `Stage::abandoned` runs strictly after the upstream external edge arrives — whether the upstream stage submits
    /// normally, is killed, or fails and is abandoned — and for `EdgeKind::Completion`, waits for upstream marker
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
                    None,
                    &[0],
                    Act::Submit,
                    GateAct::Hold(up_gates.clone()),
                    Some(arrivals.clone()),
                )],
                &[],
            );
            let down = build_downstream_check_graph(
                &h,
                &[(None, &[], Act::Cpu, GateAct::Pass)],
                &[],
                &arrivals,
                1,
                0,
                &premature,
                &verified,
            );

            let u_ref = up.start(1, alive(), Vec::new()).unwrap();
            let _ = down
                .start(
                    2,
                    Arc::new(AtomicBool::new(true)),
                    [ExternalEdge {
                        from: u_ref,
                        from_stage: StageId(0),
                        to_stage: StageId(0),
                        kind: Submission,
                    }],
                )
                .unwrap();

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
                &[(
                    None,
                    &[0],
                    Act::Submit,
                    GateAct::Pass,
                    Some(arrivals.clone()),
                )],
                &[],
            );
            let down = build_downstream_check_graph(
                &h,
                &[
                    (None, &[], Act::Fail, GateAct::Hold(down_gates.clone())),
                    (None, &[], Act::Cpu, GateAct::Pass),
                ],
                &[(0, 1, Submission)],
                &arrivals,
                1,
                1,
                &premature,
                &verified,
            );

            let u_ref = up.start(1, alive(), Vec::new()).unwrap();
            let _ = down
                .start(
                    2,
                    alive(),
                    [ExternalEdge {
                        from: u_ref,
                        from_stage: StageId(0),
                        to_stage: StageId(1),
                        kind: Completion,
                    }],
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
        // `Completions::reap` cancels the marker frame immediately so `abandoned` runs after upstream submission
        // without waiting for the unreached upstream marker (while retirement still covers that marker).
        {
            let h = Harness::new(1);
            let arrivals = Arc::new(AtomicUsize::new(0));
            let premature = Arc::new(AtomicUsize::new(0));
            let verified = Arc::new(AtomicUsize::new(0));

            let up = build_upstream_graph(
                &h,
                &[(
                    None,
                    &[0],
                    Act::Submit,
                    GateAct::Pass,
                    Some(arrivals.clone()),
                )],
                &[],
            );
            let down = build_downstream_check_graph(
                &h,
                &[
                    (None, &[], Act::Cpu, GateAct::Pass),
                    (None, &[], Act::Cpu, GateAct::Pass),
                ],
                &[(0, 1, Submission)],
                &arrivals,
                1,
                0,
                &premature,
                &verified,
            );

            let u_ref = up.start(1, alive(), Vec::new()).unwrap();
            let kill_down = alive();
            let _ = down
                .start(
                    2,
                    kill_down.clone(),
                    [ExternalEdge {
                        from: u_ref,
                        from_stage: StageId(0),
                        to_stage: StageId(1),
                        kind: Completion,
                    }],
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
                    None,
                    &[0],
                    Act::Submit,
                    GateAct::Hold(up_gates.clone()),
                    Some(arrivals.clone()),
                )],
                &[],
            );
            let down = build_downstream_check_graph(
                &h,
                &[(None, &[], Act::Cpu, GateAct::Pass)],
                &[],
                &arrivals,
                1,
                0,
                &premature,
                &verified,
            );

            let u_ref = up.start(1, alive(), Vec::new()).unwrap();
            let _ = down
                .start(
                    2,
                    Arc::new(AtomicBool::new(true)),
                    [ExternalEdge {
                        from: u_ref,
                        from_stage: StageId(0),
                        to_stage: StageId(0),
                        kind: Completion,
                    }],
                )
                .unwrap();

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
                    None,
                    &[],
                    Act::Cpu,
                    GateAct::Hold(up_gates.clone()),
                    Some(arrivals.clone()),
                )],
                &[],
            );
            let down = build_downstream_check_graph(
                &h,
                &[(None, &[], Act::Cpu, GateAct::Pass)],
                &[],
                &arrivals,
                1,
                0,
                &premature,
                &verified,
            );

            let kill_up = Arc::new(AtomicBool::new(true));
            let u_ref = up.start(1, kill_up, Vec::new()).unwrap();
            let _ = down
                .start(
                    2,
                    Arc::new(AtomicBool::new(true)),
                    [ExternalEdge {
                        from: u_ref,
                        from_stage: StageId(0),
                        to_stage: StageId(0),
                        kind: Submission,
                    }],
                )
                .unwrap();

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
                    (None, &[], Act::Fail, GateAct::Hold(up_gates.clone()), None),
                    (None, &[], Act::Cpu, GateAct::Pass, Some(arrivals.clone())),
                ],
                &[(0, 1, Submission)],
            );
            let down = build_downstream_check_graph(
                &h,
                &[(None, &[], Act::Cpu, GateAct::Pass)],
                &[],
                &arrivals,
                1,
                0,
                &premature,
                &verified,
            );

            let u_ref = up.start(1, alive(), Vec::new()).unwrap();
            let _ = down
                .start(
                    2,
                    Arc::new(AtomicBool::new(true)),
                    [ExternalEdge {
                        from: u_ref,
                        from_stage: StageId(1),
                        to_stage: StageId(0),
                        kind: Submission,
                    }],
                )
                .unwrap();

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
                None,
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
                None,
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
                None,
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
                (None, &[], Act::Cpu, GateAct::Pass),
                (None, &[], Act::Cpu, GateAct::Pass),
                (None, &[], Act::Cpu, GateAct::Pass),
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
                (None, &[], Act::Fail, GateAct::Pass),
                (None, &[], Act::Cpu, GateAct::Pass),
                (None, &[], Act::Cpu, GateAct::Pass),
            ],
            &[(0, 1, Submission), (1, 2, Submission)],
            &arrivals,
            3,
            0,
            &premature,
            &verified,
        );

        let r0 = up_submit.start(1, alive(), Vec::new()).unwrap();
        let r1 = up_killed
            .start(2, Arc::new(AtomicBool::new(true)), Vec::new())
            .unwrap();
        let r2 = up_failed.start(3, alive(), Vec::new()).unwrap();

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

        let _ = down_killed
            .start(10, Arc::new(AtomicBool::new(true)), make_edges())
            .unwrap();
        let _ = down_failed.start(20, alive(), make_edges()).unwrap();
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
        let stage_defs: Vec<(Option<u64>, &[u16], Act)> = (0..STAGES)
            .map(|_| (None, &[0u16, 1][..], Act::Submit))
            .collect();
        let graph = h.graph(&stage_defs, &[]);

        // Quantum 1 runs with no external edges.
        let q1 = graph.start(1, alive(), Vec::new()).unwrap();
        h.pump();
        assert_eq!(graph.core.ext_visits.load(Ordering::Relaxed), 0);

        // Exercise rollback of `stage_lists` when a later edge in `start` has an unknown stage.
        let bad = graph.start(
            99,
            alive(),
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
        let q2 = graph.start(2, alive(), edges).unwrap();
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
                alive(),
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

        fn abandoned(&self, q: &u64, home: Option<&(dyn DeviceQueue + 'static)>) {
            lock(&self.homes).push((*q, home.map(DeviceQueue::id)));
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

        fn abandoned(&self, q: &u64, home: Option<&(dyn DeviceQueue + 'static)>) {
            lock(&self.homes).push((*q, home.map(DeviceQueue::id)));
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
        let mut spec = StageGraphSpec::new();
        for lanes in lane_specs {
            spec.stage(StageSpec {
                name: "probe",
                ordered: None,
                lanes: lanes.iter().map(|&l| LaneId(l)).collect(),
            });
        }
        for &(from, to, kind) in edges {
            spec.edge(StageId(from), StageId(to), kind).unwrap();
        }
        let log = h.log.clone();
        StageGraph::new(spec, stages, h.runtime.clone(), move |q, outcome| {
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
        // armed on home.
        let _ = graph
            .start(1, Arc::new(AtomicBool::new(true)), Vec::new())
            .unwrap();
        h.pump();
        assert_eq!(h.abandoned(1), [0, 1]);
        assert_eq!(*lock(&homes0), [(1, None)]);
        assert_eq!(*lock(&homes1), [(1, None)]);
        assert_eq!(h.hands[0].armed(), 0);
        assert!(lock(&h.hands[0].awaits).is_empty());
        assert_eq!(h.retired(1), [QuantumOutcome::Killed]);
        assert_eq!(graph.live(), 0);

        // Same with a QuantumRef held past quiesce: dropping it concludes via a pooled Retire frame
        // without arming any retirement on home.
        let hold = graph
            .start(2, Arc::new(AtomicBool::new(true)), Vec::new())
            .unwrap();
        h.pump();
        assert_eq!(h.abandoned(2), [0, 1]);
        assert_eq!(*lock(&homes0), [(1, None), (2, None)]);
        assert_eq!(*lock(&homes1), [(1, None), (2, None)]);
        assert_eq!(h.hands[0].armed(), 0);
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
        let _ = graph
            .start(1, Arc::new(AtomicBool::new(true)), Vec::new())
            .unwrap();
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
        let _ = graph
            .start(1, Arc::new(AtomicBool::new(true)), Vec::new())
            .unwrap();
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
        let _ = graph.start(1, alive(), Vec::new()).unwrap();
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
        let kill = alive();
        let _ = graph2.start(1, kill.clone(), Vec::new()).unwrap();
        h2.pump();
        kill.store(true, Ordering::Release);
        h2.pump();
        token.0.store(true, Ordering::Release);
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
        let (q2_stage, _) =
            default_track_stage(&h, 0, Act::Submit, GateAct::Hold(held_gates.clone()));
        let g2 = custom_graph(&h, &[&[1]], vec![q2_stage], &[]);

        let q1 = g1
            .start(1, Arc::new(AtomicBool::new(true)), Vec::new())
            .unwrap();
        let q2 = g2
            .start(
                2,
                alive(),
                [ExternalEdge {
                    from: q1.clone(),
                    from_stage: StageId(0),
                    to_stage: StageId(0),
                    kind: EdgeKind::Submission,
                }],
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
        let _ = graph.start(1, alive(), Vec::new()).unwrap();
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
        let _ = graph
            .start(2, Arc::new(AtomicBool::new(true)), Vec::new())
            .unwrap();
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

        let _ = graph
            .start(1, Arc::new(AtomicBool::new(true)), Vec::new())
            .unwrap();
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
            ordered: None,
            lanes: vec![],
        });
        let u1 = spec.stage(StageSpec {
            name: "u1",
            ordered: None,
            lanes: vec![],
        });
        let o0 = spec.stage(StageSpec {
            name: "o0",
            ordered: Some(0x11),
            lanes: vec![],
        });

        assert_eq!(spec.routing_policy(u0), Some(RoutingPolicy::Anywhere));
        assert_eq!(spec.routing_policy(u1), Some(RoutingPolicy::Anywhere));
        assert_eq!(spec.routing_policy(o0), Some(RoutingPolicy::Anywhere));
        assert_eq!(spec.routing_policy(StageId(3)), None);
        assert_eq!(spec.routing_policy(StageId(usize::MAX)), None);

        spec.set_routing_policy(u0, RoutingPolicy::CacheLocal)
            .unwrap()
            .set_routing_policy(u1, RoutingPolicy::SocketLocal)
            .unwrap()
            .set_routing_policy(o0, RoutingPolicy::Anywhere)
            .unwrap();
        assert_eq!(spec.routing_policy(u0), Some(RoutingPolicy::CacheLocal));
        assert_eq!(spec.routing_policy(u1), Some(RoutingPolicy::SocketLocal));
        assert_eq!(spec.routing_policy(o0), Some(RoutingPolicy::Anywhere));

        for bad_id in [StageId(3), StageId(usize::MAX)] {
            assert_eq!(
                spec.set_routing_policy(bad_id, RoutingPolicy::CacheLocal)
                    .unwrap_err(),
                GraphError::UnknownStage(bad_id)
            );
        }
        assert_eq!(spec.routing_policy(u0), Some(RoutingPolicy::CacheLocal));
        assert_eq!(spec.routing_policy(u1), Some(RoutingPolicy::SocketLocal));
        assert_eq!(spec.routing_policy(o0), Some(RoutingPolicy::Anywhere));

        for policy in [RoutingPolicy::CacheLocal, RoutingPolicy::SocketLocal] {
            let err = spec.set_routing_policy(o0, policy).unwrap_err();
            assert_eq!(err, GraphError::OrderedRoutingPolicy { stage: o0, policy });
            let msg = err.to_string();
            assert!(
                msg.contains(&o0.0.to_string()),
                "display must name stage index: {msg}"
            );
            assert!(
                msg.contains(&format!("{policy:?}")),
                "display must name policy: {msg}"
            );
            assert_eq!(
                spec.routing_policy(o0),
                Some(RoutingPolicy::Anywhere),
                "refusal must leave the spec unchanged"
            );
        }
        assert_eq!(spec.validate(), Ok(()));

        // Structural invariant in Topology::of: validate() and StageGraph::new() refuse an ordered
        // stage with a non-Anywhere policy even if spec fields are constructed directly.
        let harness = Harness::new(1);
        for policy in [RoutingPolicy::CacheLocal, RoutingPolicy::SocketLocal] {
            let mut invalid = spec.clone();
            invalid.routing[o0.0] = policy;
            let expected = GraphError::OrderedRoutingPolicy { stage: o0, policy };
            assert_eq!(invalid.validate(), Err(expected.clone()));
            let impls: Vec<Arc<dyn Stage<u64>>> = (0..3)
                .map(|i| {
                    Arc::new(Named(
                        i,
                        Probe {
                            act: Act::Cpu,
                            gate: GateAct::Pass,
                            log: harness.log.clone(),
                            hands: harness.hands.clone(),
                        },
                    )) as Arc<dyn Stage<u64>>
                })
                .collect();
            let err = StageGraph::<u64>::new(invalid, impls, harness.runtime.clone(), |_, _| {})
                .unwrap_err();
            assert_eq!(err, expected);
        }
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

        #[derive(Default)]
        struct RecordingSink {
            frames: Mutex<VecDeque<FrameBox>>,
            headers: Mutex<Vec<RecordedHeader>>,
        }

        impl RecordingSink {
            fn pop(&self) -> Option<FrameBox> {
                lock(&self.frames).pop_front()
            }

            fn take_headers(&self) -> Vec<RecordedHeader> {
                std::mem::take(&mut *lock(&self.headers))
            }
        }

        impl FrameSink for RecordingSink {
            fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
                lock(&self.headers).push(RecordedHeader::from_frame(&frame));
                lock(&self.frames).push_back(frame);
                Ok(())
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
        let pool = Arc::new(LanePool::new(vec![lane0.clone() as Arc<dyn DeviceQueue>]));
        let completions = Completions::new(&pool);
        let sink = Arc::new(RecordingSink::default());
        let runtime = GraphRuntime {
            stages: sink.clone(),
            completions: completions.clone(),
            lanes: pool.clone(),
            retries: Arc::default(),
            retry_backstop: Duration::from_secs(60),
        };

        // Graph 1: default unordered root (s0), ordered root (s1), CacheLocal retry successor (s2),
        // SocketLocal pass_gate-held successor (s3), CacheLocal run-held successor (s4),
        // SocketLocal successor (s5).
        let mut spec = StageGraphSpec::new();
        let s0 = spec.stage(StageSpec {
            name: "default-root",
            ordered: None,
            lanes: vec![],
        });
        let s1 = spec.stage(StageSpec {
            name: "ordered-root",
            ordered: Some(0xBEEF),
            lanes: vec![],
        });
        let s2 = spec.stage(StageSpec {
            name: "retry-cache-local",
            ordered: None,
            lanes: vec![LaneId(0)],
        });
        let s3 = spec.stage(StageSpec {
            name: "gate-socket-local",
            ordered: None,
            lanes: vec![],
        });
        let s4 = spec.stage(StageSpec {
            name: "run-hold-cache-local",
            ordered: None,
            lanes: vec![],
        });
        let s5 = spec.stage(StageSpec {
            name: "tail-socket-local",
            ordered: None,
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
        let graph = StageGraph::<u64>::new(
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

        let qref = graph.start(1, alive(), Vec::new()).unwrap();
        drop(qref);

        // Roots s0 (default Anywhere) and s1 (ordered 0xBEEF) were offered.
        let root_headers = sink.take_headers();
        assert_eq!(root_headers.len(), 2);
        assert!(!root_headers[0].ordered);
        assert_eq!(root_headers[0].policy, RoutingPolicy::Anywhere);
        assert_eq!(root_headers[0].origin, None);
        assert!(root_headers[1].ordered);
        assert_eq!(root_headers[1].id_hash, 0xBEEF);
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

        // Run s2: returns Retry, scheduling an internal Kind::Retry frame on completions.
        run_frame(sink.pop().unwrap());
        assert!(sink.take_headers().is_empty());
        // Advance lane 0 with an unrelated submission (marker 1) so the retry wakes while s2's
        // subsequent submission gets marker 2 (unreached until `lane0.finish()`).
        assert_eq!(lane0.submit(), 1);
        lane0.reach(1);
        completions.reap();
        let mut retry_frame = None;
        completions.pull(&mut |f| retry_frame = Some(f), &mut |_| false, 1);
        let retry_frame = retry_frame.expect("retry wake frame must be emitted");
        let retry_hdr = RecordedHeader::from_frame(&retry_frame);
        assert!(!retry_hdr.ordered);
        assert_eq!(retry_hdr.policy, RoutingPolicy::Anywhere);
        assert_eq!(retry_hdr.origin, None);

        // Run Kind::Retry -> retry_woke re-offers s2 with CacheLocal.
        run_frame(retry_frame);
        let s2_retry = sink.take_headers();
        assert_eq!(s2_retry.len(), 1);
        assert!(!s2_retry[0].ordered);
        assert_eq!(s2_retry[0].policy, RoutingPolicy::CacheLocal);
        assert_origin(s2_retry[0].origin, "s2 retry re-offer");

        // Run s2 second attempt -> submits on lane 0 and arrives at s3, which holds its pass_gate.
        run_frame(sink.pop().unwrap());
        assert!(sink.take_headers().is_empty());
        let gate3 = lock(&pass_gate_stage.gate)
            .take()
            .expect("s3 must hold its gate");
        // Release s3 gate -> publish_or_run offers s3 with SocketLocal.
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
        // Release s4 gate -> publish_or_run re-offers s4 with CacheLocal.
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

        // Run s5 -> arms Kind::Boundary on completions (must stay Anywhere / origin None).
        run_frame(sink.pop().unwrap());
        lane0.finish();
        completions.reap();
        let mut boundary_frame = None;
        completions.pull(&mut |f| boundary_frame = Some(f), &mut |_| false, 1);
        let boundary_frame = boundary_frame.expect("boundary frame must be emitted");
        let boundary_hdr = RecordedHeader::from_frame(&boundary_frame);
        assert!(!boundary_hdr.ordered);
        assert_eq!(boundary_hdr.policy, RoutingPolicy::Anywhere);
        assert_eq!(boundary_hdr.origin, None);
        run_frame(boundary_frame);

        assert_eq!(*lock(&retired), [(1, QuantumOutcome::Completed)]);
        assert_eq!(graph.live(), 0);

        // Graph 2: lane-less CacheLocal stage followed by a held QuantumRef drop so Kind::Retire
        // is offered to the stage sink; also verify pooled frames clear origin/policy on reuse.
        let mut spec2 = StageGraphSpec::new();
        let a = spec2.stage(StageSpec {
            name: "a",
            ordered: None,
            lanes: vec![],
        });
        let b = spec2.stage(StageSpec {
            name: "b",
            ordered: None,
            lanes: vec![],
        });
        spec2
            .set_routing_policy(a, RoutingPolicy::CacheLocal)
            .unwrap()
            .edge(a, b, Submission)
            .unwrap();
        let retired2 = Arc::new(Mutex::new(Vec::new()));
        let retired2_cb = retired2.clone();
        let graph2 = StageGraph::<u64>::new(
            spec2,
            vec![Arc::new(CpuStage), Arc::new(CpuStage)],
            GraphRuntime {
                stages: sink.clone(),
                completions: completions.clone(),
                lanes: pool,
                retries: Arc::default(),
                retry_backstop: Duration::from_secs(60),
            },
            move |q, outcome| lock(&retired2_cb).push((q, outcome)),
        )
        .unwrap();

        let hold_ref = graph2.start(2, alive(), Vec::new()).unwrap();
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
}
