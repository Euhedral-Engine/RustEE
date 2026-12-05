//! Static stage DAGs run per quantum, with submission, completion and external edges
//! (the upstream Java `StageGraph`).
//!
//! A started quantum is a pooled `Run`: the state of one quantum, recycled when the quantum retires, as the graph's
//! frames are recycled through their pool. With reuse on, after warm-up a quantum allocates nothing and takes no lock of
//! its own, except that a start whose pool take meets a concurrent take or return allocates a run instead (the pools are queues whose consumer claim is
//! a single try-claim, never retried or waited on):
//!
//! - **The quantum, the cause, the markers** are plain fields of the run, handed from one stage to the next by the
//!   counts that order the run's phases (the Java fields written before a volatile count and read after it).
//! - **The first cause** of a quantum not completing is set by one compare-and-swap (Java `failure.compareAndSet`).
//! - **A stage's output markers** are written by the stage and read by its successors after their final arrival
//!   (Java's plain `marker` and `lane`); a stage merges its inputs from its predecessors when it runs.
//! - **External edges** wait on a closable stack per stage (Java `StageFrame.externals`), sealed `Delivered` when the
//!   stage submitted and `Abandoned` when its quantum quiesced without it. Each external edge also holds one live count on
//!   its target quantum from [`StageGraph::start`] until it arrives -- or, for an [`EdgeKind::Completion`] edge with
//!   upstream markers whose target is unhalted at arrival, until its killable marker frames finish (waiting for marker
//!   completion while the target is unkilled; once it is killed mid-flight, its killable marker frame is released only
//!   when it reaches the top of its lane's heap, behind any lower marker held by a frame with no kill flag; a target
//!   already halted at arrival skips marker frames altogether) -- so none
//!   of the target quantum's [`Stage::abandoned`] hooks run while any incoming external edge is still outstanding --
//!   even after a kill or early stage failure (see [`Stage::abandoned`] and [`ExternalEdge`] for the derivation from
//!   `euhedral-core` and `euhedral-data-structures` guarantees).
//! - **The retirement boundary** is the latest marker per used lane (Java `usedLanes`). With lanes that can be controlled
//!   it is Java's `quiesce`: the other lanes join the retire lane on the timeline and one retirement armed there ends the
//!   quantum (the retire lane is a lane the quantum used: its home lane when it used that, else the lowest it used with
//!   control, and always the home lane when an `abandoned` hook of a stage that names a lane and returns `true` from
//!   [`Stage::abandoned_may_enqueue`] runs, since the hook may enqueue there) (a [`RetireSlot`]: the timeline's
//!   retire callback only marks the wait done: the quantum's frame waits in the work pool's heap, and a timeline declared dead by the graph's health check releases it as failed); over a query-only lane it is one completion per lane. A
//!   host completion that no edge consumes holds a live count until it is done (Java `deferral`). A host completion is
//!   made with [`HostCompletion::new`]: the stage gives the paired [`HostFire`] to its host work, which fires it when
//!   done. A killed quantum
//!   holds for everything it started, so that no `abandoned` hook runs, and nothing it holds is let go, under work that
//!   may still use it: a completion waiting for its retirement is released when the timeline has retired it (or the timeline is declared dead), and the
//!   graph then waits for the host completion to fire; when the
//!   last frame of a killed quantum ends, the quantum waits for the latest marker of each lane it used, whichever
//!   stage submitted it and whether or not the stage had a completion, before it quiesces (`hold_killed_work`).
//! - **The conclude rule.** A quantum *touches a lane* when one of its stages submitted a marker, a marker was recorded
//!   for it (an external edge brought one, or a later quantum's stage that used it submitted one), or the
//!   [`Stage::abandoned`] hook of a stage that names a lane and returns `true` from [`Stage::abandoned_may_enqueue`]
//!   ran on a home lane that can arm a retirement. A quantum that
//!   touches a lane concludes in the frame of its retirement (or of its last lane's completion). A quantum that
//!   touches none has no timeline work to retire, and concludes (runs the `retired` hooks, calls `retire`, returns its
//!   run to the pool) where its last hold goes:
//!   - **in its own last frame** when that frame drops the last live count and nothing else holds the quantum: the
//!     frame that ends its last stage, its last host completion or its last external edge's marker, or the frame that
//!     abandons its stages. Its frames are then its stages' and its completions' frames;
//!   - **in one pooled `Retire` frame** when the last hold goes anywhere else: a dropped [`QuantumRef`], a later
//!     quantum's stage releasing its pin, a gate failed from outside, the arrival of an external edge, or a drop inside
//!     another quantum's `retire`. `retire` runs on the thread that took that frame, never inside the call that
//!     dropped the hold, so a `retire` that panics or drops further references stays on its own frame and a chain of
//!     quanta that hold one another concludes one frame at a time. A frame a completed graph refuses goes to the dead-letter
//!     handle, else it is stranded: nothing ends the quantum on it.
//! - **A `retire` that panics.** Java's `conclude` catches it and records it on the quantum. Here the outcome is
//!   `retire`'s argument, so the quantum has concluded (its run is pooled again and its counts are dropped) when the
//!   panic leaves it, and the panic is rethrown to the executor that ran the frame that concluded the quantum.
//! - **A frame that is lost.** A frame dropped without running its lifecycle runs no lifecycle method. Every frame of a quantum that holds
//!   one of its live counts holds it through a token whose drop fails the quantum and ends the frame's work, so the quantum still
//!   retires.

#![allow(
    unsafe_code,
    reason = "a run's plain fields are handed from stage to stage by its counts, and external edges are the later quantum's own pooled nodes on an intrusive stack"
)]

use euhedral_data_structures::atomics::thread_random;
use euhedral_data_structures::pool::{PoolCapacityError, PoolRecycler, SharedPool};
use euhedral_data_structures::queues::queue_utils::unsigned_multiply_high;
use euhedral_data_structures::sync::{HotScope, Link, Linked, Owned, Sealed, TakeAllStack};
use std::collections::VecDeque;
use std::fmt;
use std::mem;
use std::num::NonZeroUsize;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::ptr::NonNull;
use std::sync::atomic::AtomicBool;
use std::sync::{Arc, Weak};
use std::time::{Duration, Instant};

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::flow_control::RoutingPolicy;
use euhedral_core::frames::{FrameError, FrameHeader, NextStep, StepFrame, Stepper, TypedFrame};
use euhedral_core::generics::{FrameSink, LatticeSource};
use euhedral_core::impls::{FrameFactory, Recycler};
use euhedral_core::ingest::DeadLetterHandle;
use euhedral_hardware_utils::affinity;

use crate::clock::Clock;
use crate::graph_work_pool::GraphWorkPool;
use crate::host_completion::HostCell;
pub use crate::host_completion::{HostCompletion, HostFire};
use crate::lanes::{LaneId, LanePool, Marker, Timeline};
use crate::retire_slot::RetireSlot;
use crate::sync::{AtomicU64, AtomicUsize, Ordering};
use crate::work_pool::{DEFAULT_CHUNK, Deferrable, Wait as PoolWait, WorkPool, WorkPoolSpec};

/// A stage's index in its [`StageGraphSpec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct StageId(pub usize);

/// When an edge is satisfied.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EdgeKind {
    /// When the predecessor *submitted*. The successor orders itself behind the predecessor's
    /// marker on the timeline (a wait in its own submission), so the host never waits.
    Submission,
    /// When the predecessor's work *completed* (its marker reached, or its completion ready). For successors that need the result on the host.
    Completion,
}

/// One stage of a graph.
#[derive(Clone, Debug)]
pub struct StageSpec {
    pub name: &'static str,
    /// The lanes able to run the stage's work; empty for a CPU-only stage (Java `host()`): it submits nothing
    /// to a lane and records no marker, and a quantum of such stages alone has no timeline work to retire (the conclude
    /// rule in the module documentation).
    pub lanes: Vec<LaneId>,
}

/// How a stage picks one of its allowed lanes when it continues none (and, for `Fixed`, whatever it continues).
#[derive(Clone, Copy, Debug, Default)]
pub enum Placement {
    /// A random allowed lane from a per-thread generator: independent frames spread over many timeline orderings and the
    /// workers that submit them rarely share one, with no shared counter to contend on.
    #[default]
    Random,
    /// The lane is a function of the stage: `allowed[f(stage) % allowed.len()]`, whichever thread asks and in whatever
    /// order, and it overrides the continued lane too (a test placement). Deterministic under any number of workers.
    Fixed(fn(usize) -> usize),
}

/// The shape of a graph: stages, per-stage routing policies, and edges, validated once (acyclic,
/// ids in range) and reused for every quantum.
#[derive(Clone, Debug)]
pub struct StageGraphSpec {
    stages: Vec<StageSpec>,
    routing: Vec<RoutingPolicy>,
    edges: Vec<(StageId, StageId, EdgeKind)>,
    pooled_runs: usize,
    pooled_frames: usize,
    chunk_size: usize,
    health_check: Option<HealthCheck>,
    placement: Placement,
    reserved_lanes: Vec<LaneId>,
}

/// The user's health check of a graph's timeline.
#[derive(Clone)]
struct HealthCheck(Arc<dyn Fn(usize) + Send + Sync>);

impl fmt::Debug for HealthCheck {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("HealthCheck")
    }
}

impl Default for StageGraphSpec {
    fn default() -> Self {
        Self {
            stages: Vec::new(),
            routing: Vec::new(),
            edges: Vec::new(),
            pooled_runs: DEFAULT_POOLED_RUNS,
            pooled_frames: DEFAULT_POOLED_FRAMES,
            chunk_size: DEFAULT_CHUNK,
            health_check: None,
            placement: Placement::default(),
            reserved_lanes: Vec::new(),
        }
    }
}

impl StageGraphSpec {
    pub fn new() -> Self {
        Self::default()
    }

    /// Sets how many quanta the graph keeps for reuse (default 256; 16 under Miri; 0 turns reuse off). A larger value
    /// keeps more finished quanta for the next start; a smaller one returns the rest to the allocator.
    /// [`StageGraph::new`] refuses a value above 2^29 with [`GraphError::RunCapacity`]. A very large value reserves
    /// that memory up front.
    pub fn set_pooled_runs(&mut self, runs: usize) -> &mut Self {
        self.pooled_runs = runs;
        self
    }

    /// Sets how many frames the graph's work pool keeps for reuse (default 4096; 64 under Miri; 0 turns reuse off). A
    /// larger value keeps more frames for the next publish; a smaller one returns the rest to the allocator.
    /// [`StageGraph::new`] refuses a value above 2^29 with [`GraphError::Pool`]. A very large value reserves that
    /// memory up front.
    pub fn set_pooled_frames(&mut self, frames: usize) -> &mut Self {
        self.pooled_frames = frames;
        self
    }

    /// Sets the frames per queue chunk of the graph's work pool, rounded up to a power of two (default 1024; 64 under
    /// Miri). A larger chunk allocates less often as a backlog grows; a smaller one holds less memory per partition.
    /// The chunk is rounded up to a power of two, with a minimum of 2. A very large value reserves that memory up front.
    /// [`StageGraph::new`] refuses 0 and a value above 2^30 with [`GraphError::Pool`].
    pub fn set_chunk_size(&mut self, frames: usize) -> &mut Self {
        self.chunk_size = frames;
        self
    }

    /// Sets the graph's health check: your test of whether the timeline failed. A worker calls it with the partition
    /// index each time it asks the graph for work, also while the only quanta left wait for the timeline, so keep it
    /// short and never block in it. When the timeline has failed, call
    /// [`LanePool::declare_dead`](crate::LanePool::declare_dead) on the graph's pool: every quantum waiting for the
    /// timeline then ends [`QuantumOutcome::TimelineFailed`] and retires. Without a check, a quantum behind a failed timeline
    /// never retires. Thread safe: partitions call it in parallel, so it must be `Send + Sync`.
    pub fn set_health_check(&mut self, check: impl Fn(usize) + Send + Sync + 'static) -> &mut Self {
        self.health_check = Some(HealthCheck(Arc::new(check)));
        self
    }

    /// Sets how a stage picks a lane when it continues none (default [`Placement::Random`]).
    pub fn set_placement(&mut self, placement: Placement) -> &mut Self {
        self.placement = placement;
        self
    }

    /// Sets the lanes reserved for work of a kind of their own (transfers, an engine): a quantum's first stages are
    /// never put on one by the hash of [`start`](StageGraph::start). A stage that names a reserved lane still runs
    /// there. Default: none. [`StageGraph::new`] refuses a lane the graph's pool lacks, and a list that reserves every
    /// lane, with [`GraphError::Lanes`].
    pub fn set_reserved_lanes(&mut self, lanes: &[LaneId]) -> &mut Self {
        self.reserved_lanes = lanes.to_vec();
        self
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
    /// Defaults to [`RoutingPolicy::Anywhere`]. A non-`Anywhere` policy
    /// (such as [`RoutingPolicy::CacheLocal`] or [`RoutingPolicy::SocketLocal`]) stamps the
    /// publishing thread's [`CpuInfo`](euhedral_hardware_utils::topology::CpuInfo) as the frame's
    /// origin alongside `policy`, keeping dependent chains on the predecessor's core or
    /// socket without pinning or ordering them (on SMT cores, `CacheLocal` prefers the publishing
    /// worker's CPU while leaving its SMT buddy on the same physical core free to work-steal it).
    ///
    /// Returns [`GraphError::UnknownStage`] if `stage` names no stage in this spec, leaving the spec unchanged.
    pub fn set_routing_policy(
        &mut self,
        stage: StageId,
        policy: RoutingPolicy,
    ) -> Result<&mut Self, GraphError> {
        if stage.0 >= self.stages.len() {
            return Err(GraphError::UnknownStage(stage));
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
    /// The marker of the timeline work it queued, if any: successors on other lanes wait for it on
    /// the timeline; completion edges wait for it to be reached.
    pub marker: Option<Marker>,
    /// The host work other than a marker (a backend call, a model request), if any: completion edges wait for its
    /// [`HostFire`] to fire, and the quantum does not retire before. Made with [`HostCompletion::new`].
    pub completion: Option<HostCompletion>,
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
    /// The stage's resources are busy (a ring entry, a slot still in use on the timeline): it runs
    /// again once any lane of the pool completed more work, or after
    /// [`GraphRuntime::retry_backstop`] (for a resource outside the pool). It never ends the quantum; a kill or a stop while it waits does. A stage that waits for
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
/// Set it longer than any one pass on your timelines, so that it fires only when no lane completed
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
    /// The timeline work of the quantum failed at its retirement: the failure belongs to no one stage (Java's
    /// `retire(ticket)` fails the quantum without a stage). `cause` is the backend's description of the failure.
    TimelineFailed {
        cause: String,
    },
    /// The graph was killed with [`StageGraph::kill_all_and_complete`] before the quantum finished.
    Killed,
}

/// What a stage sees while it runs.
pub struct StageCx<'a, L: Timeline + ?Sized = dyn Timeline> {
    pub stage: StageId,
    /// The lane the stage submits to (`None` for a CPU-only stage).
    pub lane: Option<LaneId>,
    /// Markers its submission must wait for on the timeline: submission-edge predecessors on other
    /// lanes, and external edges. Empty when every predecessor ran on `lane`.
    pub waits: &'a [Marker],
    pub lanes: &'a LanePool<L>,
    /// Where [`hold`](Self::hold) takes the gate from.
    gates: &'a dyn GateSource,
    /// Set when the run took its gate: the frame's own flag (read by the thread that ends the frame, after the run).
    held: &'a AtomicBool,
}

impl<L: Timeline + ?Sized> fmt::Debug for StageCx<'_, L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StageCx")
            .field("stage", &self.stage)
            .field("lane", &self.lane)
            .field("waits", &self.waits)
            .finish_non_exhaustive()
    }
}

impl<'a, L: Timeline + ?Sized> StageCx<'a, L> {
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

impl<L: Timeline + ?Sized> StageCx<'_, L> {
    /// The lane the stage was given, as the pool holds it: for a pool of a backend's shared lane type, the handle the
    /// stage submits its timeline work to, from whichever worker runs it. `None` for a CPU-only stage.
    ///
    /// The stage orders itself behind [`waits`](Self::waits) on the lane, submits, and returns the marker of its work
    /// in [`Submitted::marker`]; the graph awaits nothing for it.
    pub fn lane_handle(&self) -> Option<&Arc<L>> {
        self.lane.map(|lane| self.lanes.lane_unchecked(lane))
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
pub trait Stage<Q, L: Timeline + ?Sized = dyn Timeline>: Send + Sync {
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
    ///   it or drops it; any of the three is harmless, and with the graph killed each ends the quantum as
    ///   [`QuantumOutcome::Killed`] (the kill is noted before the failure of a `fail` or a drop, so it is the first
    ///   cause), unless the quantum had failed already: the first cause stands.
    /// - **Fail and drop.** [`Gate::fail`] fails the quantum with the given error, as for a gate taken in
    ///   [`pass_gate`](Self::pass_gate): the stage does not run again and the count is dropped. A gate dropped unspent
    ///   fails the quantum with [`StageError::Fatal`] the same way, and `Held` or `Retry` given to `fail` become
    ///   `Fatal` (they are no failures). Both before `run` returns drop the count when `run` returns.
    /// - **Retry untouched.** `Held` is no [`StageError::Retry`]: nothing is queued to wait, and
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
    /// no lane ever waits for the host and nothing retries. A `pass_gate` that panics fails the quantum.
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
    /// is noted as `TimelineFailed` (a quantum whose hook ran already has an earlier cause, which stands: the first cause
    /// wins), because what the hooks submitted is not covered, and the quantum still retires. So what the hook submits
    /// to `home` is ordered after the quantum's timeline work and covered by its retirement: a stage that enqueued part of
    /// its work and then failed releases its buffers here, behind work that may still read them.
    ///
    /// The `home` argument structurally enforces this contract: stages that name a lane ([`StageSpec::lanes`]) and
    /// return `true` from [`abandoned_may_enqueue`](Self::abandoned_may_enqueue) (the default) receive `Some(home)`,
    /// covered by a home-lane retirement. Stages that name no lane or opt out by returning `false` receive `None`,
    /// preventing an uncovered hook from enqueuing timeline work on `home`: the hook still runs at the same place for
    /// host-only cleanup, and when no unsubmitted stage may enqueue on `home`, a quantum that touched no lane concludes
    /// without arming a retirement (and one that touched other lanes retires on a lane it used instead of joining
    /// `home`).
    ///
    /// # Ordering with external edges
    ///
    /// None of a quantum's `abandoned` hooks run while any [`ExternalEdge`] targeting that quantum is still
    /// outstanding -- even if the graph is already killed or an earlier stage in the quantum has already
    /// failed. Every `abandoned` hook runs strictly after every incoming [`ExternalEdge`] has arrived -- whether the
    /// upstream stage submitted normally or its upstream quantum quiesced and swept its waiters after running its own
    /// `abandoned` hooks. For an [`EdgeKind::Completion`] edge carrying upstream markers, if the target quantum is
    /// unhalted at arrival the edge's live hold passes to killable marker frames: an unkilled failing target still
    /// waits for those upstream markers to complete before `abandoned` runs, whereas killing the target mid-flight
    /// releases those marker frames only from the top of their lane's heap, so `abandoned` runs after them (and a
    /// target already halted at arrival skips marker frames altogether). With multiple incoming external edges,
    /// `abandoned` runs only after the last external edge arrives (and any still-live completion marker frames finish).
    ///
    /// **Derivation from lower-crate guarantees.**
    ///
    /// - `euhedral-core`: [`AbstractExecutor::run`](euhedral_core::generics::AbstractExecutor::run) finishes every
    ///   offered `Frame` through exactly one finalizer (`Frame::do_finally` or `Frame::do_finally_with_error`) --
    ///   skipping `execute` for a killed [`FrameHeader`] while still calling `do_finally` -- and [`FrameSink::offer`]
    ///   either accepts a frame or hands that same frame back in `Err` untouched. Every stage
    ///   and completion frame of both upstream and target quanta therefore accounts for its live count exactly once,
    ///   and upstream quanta drain to either submission or quiesce instead of silently dropping waiting edges.
    /// - `euhedral-data-structures`: the release-acquire slot publication of its lock-free queues
    ///   (`MpmcQueue` for the graph's run and frame pools, and
    ///   [`MpscQueue`](euhedral_data_structures::queues::MpscQueue) / partitioned queues in sinks and the work pool) orders run initialization and frame writes before any worker executes or finalizes a frame
    ///   and orders a retired run's unbind before reuse.
    /// - Combined in `StageGraph`: [`StageGraph::start`] initializes the quantum's atomic live count (`Release`) with
    ///   one hold per incoming [`ExternalEdge`] before offering any root frame or subscribing any edge; each upstream
    ///   stage's intrusive `TakeAllStack` delivers every subscribed edge exactly once via its winning `AcqRel` seal
    ///   (`Delivered` on submission, or `Abandoned` at quiesce after the upstream quantum's own `abandoned` hooks) or
    ///   immediate `Err` refusal; that edge's live hold is dropped (`AcqRel` `fetch_sub`) only after arrival (or, for
    ///   an [`EdgeKind::Completion`] edge with upstream markers whose target is unhalted at arrival, after its last
    ///   killable marker frame finishes -- on marker completion while unkilled, or, once the target is killed
    ///   mid-flight, when its lane heap releases it); and quiesce -- the sole caller of `abandoned` -- runs only on
    ///   the live count's final
    ///   `1 -> 0` transition (once `hold_killed_work` has no unreached timeline markers left to hold). Every write before
    ///   an upstream stage submits or finishes its own `abandoned` hooks therefore happens-before `abandoned` on the
    ///   target quantum.
    fn abandoned(&self, quantum: &Q, home: Option<&L>) {
        let _ = (quantum, home);
    }

    /// Whether [`abandoned`](Self::abandoned) may enqueue timeline work on `home`.
    ///
    /// Defaults to `true` so a stage that names a lane ([`StageSpec::lanes`]) receives `Some(home)`
    /// in [`abandoned`](Self::abandoned) and keeps a home-lane retirement covering it unless it
    /// opts out. Returning `false` declares that `abandoned` enqueues nothing on `home` (host-only
    /// cleanup or the default no-op): `abandoned` still runs but receives `None` for `home`
    /// (structurally preventing uncovered timeline enqueues), and when no unsubmitted stage may
    /// enqueue on `home`, the graph does not force a home-lane retirement (a quantum that touched
    /// no lane concludes without arming a retirement; one that touched other lanes retires on a
    /// lane it used instead of joining `home`).
    ///
    /// Read once when the [`StageGraph`] is built. Ignored when [`StageSpec::lanes`] is empty (a
    /// host-only stage always receives `None` and enqueues nothing on any lane).
    fn abandoned_may_enqueue(&self) -> bool {
        true
    }

    /// The quantum's timeline work ended (its boundary was reached and settled) and this stage ran: the place to release
    /// what the stage kept for its work, such as the host buffers a copy read, which its quantum holds (Java
    /// `StageFrame.retired`). Called once, in the retirement frame (or, for a quantum that touched no lane, in its own
    /// last frame or in one pooled frame: the conclude rule in the module documentation) on the thread that runs that
    /// frame (a worker), in stage order, before the quantum
    /// is handed to `retire`. `committed` is true only when the whole quantum succeeded and this stage submitted:
    /// publish externally visible state then, and release temporary resources either way.
    fn retired(&self, quantum: &Q, committed: bool) {
        let _ = (quantum, committed);
    }
}

/// What a [`Gate`] releases into: a quantum's run, whatever its types.
pub(crate) trait GateTarget: Send + Sync {
    /// Publishes `stage`, held by its gate, once: a gate already spent (released or failed) does nothing. A closed
    /// graph drops the stage's frame, which fails its quantum.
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
/// frame's `do_finally`, a continuation frame): the stage is then published and runs. It is moved, so it is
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
    /// [`StageError::Fatal`]. If the graph is killed, the quantum ends as [`QuantumOutcome::Killed`] instead,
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
pub struct GraphRuntime<L: Timeline + ?Sized = dyn Timeline> {
    pub lanes: Arc<LanePool<L>>,
    /// The time the graph reads: [`Clock::wall`], or a stepped clock in a test.
    pub clock: Clock,
    /// Shared by the runtime's graphs.
    pub retries: Arc<RetryCounts>,
    /// How long a retried stage waits at most for a lane's progress before it runs again; see
    /// [`DEFAULT_RETRY_BACKSTOP`].
    pub retry_backstop: Duration,
}

impl<L: Timeline + ?Sized> Clone for GraphRuntime<L> {
    fn clone(&self) -> Self {
        Self {
            lanes: self.lanes.clone(),
            clock: self.clock.clone(),
            retries: self.retries.clone(),
            retry_backstop: self.retry_backstop,
        }
    }
}

impl<L: Timeline + ?Sized> fmt::Debug for GraphRuntime<L> {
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
/// and drop held refs on a kill or at the end of the lane, or that quantum never retires.
///
/// Dropping the last reference of a quantum that ended runs no `retire` on the dropping thread: the quantum concludes in
/// one pooled frame (and a quantum's state may hold references of earlier quanta, which then conclude in their own
/// frames, one after another). After `StageGraph::complete`, that frame is refused (to the dead-letter handle if set, else let go), so `retire` may never run.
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
/// edge: `to_stage` waits for its markers on the timeline) or once those markers are reached (a
/// [`Completion`](EdgeKind::Completion) edge; a host completion of `from_stage` is not shared). If
/// `from_stage` will never run (its quantum was killed or failed), the edge arrives anyway, with
/// every marker that quantum submitted, and those its own external edges brought (so the order of the quanta before it
/// is kept). The earlier quantum stays pinned until `to_stage` has submitted (its marker joins the earlier quantum's
/// retirement boundary) or been abandoned.
///
/// # Hold on the target quantum's `Stage::abandoned` hooks
///
/// Each `ExternalEdge` also holds one live count on the **target** quantum from [`StageGraph::start`] until the edge
/// arrives -- or, for a [`Completion`](EdgeKind::Completion) edge with upstream markers whose target is unhalted at
/// arrival, until its killable marker frames finish (waiting for marker completion while the target is unkilled, or
/// once the target is killed mid-flight, its killable marker frame is released only at the top of its lane's heap,
/// behind any lower marker held by a frame with no kill flag; a target
/// already halted at arrival skips marker frames altogether). While any `ExternalEdge` targeting a quantum is still
/// outstanding, none of that quantum's [`Stage::abandoned`] hooks run -- even if the quantum is already killed or an
/// earlier stage failed. With multiple external edges targeting the same quantum, [`Stage::abandoned`] runs only after
/// the last edge arrives (and any still-live completion marker frames finish), and every write before an upstream stage
/// submits or finishes its own `abandoned` hooks happens-before `abandoned` on the target quantum.
///
/// **Derivation from lower-crate guarantees.** This follows from `euhedral-core`'s single-finalizer frame lifecycle
/// ([`AbstractExecutor::run`](euhedral_core::generics::AbstractExecutor::run) calls `Frame::do_finally` or
/// `Frame::do_finally_with_error` once per frame, including killed frames, and [`FrameSink::offer`] returns any
/// refused frame in `Err`, untouched) and `euhedral-data-structures`'s release-acquire queue publication
/// (`MpmcQueue` run/frame pools and [`MpscQueue`](euhedral_data_structures::queues::MpscQueue) sinks and the work pool),
/// together with `StageGraph`'s `Release`/`AcqRel` live count (`roots + 1 + edges` at `start`, decremented on arrival
/// or when its killable completion marker frames finish) and each upstream stage's `AcqRel`-sealed `TakeAllStack`
/// (sealed `Delivered` on submission or `Abandoned` at quiesce after the upstream quantum's own [`Stage::abandoned`] hooks).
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
    /// The graph takes no new quantum: it is complete or completing, or the lattice completed its sources.
    Closed,
    /// The graph's work pool could not be built, and why.
    Pool(String),
    /// The pooled run count is refused by the run pool.
    RunCapacity(PoolCapacityError),
    /// A stage or the reserved lanes name a lane the pool lacks, or the reserved lanes take every lane of it.
    Lanes(String),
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
            Self::Closed => f.write_str("the graph takes no new quantum"),
            Self::Pool(why) => write!(f, "the graph's work pool was not built: {why}"),
            Self::RunCapacity(error) => write!(f, "the pooled run count is refused: {error}"),
            Self::Lanes(why) => write!(f, "the reserved lanes are refused: {why}"),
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
/// - A graph ends with [`complete`](Self::complete) (at once), [`complete_gracefully`](Self::complete_gracefully)
///   (running quanta retire first) or [`kill_all_and_complete`](Self::kill_all_and_complete) (running quanta end killed); each is thread safe.
/// - Each quantum counts its published frames, armed completion edges, host completions and incoming external edges. At zero
///   no stage can run again; the quantum's retirement boundary is armed (Java `quiesce`: the
///   lanes it used join a retire lane (one it used) on the timeline and one retirement is armed there; lanes with no control
///   get one completion per lane). The retirement frame runs each attempted stage's [`Stage::retired`] hook and hands
///   the quantum and its [`QuantumOutcome`] to `retire`. A quantum that touched no lane (see the module's conclude
///   rule) has no boundary: its own last frame runs the hooks and hands the quantum over, or, when the last hold goes
///   elsewhere (a dropped [`QuantumRef`], a later quantum's release), one pooled frame does.
/// - A killed quantum's frames are skipped by RustEE and their `do_finally` drops their counts; its
///   stages get [`Stage::abandoned`], but only once every incoming [`ExternalEdge`] targeting the quantum has arrived
///   and everything it started has ended: a host completion is ready
///   (the kill ends the completion's entry in the source once the lattice takes it from the top of its heap,
///   whatever the stage's order, and the
///   graph then waits for the host completion itself, in a frame no kill ends), and the latest marker of each lane
///   the quantum used is reached, whichever stage submitted it and whether or not it returned a completion. So no
///   `abandoned` hook runs, and nothing the quantum holds is let go, under work that may still use it. A kill is found
///   when the lattice next reaches the frame at the top of its heap: nothing wakes it. A completion parked on its
///   host work is in no source until the host fires. A host completion that never gets ready (or a marker a lane
///   never reaches) holds the quantum for ever, and so do the later quanta waiting on its stages that never submitted (they are released when
///   the quantum quiesces).
/// - **A quantum is pooled.** `start` takes a retired quantum's state from the graph's pool (a
///   bounded queue) and `retire` gives it back, as frames go back to theirs; the stage, arrival,
///   boundary and retirement frames are pooled the same way. With reuse on, after warm-up, a quantum allocates
///   nothing and takes no lock of its own on its way (a take from a pool retries the queue's try-claim; it
///   never waits). A stage that returns a host completion allocates it. A retried stage's
///   frame is pooled like the others: a retry allocates nothing. A kill allocates the `Vec` of the markers its quantum
///   waits for, and a host completion it ended before it fired is waited for in a frame.
///
/// More precisely:
/// - **Lanes:** each stage's lane is continued by exactly one successor, its critical successor
///   (the one on the longest submission path through it; the first listed on ties). A stage with
///   lanes continues the lane of the predecessor it is the critical successor of, when
///   allowed; a root continues its quantum's home lane (the lane the hash given to [`StageGraph::start`] picks among
///   the compute lanes), and every other branch of a fan-out takes a lane by the graph's [`Placement`]. A join
///   continues a predecessor's lane only if it is that predecessor's critical successor, and waits on the markers of
///   its other predecessors.
/// - **Waits:** a stage's [`StageCx::waits`] hold, per lane, the latest marker of its submission
///   predecessors and external edges, minus its own lane's. A stage that submitted no marker
///   (CPU-only) passes its inputs on, so timeline order is kept through it.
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
/// - **Stage frames** carry the graph's kill flag and run the stage in `execute` (RustEE turns a panic there into
///   `do_finally_with_error`).
/// - **Order.** Nothing orders one quantum against another: a quantum that needs another is linked to it with an
///   [`ExternalEdge`]. Inside a quantum a stage runs after its predecessors: a submission edge publishes the successor
///   from the predecessor's frame, a completion edge once the predecessor's work is done.
///
/// - **Host work.** A stage with host work makes a pair with [`HostCompletion::new`], returns the [`HostCompletion`]
///   in its [`Submitted`] and gives the [`HostFire`] to the work. Until the work fires, no completion edge of the stage
///   is released and the quantum does not retire; [`HostFire::fire`] is thread safe and may run before or after the
///   stage returns. A `HostFire` dropped without firing fails the quantum with [`StageError::Fatal`] for the stage and
///   releases it, as a fire does (a killed quantum stays killed). After a forced [`complete`](Self::complete) a fire
///   does nothing for the quantum: the quantum may never retire.
/// - **Lanes at drop.** The graph and its runs let go of their references to the runtime's lane pool before they drop
///   their stages. So when the last of the graph handle and its runs is gone, the stages' own state (dropped no earlier
///   than that: a caller's clone of a stage's `Arc` outlives the graph) is dropped while the graph and its runs hold
///   none of the runtime's lanes for it. An owner may take the drop of a token a stage holds to mean that. A
///   [`GraphRuntime`] clone someone else holds keeps the pool, and a stage's host completion is the application's own.
pub struct StageGraph<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static = dyn Timeline> {
    core: Arc<Core<Q, L>>,
    /// Retired runs, for the next quanta. `None` when run reuse is off.
    runs: Option<SharedPool<Arc<Run<Q, L>>>>,
    /// The one source of an unattached graph.
    source: Option<Arc<dyn LatticeSource>>,
}

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> fmt::Debug for StageGraph<Q, L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StageGraph")
            .field("stages", &self.core.spec.stages.len())
            .field("live", &self.core.pool.live())
            .finish_non_exhaustive()
    }
}

/// What every run of a graph shares: the shape, the stages, the runtime, and the frame pool. Immutable but for its
/// counters and the pool.
///
/// Field order is a guarantee: fields drop in declaration order, and `runtime` (which holds the lane pool) is first, so
/// it is released before `stages` drop. Whatever a stage's own state does as it drops (an owner's token that starts
/// tearing the lanes down) finds the graph holding none of the runtime's lanes through `Core`.
struct Core<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> {
    runtime: GraphRuntime<L>,
    spec: StageGraphSpec,
    stages: Vec<Arc<dyn Stage<Q, L>>>,
    topology: Topology,
    /// The lanes of the pool that are not reserved, in lane order: the roots of a quantum are put on one of them.
    compute: Box<[LaneId]>,
    /// Per-stage flag precomputed at graph build: whether the stage names a lane and its
    /// `abandoned` hook may enqueue timeline work on `home`.
    abandoned_may_enqueue: Box<[bool]>,
    retire: Box<dyn Fn(Q, QuantumOutcome) + Send + Sync>,
    seeds: AtomicU64,
    /// The kill switch of every frame of every quantum; [`StageGraph::kill_all_and_complete`] sets it.
    kill: Arc<AtomicBool>,
    /// Every frame of every run is taken from it and enters through its router; it counts the live quanta.
    pool: Arc<GraphWorkPool<Work<Q, L>, GraphFrame<Q, L>>>,
    /// Structural counter for unit tests verifying per-stage external-edge traversal complexity.
    #[cfg(test)]
    ext_visits: AtomicUsize,
}

/// The lanes of a pool of `count` that `reserved` leaves, or why none can be used.
fn compute_lanes(reserved: &[LaneId], count: usize) -> Result<Box<[LaneId]>, GraphError> {
    if let Some(lane) = reserved.iter().find(|lane| usize::from(lane.0) >= count) {
        return Err(GraphError::Lanes(format!(
            "lane {} is not in a pool of {count}",
            lane.0
        )));
    }
    let compute: Box<[LaneId]> = (0..count)
        .map(|lane| LaneId(lane as u16))
        .filter(|lane| !reserved.contains(lane))
        .collect();
    if compute.is_empty() {
        return Err(GraphError::Lanes(
            "every lane of the pool is reserved".to_owned(),
        ));
    }
    Ok(compute)
}

/// The lane for `stage` among `allowed` (not empty). With [`Placement::Fixed`] it is the placement's, whatever
/// `continued` says. Otherwise it is `continued` when given and among `allowed`, else a random one of `allowed`.
fn choose_lane(
    placement: Placement,
    stage: usize,
    allowed: &[LaneId],
    continued: Option<LaneId>,
) -> LaneId {
    if let Placement::Fixed(lane_of) = placement {
        return allowed[lane_of(stage) % allowed.len()];
    }
    if let Some(lane) = continued
        && allowed.contains(&lane)
    {
        return lane;
    }
    if let [only] = allowed {
        return *only;
    }
    allowed[thread_random::next_u64() as usize % allowed.len()]
}

/// The id hash of a graph's frames (their routing hash is randomized per frame).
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
pub(crate) fn is_pool_marker<L: Timeline + ?Sized>(lanes: &LanePool<L>, marker: Marker) -> bool {
    usize::from(marker.lane.0) < lanes.len()
        && lanes.lane_unchecked(marker.lane).id() == marker.queue
}

/// The failure of a stage whose marker names a queue that is no lane of `lanes`: the boundary could never reach it.
pub(crate) fn foreign_marker<L: Timeline + ?Sized>(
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

/// Default quanta kept for reuse. Under Miri the pools are small: allocating and initialising a queue of the full size is
/// most of what a test costs there, and a small pool is the one that fills, so the full-pool path runs too.
const DEFAULT_POOLED_RUNS: usize = if cfg!(miri) { 16 } else { 256 };
/// Default frames kept for reuse.
const DEFAULT_POOLED_FRAMES: usize = if cfg!(miri) { 64 } else { 4096 };

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> StageGraph<Q, L> {
    /// A graph whose frames run on `lattice`: its work pool has `partitions` partitions, each attached for the graph's
    /// life. Frames are spread over them by routing hash. End the graph with [`complete`](Self::complete) or [`complete_gracefully`](Self::complete_gracefully).
    ///
    /// `stages[i]` implements `spec.stages()[i]`. `retire` runs once per quantum, in a frame, after its boundary: the
    /// retirement's frame, or for a quantum that touched no lane its own last frame, or else one pooled frame (the
    /// conclude rule in the module documentation). It never runs inside the call that drops a [`QuantumRef`].
    /// [`GraphError::Pool`] if the work pool cannot be built, [`GraphError::RunCapacity`] if the run count is refused, [`GraphError::Lanes`] if a stage or the reserved lanes name a lane the pool lacks or the reserved lanes cover every lane, and [`GraphError::Closed`] if the lattice took no sources.
    pub fn new(
        spec: StageGraphSpec,
        stages: Vec<Arc<dyn Stage<Q, L>>>,
        runtime: GraphRuntime<L>,
        lattice: &ControlPlaneLattice,
        partitions: NonZeroUsize,
        retire: impl Fn(Q, QuantumOutcome) + Send + Sync + 'static,
    ) -> Result<Arc<Self>, GraphError> {
        Self::build(spec, stages, runtime, retire, partitions, Some(lattice))
    }

    /// A graph with one partition that no lattice runs: whoever drives it takes its frames from
    /// [`source`](Self::source). For tests and for a caller that runs the graph's frames itself.
    pub fn new_unattached(
        spec: StageGraphSpec,
        stages: Vec<Arc<dyn Stage<Q, L>>>,
        runtime: GraphRuntime<L>,
        retire: impl Fn(Q, QuantumOutcome) + Send + Sync + 'static,
    ) -> Result<Arc<Self>, GraphError> {
        let one = NonZeroUsize::MIN;
        Self::build(spec, stages, runtime, retire, one, None)
    }

    fn build(
        spec: StageGraphSpec,
        stages: Vec<Arc<dyn Stage<Q, L>>>,
        runtime: GraphRuntime<L>,
        retire: impl Fn(Q, QuantumOutcome) + Send + Sync + 'static,
        partitions: NonZeroUsize,
        lattice: Option<&ControlPlaneLattice>,
    ) -> Result<Arc<Self>, GraphError> {
        if stages.len() != spec.stages.len() {
            return Err(GraphError::StageCount {
                spec: spec.stages.len(),
                given: stages.len(),
            });
        }
        // A count of 0 turns run reuse off: no pool, and each run drops with its last reference.
        let runs = match spec.pooled_runs {
            0 => None,
            pooled => Some(SharedPool::with_capacity(pooled).map_err(GraphError::RunCapacity)?),
        };
        let topology = Topology::of(&spec)?;
        for stage in &spec.stages {
            for lane in &stage.lanes {
                if usize::from(lane.0) >= runtime.lanes.len() {
                    return Err(GraphError::Lanes(format!(
                        "stage {} names lane {} of a pool of {}",
                        stage.name,
                        lane.0,
                        runtime.lanes.len()
                    )));
                }
            }
        }
        let compute = compute_lanes(&spec.reserved_lanes, runtime.lanes.len())?;
        let pool_spec = WorkPoolSpec::new(
            partitions.get(),
            runtime.lanes.len(),
            runtime.clock.clone(),
            frame_factory,
        )
        .with_frame_capacity(spec.pooled_frames)
        .with_chunk_size(spec.chunk_size);
        let pool_spec = match spec.health_check.clone() {
            Some(HealthCheck(check)) => {
                pool_spec.with_readiness(move |partition, _| check(partition))
            }
            None => pool_spec,
        };
        let pool = match lattice {
            Some(lattice) => WorkPool::attached(lattice, pool_spec),
            None => WorkPool::unattached(pool_spec),
        };
        let pool = Arc::new(GraphWorkPool::new(
            pool.map_err(|why| GraphError::Pool(why.to_string()))?,
        ));
        let source = match lattice {
            Some(_) => None,
            None => Some(pool.sources()[0].clone() as Arc<dyn LatticeSource>),
        };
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
                compute,
                abandoned_may_enqueue,
                runtime,
                retire: Box::new(retire),
                seeds: AtomicU64::new(0),
                kill: Arc::new(AtomicBool::new(false)),
                pool,
                #[cfg(test)]
                ext_visits: AtomicUsize::new(0),
            }),
            runs,
            source,
        }))
    }

    /// Starts `quantum`; it is killed with the graph's other quanta by [`kill_all_and_complete`](Self::kill_all_and_complete).
    ///
    /// `hash` picks the lane of the quantum's first stages among the pool's lanes that are not reserved (the split a work
    /// pool makes over its partitions): quanta started with one hash put their first stages on
    /// one lane, and later stages follow their predecessor's lane. The split reads the hash's high bits: pass a hash spread
    /// over the whole `u64` range (for example the xxhash64 of a key), not a small raw key, or every quantum lands on the
    /// first compute lane. `None` picks one random hash for the whole quantum, used for all of its first stages (not a new pick per stage).
    ///
    /// Returns [`StartError`] (handing `quantum` back and starting nothing) if any external edge
    /// names a stage that does not exist in this graph (`to_stage`) or in its upstream quantum
    /// (`from_stage`), or [`GraphError::Closed`] if the graph takes no new quantum.
    ///
    /// The quantum is a pooled run: with reuse on, after warm-up, a start allocates nothing unless its pool take meets a concurrent take or return, which
    /// allocates one run (the external edges are taken from
    /// `external` one by one, and their records are pooled too).
    pub fn start(
        &self,
        quantum: Q,
        external: impl IntoIterator<Item = ExternalEdge>,
        hash: Option<u64>,
    ) -> Result<QuantumRef, StartError<Q>> {
        let core = &self.core;
        if !core.pool.admit() {
            return Err(StartError {
                quantum,
                error: GraphError::Closed,
            });
        }
        let run = self
            .runs
            .as_ref()
            .and_then(|runs| runs.take())
            .unwrap_or_else(|| {
                Run::new(core.clone(), self.runs.as_ref().map(SharedPool::recycler))
            });
        let edges = match run.stage_externals(external) {
            Ok(edges) => edges,
            Err(error) => {
                if let Some(runs) = &self.runs {
                    let _ = SharedPool::recycle(runs, run);
                }
                core.pool.retire();
                return Err(StartError { quantum, error });
            }
        };
        let hash = hash.unwrap_or_else(thread_random::next_u64);
        let root = core.compute[unsigned_multiply_high(hash, core.compute.len() as u64) as usize];
        run.bind(quantum, root);
        if edges > 0 {
            run.apply_staged_externals();
        }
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
                run.publishing(|next| run.gate_and_offer(root, next));
            }
        }
        for index in 0..edges {
            run.register_external(index);
        }
        run.publishing(|next| run.finish_one(Ends::Elsewhere, next));
        Ok(reference)
    }

    /// Quanta started and not yet retired.
    pub fn live(&self) -> usize {
        self.core.pool.live()
    }

    /// The source of a graph made by [`new_unattached`](Self::new_unattached): its frames come out of it. `None` for a
    /// graph on a lattice, which runs the frames.
    pub fn source(&self) -> Option<Arc<dyn LatticeSource>> {
        self.source.clone()
    }

    /// Ends the graph at once: [`start`](Self::start) returns [`GraphError::Closed`] and a quantum still running is
    /// stranded: it may never retire. Idempotent. Thread safe. Call this when the graph's work is done: queued work
    /// keeps the graph alive, so dropping the handle alone does not release it, and closing the lattice does not
    /// either.
    pub fn complete(&self) {
        self.core.pool.complete();
    }

    /// Refuses new quanta: [`start`](Self::start) returns [`GraphError::Closed`]. Quanta already started run to their
    /// retirement, and the graph completes when the last one retires. Idempotent. Thread safe.
    pub fn complete_gracefully(&self) {
        self.core.pool.complete_gracefully();
    }

    /// Sets where a frame goes that the graph refuses after a forced [`complete`](Self::complete): any frame refused
    /// after it. The handler of `handle` runs on a lattice worker, which may end the quantum there. Without a
    /// dead-letter handle, such a frame is let go. If the handle's queue is completed before the work it covers, the frames it refuses are
    /// leaked. Once; hands the handle back if one is set. Thread safe.
    ///
    /// # Errors
    ///
    /// The handle comes back when one was set already.
    pub fn set_dead_letters(&self, handle: DeadLetterHandle) -> Result<(), DeadLetterHandle> {
        self.core.pool.set_dead_letters(handle)
    }

    /// Kills every quantum of the graph and completes the graph. No stage starts after the kill. Every quantum
    /// still running ends [`QuantumOutcome::Killed`] (one that had failed or finished keeps its outcome) and retires
    /// once, with its stages' [`Stage::abandoned`] hooks run. [`start`](Self::start) returns [`GraphError::Closed`],
    /// and the graph completes when the last quantum retires, at once if none is live. Works after
    /// [`complete_gracefully`](Self::complete_gracefully); after [`complete`](Self::complete) it cannot retire quanta
    /// already stranded. Frames that hold a killed quantum open until its timeline or host work ends carry no kill flag,
    /// on purpose. Idempotent. Thread safe.
    pub fn kill_all_and_complete(&self) {
        self.core.kill.store(true, Ordering::Release);
        self.core.pool.complete_gracefully();
    }
}

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> Core<Q, L> {
    fn next_seed(&self) -> u64 {
        self.seeds.fetch_add(1, Ordering::Relaxed)
    }

    /// Queues the frame of `work` through the pool's router. A frame a completed pool refuses is stranded.
    fn publish(&self, work: Work<Q, L>) {
        let frame = self.pool.take_frame(work);
        if let Err(refused) = self.pool.offer_by_hash(frame) {
            self.pool.strand(refused.into_box());
        }
    }
}

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> Run<Q, L> {
    /// Ends the work `step` served: what follows goes to `next`.
    fn end(
        self: &Arc<Self>,
        step: &mut GraphStep<Q, L>,
        alive: bool,
        next: &mut Option<Work<Q, L>>,
    ) {
        if self.core.runtime.lanes.is_dead() && self.released_unreached(step) {
            // Released by the declaration, not by the timeline: nothing settles the wait.
            self.fail_timeline("the timeline was declared dead".into());
        }
        // A completion a kill ended, and the marker of its stage's work: the quantum is held until it is reached.
        let mut timeline_work = None;
        // Host work a kill found unfired, with the marker of its stage's work.
        let mut host_work = None;
        let finish = match step.kind {
            Kind::Stage(stage) => {
                let held = step.held.load(Ordering::Relaxed);
                self.stage_ended(stage, step.result.take(), &step.inputs, alive, held, next)
            }
            Kind::Completed(stage) => {
                let host = step.host.take();
                self.host_dropped(stage, host.as_ref());
                self.completed(stage, alive, next);
                if !alive {
                    match host.filter(|host| !host.done()) {
                        Some(host) => host_work = Some((stage, host, step.holds)),
                        None => timeline_work = step.holds.map(|marker| (stage, marker)),
                    }
                }
                true
            }
            Kind::HostWork(stage) => {
                self.host_dropped(stage, step.host.take().as_ref());
                timeline_work = step.holds.map(|marker| (stage, marker));
                true
            }
            Kind::TimelineWork => true,
            Kind::External(index) => self.external_reached(index, alive, next),
            Kind::Boundary => {
                if self.boundary_left.fetch_sub(1, Ordering::AcqRel) == 1 {
                    self.conclude();
                }
                return;
            }
            Kind::Retire => {
                self.conclude();
                return;
            }
            Kind::Retired => {
                self.settle_boundary();
                self.conclude();
                return;
            }
            Kind::Idle => false,
        };
        if let Some((stage, host, holds)) = host_work {
            // The quantum's live count passes to the wait.
            self.hold_host_work(stage, host, holds, next);
            return;
        }
        if let Some((stage, marker)) = timeline_work
            && self.hold_timeline_work(stage, marker, false, next)
        {
            return;
        }
        if finish {
            self.finish_one(Ends::OwnFrame, next);
        }
    }

    /// Fails the quantum when `stage`'s host handle was dropped without firing, unless a kill ended it first.
    fn host_dropped(&self, stage: StageId, host: Option<&Arc<HostCell>>) {
        if host.is_some_and(|host| host.failed()) && !self.kill_set() {
            self.fail(
                stage,
                StageError::Fatal("the stage's host work was dropped without firing".into()),
            );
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
    /// Where the retirement armed on its lane for its completion edges leaves its status and parks its frame (Java `RetiredEdge`), and
    /// whether one is armed this quantum.
    edge_slot: Arc<RetireSlot>,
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
            edge_slot: Arc::new(RetireSlot::new()),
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
/// Field order is a guarantee: fields drop in declaration order, and `core` drops the stages when this is the last run.
struct Run<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> {
    /// The run's own handle, for the gates it hands out from inside a `&self` call.
    me: Weak<Self>,
    core: Arc<Core<Q, L>>,
    /// Where the run goes when its quantum retires.
    home: Option<PoolRecycler<Arc<Run<Q, L>>>>,
    /// The lane the quantum's roots continue, set by `bind`.
    home_lane: Owned<LaneId>,
    /// Read while stages run (concurrently); taken by the retirement, after every stage is done.
    quantum: Owned<Option<Q>>,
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
    /// Where the retirement armed on the retire lane for the boundary leaves its status and parks its frame.
    retire_slot: Arc<RetireSlot>,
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

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> Run<Q, L> {
    fn new(core: Arc<Core<Q, L>>, home: Option<PoolRecycler<Arc<Run<Q, L>>>>) -> Arc<Self> {
        let stage_count = core.spec.stages.len();
        let stages = (0..stage_count).map(|_| StageRun::new()).collect();
        let lanes = LaneTable::new(core.runtime.lanes.len());
        Arc::new_cyclic(|me| Self {
            me: me.clone(),
            core,
            home,
            home_lane: Owned::new(LaneId(0)),
            quantum: Owned::new(None),
            live: AtomicUsize::new(0),
            holds: AtomicUsize::new(0),
            stopped: AtomicBool::new(false),
            cause: FirstCause::new(),
            stages,
            lanes,
            boundary_left: AtomicUsize::new(0),
            retire_slot: Arc::new(RetireSlot::new()),
            abandoned_on_lanes: Owned::new(false),
            retire_lane: Owned::new(None),
            joined_values: Owned::new(Vec::new()),
            ext: Owned::new(ExtSlots::new(stage_count)),
        })
    }

    /// Binds `quantum`, its roots on lane `root`.
    fn bind(&self, quantum: Q, root: LaneId) {
        // SAFETY: this thread took the run out of the pool (or made it): nothing else holds it, and the pool's queue
        // handed over every earlier access.
        unsafe {
            self.quantum.write(|q| *q = Some(quantum));
        }
        // SAFETY: as above: this thread owns the run until it publishes a frame or a reference.
        unsafe {
            self.cause.reset();
            self.home_lane.set(root);
        }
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
            // SAFETY: the run is recycled: no thread uses it, and the seal at its end took the waiters.
            unsafe { state.waiters.reopen() };
            state.gate.store(GATE_IDLE, Ordering::Relaxed);
        }
    }

    /// Ends the binding: the quantum is gone, and the run goes back to the pool.
    fn unbind(self: &Arc<Self>) {
        // SAFETY: the retirement is the last thing that touches a quantum's run: every frame, pin and external edge
        // of it is done.
        unsafe {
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
        // A retirement a dead timeline never answered still holds its slot, so such a run is not rearmed.
        if let Some(home) = &self.home
            && !self.core.runtime.lanes.is_dead()
        {
            let _ = PoolRecycler::recycle(home, self.clone());
        }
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
        self.core.kill.load(Ordering::Acquire)
    }

    /// Claims the cause if no one did.
    fn note(&self, cause: QuantumOutcome) {
        self.cause.claim(cause);
    }

    fn fail(&self, stage: StageId, error: StageError) {
        self.note(QuantumOutcome::Failed { stage, error });
        self.stopped.store(true, Ordering::Release);
    }

    /// Whether `step` waited for the timeline and was let go with the wait unanswered.
    fn released_unreached(&self, step: &GraphStep<Q, L>) -> bool {
        match (&step.retirement, step.marker) {
            (Some(slot), _) => !slot.arrived(),
            (None, Some(marker)) => !self.core.runtime.lanes.reached(marker),
            (None, None) => false,
        }
    }

    /// The timeline work failed where no stage is to blame (a completion edge's retirement): the quantum ends as
    /// [`QuantumOutcome::TimelineFailed`], and nothing more is published.
    fn fail_timeline(&self, cause: String) {
        self.note(QuantumOutcome::TimelineFailed { cause });
        self.stopped.store(true, Ordering::Release);
    }

    fn header(&self, kill: bool) -> FrameHeader {
        let kill = kill.then(|| self.core.kill.clone());
        let mut header = FrameHeader::with_kill_switch(UNORDERED, kill);
        header.randomize_hash(self.core.next_seed());
        header
    }

    /// Builds the header for a stage frame, stamping the stage's [`RoutingPolicy`] and the
    /// publishing thread's CPU origin when the stage requests locality.
    fn stage_header(&self, stage: StageId) -> FrameHeader {
        let policy = self.core.spec.routing[stage.0];
        let mut header = self.header(true);
        if policy != RoutingPolicy::Anywhere {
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
        wait: Option<Waiting>,
        holds: Option<Marker>,
        host: Option<Arc<HostCell>>,
        next: &mut Option<Work<Q, L>>,
    ) {
        let work = Work {
            header,
            run: self.clone(),
            kind,
            wait,
            holds,
            host,
        };
        match next {
            None => *next = Some(work),
            Some(_) => self.core.publish(work),
        }
    }

    /// Runs `act` outside a frame of the run: what it sends is queued.
    fn publishing(&self, act: impl FnOnce(&mut Option<Work<Q, L>>)) {
        let mut next = None;
        act(&mut next);
        if let Some(work) = next {
            self.core.publish(work);
        }
    }

    /// Publishes `stage`, whose last incoming edge arrived (its live count is already taken).
    fn offer(self: &Arc<Self>, stage: StageId, next: &mut Option<Work<Q, L>>) {
        self.send(
            Kind::Stage(stage),
            self.stage_header(stage),
            None,
            None,
            None,
            next,
        );
    }

    /// An edge into `stage` arrived; the last one publishes it.
    fn arrive(self: &Arc<Self>, stage: StageId, next: &mut Option<Work<Q, L>>) {
        let _hot = HotScope::enter();
        if self.stages[stage.0].arrive() {
            if self.halted() {
                if self.kill_set() {
                    self.note(QuantumOutcome::Killed);
                }
                return;
            }
            self.live.fetch_add(1, Ordering::AcqRel);
            self.gate_and_offer(stage, next);
        }
    }

    /// Java `publishGated`: asks the stage whether it may be published now; a stage that holds itself at its gate is
    /// published by whoever releases the gate, and a gate that fails fails the quantum and drops the count.
    ///
    /// The caller's own live count covers the quantum for the whole call (this runs from an arrival, inside the frame or
    /// admission that still holds its count), so the run may be read and the quantum failed after the stage returns, even
    /// though a released gate has published the stage and the stage's own count may be gone.
    fn gate_and_offer(self: &Arc<Self>, stage: StageId, next: &mut Option<Work<Q, L>>) {
        let index = stage.0;
        let taken = std::cell::Cell::new(false);
        let gate = GateRef {
            source: &**self,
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
            Ok(true) => self.offer(stage, next),
            Ok(false) => {
                self.fail(stage, held_at_gate_without_one());
                self.finish_one(Ends::Elsewhere, next);
            }
            Err(_) => {
                self.fail(
                    stage,
                    StageError::Fatal("the stage's pass_gate panicked".into()),
                );
                self.finish_one(Ends::Elsewhere, next);
            }
        }
    }

    /// Drops one live count; the last one quiesces the quantum. `ends` says where the call comes from.
    fn finish_one(self: &Arc<Self>, ends: Ends, next: &mut Option<Work<Q, L>>) {
        if self.live.fetch_sub(1, Ordering::AcqRel) == 1 && !self.hold_killed_work(next) {
            self.quiesce(ends, next);
        }
    }

    /// A killed quantum has no stage left to run, and quiescing would run the `abandoned` hooks and let go of what the
    /// quantum holds while the timeline may still work on it. So it waits, before it quiesces, for the latest marker it
    /// submitted on each lane it used, whichever stage submitted it and whether or not the stage had a completion: each
    /// unreached one is one pooled frame with no kill switch
    /// that holds a live count until it is reached. Returns whether it waits; the last of the frames to end looks again
    /// and quiesces if every marker is reached (a later quantum's stage that used this one may have covered a newer
    /// marker meanwhile, which starts another round). A kill allocates the `Vec` of the markers it waits for.
    ///
    /// The live count is zero here, so no other frame of the quantum counts; the counts are taken before any frame is
    /// registered, so that one reached at once cannot end the quantum under the registrations still to come.
    fn hold_killed_work(self: &Arc<Self>, next: &mut Option<Work<Q, L>>) -> bool {
        let lanes = &self.core.runtime.lanes;
        // A dead timeline reaches no marker: waiting again would never end.
        if !self.kill_set() || lanes.is_dead() {
            return false;
        }
        let unreached: Vec<Marker> = self.unreached_markers().collect();
        if unreached.is_empty() {
            return false;
        }
        self.live.fetch_add(unreached.len(), Ordering::AcqRel);
        for marker in unreached {
            self.send(
                Kind::TimelineWork,
                self.header(false),
                Some(Waiting::Marker(marker)),
                None,
                None,
                next,
            );
        }
        true
    }

    /// The latest marker the quantum submitted on each lane it used, for each one the timeline has not reached.
    fn unreached_markers(&self) -> impl Iterator<Item = Marker> + '_ {
        let lanes = &self.core.runtime.lanes;
        let mut used = self.lanes.used();
        std::iter::from_fn(move || {
            while used != 0 {
                let lane = used.trailing_zeros() as usize;
                used &= used - 1;
                let marker = self.lane_marker(lane);
                if !lanes.reached(marker) {
                    return Some(marker);
                }
            }
            None
        })
    }

    /// Runs `stage` (in its frame's `execute`), unless the quantum stopped. `inputs` and `waits` are the frame's
    /// scratch: the markers the stage's predecessors and external edges brought, and those of them on other lanes.
    fn run_stage(
        &self,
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
                // A root continues its quantum's home lane; any other stage its path predecessor's (none when that
                // predecessor ran on no lane).
                let continued = if topology.submission_predecessors[index].is_empty() {
                    Some(self.home())
                } else {
                    topology.path_predecessor[index]
                        .map(|p| self.stages[p.0].lane.get())
                        .filter(|&l| l != NO_LANE)
                        .map(|l| LaneId(l as u16))
                };
                choose_lane(self.core.spec.placement, index, &spec.lanes, continued)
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
        next: &mut Option<Work<Q, L>>,
    ) -> bool {
        if held {
            return self.held_ended(stage, result, inputs, next);
        }
        match result {
            Some(Ok(submitted)) => match self.foreign(&submitted) {
                None => self.submitted(stage, submitted, inputs, next),
                Some(error) => {
                    self.fail(stage, error);
                    self.release_foreign(stage, submitted, next);
                }
            },
            Some(Err(StageError::Retry)) if alive && !self.kill_set() => {
                // The live count passes to the retry, which offers the stage again.
                self.retry(stage, next);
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
    fn release_foreign(
        self: &Arc<Self>,
        stage: StageId,
        submitted: Submitted,
        next: &mut Option<Work<Q, L>>,
    ) {
        self.release_pins(stage, None);
        if let Some(host) = submitted.completion {
            self.live.fetch_add(1, Ordering::AcqRel);
            // A foreign marker is never reached: it cannot hold the quantum.
            self.send_completion(stage, None, None, Some(host.0), next);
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
        next: &mut Option<Work<Q, L>>,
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
            // (timeline work and the completion's host work may still read what the quantum holds).
            Some(Ok(submitted)) => {
                self.fail(stage, broke());
                match self.foreign(&submitted) {
                    None => self.submitted(stage, submitted, inputs, next),
                    Some(_) => self.release_foreign(stage, submitted, next),
                }
            }
        }
        self.gate_after_run(stage, next)
    }

    /// The run of `stage`, which took a gate, ended: parks the stage, or does what the spender of the gate left to this
    /// end. Returns whether the stage's live count is to be dropped.
    fn gate_after_run(self: &Arc<Self>, stage: StageId, next: &mut Option<Work<Q, L>>) -> bool {
        match self.stages[stage.0].run_ended_with_gate() {
            RunEnd::Parked => false,
            RunEnd::Released => {
                self.offer(stage, next);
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
    fn stage_errored(
        self: &Arc<Self>,
        stage: StageId,
        error: FrameError,
        held: bool,
        next: &mut Option<Work<Q, L>>,
    ) -> bool {
        let name = self.core.spec.stages[stage.0].name;
        self.fail(
            stage,
            StageError::Fatal(format!("stage {name} failed: {error}")),
        );
        self.release_pins(stage, None);
        !held || self.gate_after_run(stage, next)
    }

    /// `stage` answered [`StageError::Retry`]: it runs again on a lane's progress or at the
    /// backstop (its live count is kept).
    fn retry(self: &Arc<Self>, stage: StageId, next: &mut Option<Work<Q, L>>) {
        // It has not submitted: a kill while it waits abandons it.
        let runtime = &self.core.runtime;
        runtime.retries.retries.fetch_add(1, Ordering::Relaxed);
        self.send(
            Kind::Stage(stage),
            self.stage_header(stage),
            Some(Waiting::Retry),
            None,
            None,
            next,
        );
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
            self.core.runtime.lanes.lane_unchecked(id).id(),
            id,
            self.lanes.value(lane),
        )
    }

    /// `stage` submitted: its edges are satisfied (submission edges now, completion edges once its
    /// work completed). `inputs` are the markers it ran after, passed on when it queued none.
    fn submitted(
        self: &Arc<Self>,
        stage: StageId,
        submitted: Submitted,
        inputs: &[Marker],
        next: &mut Option<Work<Q, L>>,
    ) {
        let _hot = HotScope::enter();
        let index = stage.0;
        let Submitted { marker, completion } = submitted;
        let completion = completion.map(|host| host.0);
        // Timeline order passes through a stage that queued nothing.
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
        self.release_waiters(stage, Sealed::Delivered);
        if self.halted() {
            if self.kill_set() {
                self.note(QuantumOutcome::Killed);
            }
            // A host completion still holds the quantum live, whether or not an edge would consume it (Java's
            // deferral): its work may still use what the quantum holds. If a kill cancels it before the stage's marker
            // is reached, the marker holds the quantum from there (`hold_timeline_work`).
            if let Some(host) = completion {
                self.live.fetch_add(1, Ordering::AcqRel);
                self.send_completion(stage, None, marker, Some(host), next);
            } else if let Some(marker) = marker
                && completion_edge
                && self.kill_set()
            {
                // The completion its edge would have waited for is not registered: the killed quantum still waits for
                // the marker before it quiesces, as for a completion the kill cancelled.
                self.hold_timeline_work(stage, marker, true, next);
            }
            return;
        }
        // Armed before the successors run, so the retirement waits only for this stage's work.
        let edge = completion_edge.then(|| self.completion_wait(stage, marker));
        for &(successor, kind) in &self.core.topology.successors[index] {
            if kind == EdgeKind::Submission {
                self.arrive(successor, next);
            }
        }
        if let Some(wait) = edge {
            self.live.fetch_add(1, Ordering::AcqRel);
            self.send_completion(stage, wait, marker, completion, next);
        } else if let Some(host) = completion {
            // The boundary has the marker; the host completion holds a live count until it is ready (and the marker
            // until it is reached, if a kill cancels the host completion first).
            self.live.fetch_add(1, Ordering::AcqRel);
            self.send_completion(stage, None, marker, Some(host), next);
        }
    }

    /// What `stage`'s completion waits for, arming its retirement when the lane has control. Its host work is
    /// waited for in the host handle (`send_completion`).
    ///
    /// The frame carries `holds`, the marker of the stage's own work: if a kill cancels the completion before that work
    /// is reached, the quantum stays live until it is ([`hold_timeline_work`](Self::hold_timeline_work)).
    fn completion_wait(&self, stage: StageId, marker: Option<Marker>) -> Option<Waiting> {
        // Java `RetiredEdge`: the retirement is armed on the producer's lane, and its status settled when it arrives.
        let marker = marker?;
        Some(if self.arm_edge(stage, marker) {
            Waiting::Retired(self.stages[stage.0].edge_slot.clone(), marker)
        } else {
            Waiting::Marker(marker)
        })
    }

    /// Sends the arrival frame of `stage`'s completion, waiting on `wait`.
    fn send_completion(
        self: &Arc<Self>,
        stage: StageId,
        wait: Option<Waiting>,
        holds: Option<Marker>,
        host: Option<Arc<HostCell>>,
        next: &mut Option<Work<Q, L>>,
    ) {
        self.send(
            Kind::Completed(stage),
            self.header(true),
            wait,
            holds,
            host,
            next,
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
        let Some(control) = lanes.lane_unchecked(marker.lane).control() else {
            return false;
        };
        state.edge_slot.rearm();
        if control.notify_retired(&state.edge_slot).is_err() {
            return false;
        }
        // SAFETY: this thread owns the stage's frame until its arrival is registered.
        unsafe { state.edge_armed.set(true) };
        true
    }

    /// A kill ended `stage`'s completion (or kept its completion edge from being registered) while the timeline may not
    /// have reached the stage's work, `marker`: the quantum stays live until it has. What the stage's work uses is the
    /// quantum's, and quiescing would run the `abandoned` hooks and let go of it under the timeline.
    ///
    /// The wait is one pooled frame with no kill switch: nothing cancels it, and it holds back no other frame. It waits
    /// for the retirement armed for the stage's completion edge, if one
    /// was (so its callback has arrived before the run can be reused and its cell armed again), or else for the
    /// marker. The wait is on the marker (or on the retirement, which itself follows it), so the quantum retires only
    /// once the queue's `completed()` has advanced past it: a backend must advance `completed()` past the markers of a
    /// faulted timeline too (a backend does, by reporting them claimed), or a killed quantum never retires.
    /// Returns whether it waits: false when the work is reached already. With `take`, it takes a live count of
    /// its own; otherwise the caller's count passes to it.
    fn hold_timeline_work(
        self: &Arc<Self>,
        stage: StageId,
        marker: Marker,
        take: bool,
        next: &mut Option<Work<Q, L>>,
    ) -> bool {
        let state = &self.stages[stage.0];
        // SAFETY: written by `arm_edge` before the completion was registered, and read after its frame was handed out
        // (or by the thread that owns the stage's frame, before any registration).
        let armed = unsafe { state.edge_armed.get() };
        let reached = if armed {
            state.edge_slot.arrived()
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
            Waiting::Retired(state.edge_slot.clone(), marker)
        } else {
            Waiting::Marker(marker)
        };
        self.send(
            Kind::TimelineWork,
            self.header(false),
            Some(wait),
            None,
            None,
            next,
        );
        true
    }

    /// A kill ended `stage`'s completion while its host work, `host`, had not fired: the quantum stays live until it
    /// does, as the work may still use what the quantum holds. The wait is one pooled frame with no kill switch and no
    /// order, like [`hold_timeline_work`](Self::hold_timeline_work)'s, so nothing cancels it; the caller's live count
    /// passes to it. When the host work is done it holds the quantum for the stage's marker, `holds`, if that is not
    /// reached yet.
    fn hold_host_work(
        self: &Arc<Self>,
        stage: StageId,
        host: Arc<HostCell>,
        holds: Option<Marker>,
        next: &mut Option<Work<Q, L>>,
    ) {
        self.send(
            Kind::HostWork(stage),
            self.header(false),
            None,
            holds,
            Some(host),
            next,
        );
    }

    /// A completion arrival of `stage`'s ended: its completion-edge successors arrive.
    fn completed(self: &Arc<Self>, stage: StageId, alive: bool, next: &mut Option<Work<Q, L>>) {
        if alive && self.edge_failed(stage) {
            return;
        }
        if !alive {
            self.note(QuantumOutcome::Killed);
        } else if !self.stopped.load(Ordering::Acquire) {
            for &(successor, kind) in &self.core.topology.successors[stage.0] {
                if kind == EdgeKind::Completion {
                    self.arrive(successor, next);
                }
            }
        }
    }

    /// Settles the retirement of `stage`'s completion edge, if one was armed: a timeline failure fails the quantum and
    /// releases no successor (Java `RetiredEdge.execute`).
    fn edge_failed(&self, stage: StageId) -> bool {
        let state = &self.stages[stage.0];
        // SAFETY: the arrival that settles the edge runs after the stage's frame ended.
        let (armed, lane) = unsafe { (state.edge_armed.get(), state.lane.get()) };
        if !armed || lane == NO_LANE {
            return false;
        }
        let Some(status) = state.edge_slot.status() else {
            return false;
        };
        let Some(control) = self
            .core
            .runtime
            .lanes
            .lane_unchecked(LaneId(lane as u16))
            .control()
        else {
            return false;
        };
        match control.confirm_retired(status) {
            Some(error) => {
                self.fail_timeline(error.to_string());
                true
            }
            None => false,
        }
    }

    /// The marker of an external completion edge was reached. Returns whether this was the last, and the edge's live
    /// count is to be dropped.
    fn external_reached(
        self: &Arc<Self>,
        index: usize,
        alive: bool,
        next: &mut Option<Work<Q, L>>,
    ) -> bool {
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
            self.arrive(to, next);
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
        // target arrives, and the node is valid until then. `out` is final once the stack is sealed `Delivered`.
        let (target, index) = unsafe {
            let slot = node.as_ref();
            slot.markers.write(|markers| {
                markers.clear();
                match why {
                    Sealed::Delivered => self.stages[stage.0]
                        .out
                        .read(|out| markers.extend_from_slice(out)),
                    Sealed::Abandoned => self.frontier_into(markers),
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
    fn quiesce(self: &Arc<Self>, ends: Ends, next: &mut Option<Work<Q, L>>) {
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
            self.release_waiters(StageId(index), Sealed::Abandoned);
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
            self.arm_boundary(ends, next);
        }
    }

    /// Whether the `abandoned` hook of any unsubmitted stage may enqueue timeline work on the home lane.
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
        let home = self.home();
        if self.hooks_may_enqueue() || used & (1u64 << home.0) != 0 {
            return home;
        }
        let lanes = &self.core.runtime.lanes;
        let mut rest = used;
        while rest != 0 {
            let lane = rest.trailing_zeros() as u16;
            rest &= rest - 1;
            if lanes.lane_unchecked(LaneId(lane)).control().is_some() {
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
    fn arm_boundary(self: &Arc<Self>, ends: Ends, next: &mut Option<Work<Q, L>>) {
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
            .lane_unchecked(self.retire_lane())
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
                Ends::Elsewhere => self.offer_retirement(next),
            }
            return;
        }
        if (used == 0 || joined) && self.arm_retirement(next) {
            return;
        }
        if used == 0 {
            // A hook that may enqueue on `home` ran and the home lane refused the retirement: the hooks' work is
            // uncovered, which the quantum reports (as `TimelineFailed` when no earlier cause was claimed; a hook ran,
            // so `retire` usually cannot tell covered work from uncovered).
            self.note(QuantumOutcome::TimelineFailed {
                cause: "the retirement covering the abandoned hooks' work could not be armed on the home lane".into(),
            });
            self.offer_retirement(next);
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
                self.header(false),
                Some(Waiting::Marker(self.lane_marker(lane))),
                None,
                None,
                next,
            );
        }
        if self.boundary_left.fetch_sub(1, Ordering::AcqRel) == 1 {
            self.offer_retirement(next);
        }
    }

    /// Every other lane the quantum used joins the retire lane on the timeline (it awaits that lane's latest marker of the
    /// quantum). False when the lanes offer no control or a join was refused: the caller waits for each lane's marker
    /// instead.
    fn join_lanes(&self, used: u64) -> bool {
        let lanes = &self.core.runtime.lanes;
        let Some(retire) = lanes.lane_unchecked(self.retire_lane()).control() else {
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

    /// The lane the quantum's roots continue.
    fn home(&self) -> LaneId {
        // SAFETY: written by `bind` before the quantum's first frame is published; read only afterwards.
        unsafe { self.home_lane.get() }
    }

    /// The lane `quiesce` chose for the retirement.
    fn retire_lane(&self) -> LaneId {
        // SAFETY: written by `quiesce` or the boundary, which happen before the retirement.
        unsafe { self.retire_lane.get() }.unwrap_or_else(|| self.home())
    }

    /// Arms one retirement on the retire lane, whose callback leaves its status in this run's cell. A frame emitted when
    /// the cell is filled settles it and concludes the quantum. False when the arming was refused (nothing is then
    /// waiting on the cell).
    fn arm_retirement(self: &Arc<Self>, next: &mut Option<Work<Q, L>>) -> bool {
        let lanes = &self.core.runtime.lanes;
        let Some(retire) = lanes.lane_unchecked(self.retire_lane()).control() else {
            return false;
        };
        self.retire_slot.rearm();
        if retire.notify_retired(&self.retire_slot).is_err() {
            return false;
        }
        let lane = self.retire_lane();
        let queue = lanes.lane_unchecked(lane);
        let marker = Marker::new(queue.id(), lane, queue.issued());
        self.send(
            Kind::Retired,
            self.header(false),
            Some(Waiting::Retired(self.retire_slot.clone(), marker)),
            None,
            None,
            next,
        );
        true
    }

    /// Java `abandonUnsubmitted(home)`: every stage that never submitted (it never ran, or ran and failed) gets its hook,
    /// in stage order, once, receiving `Some(home)` when the stage names a lane and did not opt out via
    /// [`Stage::abandoned_may_enqueue`], and `None` otherwise (structurally preventing uncovered timeline enqueues). A hook
    /// that panics fails the quantum and the others still run. Returns whether any unsubmitted stage's `abandoned` hook
    /// may have enqueued timeline work on the home lane.
    fn abandon_unsubmitted(&self) -> bool {
        let home = self.core.runtime.lanes.lane_unchecked(self.home());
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

    /// The retire lane's retirement arrived: settles its status. A failure of the timeline work fails the quantum.
    fn settle_boundary(&self) {
        let lanes = &self.core.runtime.lanes;
        let Some(status) = self.retire_slot.status() else {
            return;
        };
        if let Some(control) = lanes.lane_unchecked(self.retire_lane()).control()
            && let Some(error) = control.confirm_retired(status)
        {
            self.note(QuantumOutcome::TimelineFailed {
                cause: error.to_string(),
            });
        }
    }

    fn offer_retirement(self: &Arc<Self>, next: &mut Option<Work<Q, L>>) {
        self.send(Kind::Retire, self.header(false), None, None, None, next);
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
        self.core.pool.retire();
        self.unbind();
        if let Err(panic) = retired {
            resume_unwind(panic);
        }
    }
}

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> Run<Q, L> {
    /// Each stage that ran gets its `retired` hook, in stage order (Java `conclude`): `committed` is true while nothing
    /// failed or stopped the quantum and the stage submitted. A hook that panics fails the quantum and ends the commits.
    fn run_retired(&self, quantum: &Q) {
        let mut committed = !self.cause.is_claimed();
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

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> Run<Q, L> {
    /// The run's own `Arc`: a run that is bound is held by a frame, a gate or a reference.
    fn arc(&self) -> Arc<Self> {
        self.me.upgrade().expect("a bound run is held by an Arc")
    }
}

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> GateSource for Run<Q, L> {
    fn hold_gate(&self, stage: StageId) -> Gate {
        self.stages[stage.0]
            .gate
            .store(GATE_HELD, Ordering::Release);
        Gate {
            held: Some((self.arc() as Arc<dyn GateTarget>, stage)),
        }
    }

    fn hold_gate_in_run(&self, stage: StageId) -> Gate {
        // Relaxed: the spender gets the gate from this thread by some hand-over of its own (a channel, a lock), which
        // orders this store before its exchange.
        self.stages[stage.0]
            .gate
            .store(GATE_RUNNING, Ordering::Relaxed);
        Gate {
            held: Some((self.arc() as Arc<dyn GateTarget>, stage)),
        }
    }
}

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> GateTarget for Run<Q, L> {
    fn release_gate(self: Arc<Self>, stage: StageId) {
        // A stage whose run is still going is published by that run's end, never beside it.
        if self.stages[stage.0].spend_gate(GATE_RELEASED) == Spend::Now {
            self.publishing(|next| self.offer(stage, next));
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
            self.publishing(|next| self.finish_one(Ends::Elsewhere, next));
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

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> Upstream for Run<Q, L> {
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
            self.publishing(|next| self.arm_boundary(Ends::Elsewhere, next));
        }
    }
}

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> Downstream for Run<Q, L> {
    fn external_arrived(self: Arc<Self>, index: usize) {
        self.publishing(|next| self.arrived(index, next));
    }
}

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> Run<Q, L> {
    fn arrived(self: &Arc<Self>, index: usize, next: &mut Option<Work<Q, L>>) {
        // SAFETY: the slots do not change while the quantum runs; the thread that satisfied the edge wrote the markers
        // before this call.
        let (to, kind, count) = unsafe {
            self.ext.read(|ext| {
                let slot = &ext.active[index];
                (slot.to_stage, slot.kind, slot.markers.read(Vec::len))
            })
        };
        // A marker of another pool's lane is none of this one's, and is not waited for.
        // SAFETY: as above.
        let valid = unsafe {
            self.ext.read(|ext| {
                ext.active[index]
                    .markers
                    .read(|m| m.iter().filter(|&&m| self.is_lane_marker(m)).count())
            })
        };
        if kind == EdgeKind::Completion && valid > 0 && !self.halted() {
            // The edge's live count passes to the frames that arrive once the markers are reached.
            // SAFETY: as above.
            unsafe {
                self.ext
                    .read(|ext| ext.active[index].left.store(valid, Ordering::Release))
            };
            for at in 0..count {
                // SAFETY: as above.
                let marker = unsafe {
                    self.ext
                        .read(|ext| ext.active[index].markers.read(|m| m[at]))
                };
                if !self.is_lane_marker(marker) {
                    continue;
                }
                self.send(
                    Kind::External(index),
                    self.header(true),
                    Some(Waiting::Marker(marker)),
                    None,
                    None,
                    next,
                );
            }
            return;
        }
        self.arrive(to, next);
        self.finish_one(Ends::Elsewhere, next);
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
    /// quantum live until its host work has fired). One a kill ended hands its count to a `TimelineWork` frame
    /// while the stage's marker is not reached.
    Completed(StageId),
    /// The timeline work of a stage whose completion a kill ended was reached, or the latest marker of a lane a killed
    /// quantum used (`hold_killed_work`): drops the live count it held.
    TimelineWork,
    /// The host work of a stage whose completion a kill ended has fired: holds the quantum for the stage's marker if
    /// that is not reached, else drops the live count it held.
    HostWork(StageId),
    /// One marker of an external completion edge (the slot's index) was reached; the last arrives at the stage.
    External(usize),
    /// One lane's marker of the retirement boundary was reached; the last retires the quantum.
    Boundary,
    /// The quantum's end when its home lane refused the retirement of the hooks' work, or cannot arm one: hands it and its
    /// outcome to `retire`.
    Retire,
    /// The home lane's retirement arrived: settles its status, then retires the quantum.
    Retired,
}

impl Kind {
    /// Whether a frame of this kind with `host` waits for the work in the handle: a completion, or the wait a kill
    /// left, while the work has not fired.
    fn parks_in_host(self, host: Option<&Arc<HostCell>>) -> bool {
        host.is_some_and(|host| !host.done())
            && matches!(self, Self::Completed(_) | Self::HostWork(_))
    }

    /// The stage a frame of this kind works for.
    fn stage(self) -> Option<StageId> {
        match self {
            Self::Stage(stage) | Self::Completed(stage) | Self::HostWork(stage) => Some(stage),
            _ => None,
        }
    }
}

/// What a frame made from queued work waits for before its work, in the work pool's heaps.
#[derive(Clone)]
enum Waiting {
    /// A marker is reached (the lane heap).
    Marker(Marker),
    /// A retried stage: any lane past where it was at the retry, or the backstop (the deadline heap).
    Retry,
    /// A lane's retirement arrived, or the timeline was declared dead: the frame waits in its lane heap at the lane's
    /// marker issued when the retirement was armed.
    Retired(Arc<RetireSlot>, Marker),
}

/// What a graph's frame is made of: its header, its run, what it does and what it waits for.
struct Work<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> {
    header: FrameHeader,
    run: Arc<Run<Q, L>>,
    kind: Kind,
    wait: Option<Waiting>,
    /// A completion's: the marker of its stage's work.
    holds: Option<Marker>,
    /// A completion's host work.
    host: Option<Arc<HostCell>>,
}

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> Work<Q, L> {
    /// Whether the frame parks (for a wait, or in a handle) before it runs its work.
    fn parks(&self) -> bool {
        self.wait.is_some() || self.kind.parks_in_host(self.host.as_ref())
    }
}

/// The one frame type of a graph, pooled: a stage, an arrival, a boundary or a retirement, by its [`Kind`].
type GraphFrame<Q, L> = StepFrame<GraphStep<Q, L>>;
/// A frame waits in the work pool's heaps for a marker or a retirement (its lane's lane heap) or a time (the deadline
/// heap).
impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> Deferrable for GraphFrame<Q, L> {
    fn wait(&self) -> Option<PoolWait> {
        let step = self.stepper();
        match (step.marker, step.not_before) {
            (Some(marker), _) => Some(PoolWait::Timeline {
                timeline: usize::from(marker.lane.0),
                marker: marker.value,
            }),
            (None, Some(at)) => Some(PoolWait::Until(at)),
            (None, None) => None,
        }
    }

    fn stranded(&mut self) {
        self.stepper_mut().stranded = true;
    }

    /// A lane query that panics counts as not ready: the frame waits for the next check.
    fn is_ready(&self, now: Instant) -> bool {
        let step = self.stepper();
        catch_unwind(AssertUnwindSafe(|| match (step.marker, step.not_before) {
            (Some(marker), _) => step.run.as_ref().is_none_or(|run| {
                let lanes = &run.core.runtime.lanes;
                match &step.retirement {
                    Some(slot) => lanes.retired(slot),
                    None => lanes.is_dead() || lanes.reached(marker),
                }
            }),
            (None, at) => at.is_none_or(|at| now >= at) || step.progressed(),
        }))
        .unwrap_or(false)
    }
}

/// The steps of a graph's frame. Holds its run only while it serves one, so a pooled frame keeps nothing alive.
struct GraphStep<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> {
    run: Option<Arc<Run<Q, L>>>,
    kind: Kind,
    /// The retirement the frame waits for, kept so that a drop can tell whether the timeline may still be using what
    /// the quantum holds.
    retirement: Option<Arc<RetireSlot>>,
    /// A marker the frame waits for in its lane's lane heap.
    marker: Option<Marker>,
    /// The time before which the frame does not run (the deadline heap); a retried stage's backstop.
    ///
    /// A killed frame under an earlier deadline leaves the heap only when that deadline is reached, and until then
    /// holds what it owns, so a long deadline keeps a killed quantum's run alive: use short ones.
    not_before: Option<Instant>,
    /// A retried stage's: each lane's completed count when it retried; any lane past it ends the wait.
    seen: Vec<u64>,
    /// Whether the stage was retried and has not run again.
    retried: bool,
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
    /// A completion's host work, until the frame's end.
    host: Option<Arc<HostCell>>,
    /// The pool let the frame go unrun: its drop only frees memory.
    stranded: bool,
}

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> Drop for GraphStep<Q, L> {
    /// A frame dropped while it serves its run: if the timeline or the host may still use what the quantum holds (a
    /// marker, a retirement or host work not reached) the frame is let go with its claim and the quantum stays live,
    /// stranded or not. Otherwise, if the pool let it go unrun it is dropped plainly and nothing more of the quantum
    /// runs; otherwise the quantum fails and the frame ends as a dead one. So a drop is safe on any thread, whenever
    /// it comes.
    fn drop(&mut self) {
        let Some(run) = self.run.take() else {
            return;
        };
        if self.host.as_ref().is_some_and(|host| !host.done()) || self.unreached(&run) {
            mem::forget(self.host.take());
            mem::forget(run);
            return;
        }
        if self.stranded {
            // Plain only if no work of the quantum is left on the timeline; a query that panics counts as work left.
            let left = catch_unwind(AssertUnwindSafe(|| {
                self.holds
                    .is_some_and(|m| !run.core.runtime.lanes.reached(m))
                    || run.unreached_markers().next().is_some()
            }))
            .unwrap_or(true);
            if left {
                mem::forget(run);
            }
            return;
        }
        self.lost(&run);
    }
}

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> GraphStep<Q, L> {
    fn new() -> Self {
        Self {
            run: None,
            kind: Kind::Idle,
            retirement: None,
            marker: None,
            not_before: None,
            seen: Vec::new(),
            retried: false,
            result: None,
            held: AtomicBool::new(false),
            inputs: Vec::new(),
            waits: Vec::new(),
            holds: None,
            host: None,
            stranded: false,
        }
    }

    /// Makes the step serve `work`; returns the work's header.
    fn fill(&mut self, work: Work<Q, L>) -> FrameHeader {
        self.kind = work.kind;
        self.retirement = None;
        self.marker = None;
        self.not_before = None;
        self.retried = false;
        match work.wait {
            Some(Waiting::Retired(slot, marker)) => {
                self.retirement = Some(slot);
                self.marker = Some(marker);
            }
            Some(Waiting::Marker(marker)) => self.marker = Some(marker),
            Some(Waiting::Retry) => self.retry(&work.run),
            None => {}
        }
        self.run = Some(work.run);
        self.holds = work.holds;
        *self.held.get_mut() = false;
        self.host = work.host;
        work.header
    }

    /// Hands a frame that waits for no host work back through the pool's router. A frame the pool refuses is stranded (`GraphWorkPool::strand`), whichever thread hands it over: nothing
    /// here ends a quantum on it.
    fn route(mut frame: TypedFrame<GraphFrame<Q, L>>) {
        let step = frame.stepper_mut();
        let Some(run) = step.run.clone() else {
            return;
        };
        // A pool that was forced complete takes no more frames: a refused frame is stranded.
        let Err(frame) = run.core.pool.offer_by_hash(frame) else {
            return;
        };
        run.core.pool.strand(frame.into_box());
    }

    /// Waits for progress on any lane, or the backstop.
    fn retry(&mut self, run: &Run<Q, L>) {
        let runtime = &run.core.runtime;
        let lanes = &runtime.lanes;
        self.seen.clear();
        self.seen
            .extend((0..lanes.len()).map(|i| lanes.lane_unchecked(LaneId(i as u16)).completed()));
        self.not_before = Some(runtime.clock.now() + runtime.retry_backstop);
        self.retried = true;
    }

    /// Whether a lane of a retried stage is past where it was at the retry.
    fn progressed(&self) -> bool {
        let Some(run) = self.run.as_ref().filter(|_| self.retried) else {
            return false;
        };
        let lanes = &run.core.runtime.lanes;
        self.seen
            .iter()
            .enumerate()
            .any(|(i, &seen)| lanes.lane_unchecked(LaneId(i as u16)).completed() > seen)
    }

    /// Whether the timeline may still use what the quantum holds: the frame's marker, or what it was handed over to
    /// wait for, is not reached.
    fn unreached(&self, run: &Run<Q, L>) -> bool {
        let lanes = &run.core.runtime.lanes;
        self.marker.is_some_and(|marker| {
            !catch_unwind(AssertUnwindSafe(|| lanes.reached(marker))).unwrap_or(false)
        }) || self.retirement.as_ref().is_some_and(|slot| !slot.arrived())
    }

    /// The frame was lost while it served `run`: the quantum fails, and the frame ends as a dead one.
    fn lost(&mut self, run: &Arc<Run<Q, L>>) {
        match self.kind.stage() {
            Some(stage) => run.fail(
                stage,
                StageError::Fatal("a frame of the stage was given up".into()),
            ),
            None => run.fail_timeline("a frame of the quantum was given up".into()),
        }
        run.publishing(|next| run.end(self, false, next));
    }
}

impl<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static> Stepper for GraphStep<Q, L> {
    type Terminal = ();
    type Parker = Option<FrameHeader>;
    type AfterRecycle = ();

    fn execute_step(&mut self) -> Result<(), FrameError> {
        if let (Kind::Stage(stage), Some(run)) = (self.kind, &self.run) {
            if self.retried {
                let counts = &run.core.runtime.retries;
                let woken = if self.progressed() {
                    &counts.progress
                } else {
                    &counts.backstops
                };
                woken.fetch_add(1, Ordering::Relaxed);
                self.retried = false;
            }
            self.result = run.run_stage(stage, &mut self.inputs, &mut self.waits, &self.held);
        }
        Ok(())
    }

    /// Parks a frame made from queued work that waits; else ends the work and carries on with what follows: parks
    /// for its wait, or advances in place when the header keeps its id and kill switch.
    fn next_step(&mut self, header: &FrameHeader) -> NextStep<Self> {
        if self.kind.parks_in_host(self.host.as_ref()) {
            return NextStep::Park(None);
        }
        let Some(run) = self.run.take() else {
            return NextStep::Finish(());
        };
        let mut next = None;
        run.end(self, true, &mut next);
        let Some(work) = next else {
            return NextStep::Finish(());
        };
        if work.parks() {
            let header = self.fill(work);
            return NextStep::Park(Some(header));
        }
        if work.header.id_hash() != header.id_hash()
            || work.header.kill_switch().is_some() != header.kill_switch().is_some()
        {
            run.core.publish(work);
            return NextStep::Finish(());
        }
        let header = self.fill(work);
        NextStep::Advance {
            routing_hash: header.routing_hash(),
            placement: Some((header.routing_policy(), header.origin())),
        }
    }

    fn sink(&self) -> Arc<dyn FrameSink> {
        let run = self
            .run
            .as_ref()
            .expect("a frame advances only while it serves its run");
        run.core.pool.clone()
    }

    /// Hands a frame that waits to its stage's host handle or, for a retirement, a marker or a time, back
    /// through the pool's router. The handle offers the frame back, on the thread that fires it, once the work is done.
    fn park(mut frame: TypedFrame<GraphFrame<Q, L>>, header: Option<FrameHeader>) {
        if let Some(header) = header {
            *frame.header_mut() = header;
        }
        let step = frame.stepper_mut();
        if step.run.is_none() {
            return;
        }
        if !step.kind.parks_in_host(step.host.as_ref()) {
            return Self::route(frame);
        }
        let Some(host) = step.host.take() else {
            return Self::route(frame);
        };
        host.park(Box::new(move |host| {
            let mut frame = frame;
            frame.stepper_mut().host = Some(host);
            Self::route(frame);
        }));
    }

    fn abandoned(&mut self, alive: bool) {
        let Some(run) = self.run.take() else {
            return;
        };
        if alive {
            self.lost(&run);
        } else {
            run.publishing(|next| run.end(self, false, next));
        }
    }

    fn failed(&mut self, error: FrameError) {
        let Some(run) = self.run.take() else {
            return;
        };
        let held = self.held.load(Ordering::Relaxed);
        run.publishing(|next| match self.kind {
            Kind::Stage(stage) => {
                if run.stage_errored(stage, error, held, next) {
                    run.finish_one(Ends::OwnFrame, next);
                }
            }
            _ => run.end(self, true, next),
        });
    }

    fn take_terminal(&mut self, (): ()) {}

    fn after_recycle((): ()) {}

    fn reset(&mut self, header: &mut FrameHeader) {
        // Ordered, with no kill switch, the default policy and no origin: what the next work's header replaces.
        *header = FrameHeader::new(0);
        self.run = None;
        self.kind = Kind::Idle;
        self.retirement = None;
        self.marker = None;
        self.not_before = None;
        self.retried = false;
        self.result = None;
        self.holds = None;
        self.host = None;
        self.held.store(false, Ordering::Relaxed);
    }
}

/// Makes the frames of a graph's work items.
fn frame_factory<Q: Send + Sync + 'static, L: Timeline + ?Sized + 'static>(
    recycler: Recycler<GraphFrame<Q, L>>,
) -> FrameFactory<Work<Q, L>, GraphFrame<Q, L>> {
    FrameFactory::without_origin(
        move |_, work| {
            let mut step = GraphStep::new();
            let header = step.fill(work);
            StepFrame::new(header, step, recycler.clone())
        },
        |work, frame: &mut TypedFrame<GraphFrame<Q, L>>| {
            let header = frame.stepper_mut().fill(work);
            *frame.header_mut() = header;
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
/// `CrossGraphEdgesTest` (the parts that apply: timeline-graph capture, transfer lanes, workspaces and graph
/// recycling have no counterpart here). Frames are run by hand, the way an executor runs them, from
/// the graph's source.
#[cfg(all(test, not(loom)))]
#[path = "../tests/unit/stage_graph/tests.rs"]
mod tests;

#[cfg(all(test, not(loom)))]
#[path = "../tests/unit/stage_graph.rs"]
mod stepping;
