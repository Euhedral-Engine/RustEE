//! No-wait dataflow on the Euhedral control plane: sequencing, joins, lanes, work pools
//! and stage graphs.
//!
//! The dataflow has no waits by design. Work is *submitted* and returns at once, and what follows it
//! starts on one of two events:
//! - **the submission** (a timeline successor orders itself behind the predecessor's [`Marker`] on
//!   the timeline);
//! - **the completion**: a frame that waits in a [`WorkPool`] until its marker is reached (or its timeline
//!   callback marks the wait done, or its failure domain is declared dead).
//!
//! No stage frame takes a lock of its own. A [`StageGraph`]'s per-quantum state is a pooled run, handed from stage to
//! stage by counts, plain fields and closable stacks, and after warm-up a quantum allocates nothing. The pools of runs
//! and frames are bounded multi-consumer queues, whose consumer side is a try-claim that a take retries (a bounded
//! number of polls) instead of waiting on.
//!
//! No piece owns a thread. The sources, such as [`WorkPool`], are
//! `LatticeSource`s that the lattice's own requests drive, and the rest are structures run from frame callbacks.
//!
//! | Piece | Module | What it is |
//! |---|---|---|
//! | [`Sequencer`] | [`sequencer`] | execute in any order, conclude in offer order |
//! | [`LanePool`], [`Marker`], [`Timeline`], [`FailureDomain`], [`merge_marker`] | [`lanes`] | lanes, markers and a failure domain's dead flag |
//! | [`RetireSlot`] | [`retire_slot`] | one-shot retirement status slot |
//! | [`HostCompletion`], [`HostFire`] | [`host_completion`] | one-shot host work completion handle and fire handle |
//! | [`StageGraph`], [`StageCx`], [`GateSource`], [`GateTarget`] | [`stage_graph`] | static stage DAGs run per quantum and custom runner extension points |
//! | [`WorkPool`], [`WorkSource`], [`Deferred`] | [`work_pool`] | partitions of work for a lattice; frames that wait until ready |
//! | [`TrackedWorkPool`] | [`graph_work_pool`] | `WorkPool` wrapper with live-unit tracking and graceful drain |
//! | [`Clock`] | [`clock`] | wall or stepped clock |
//!
//! Every public type, constant, and helper is also re-exported at the crate root. Types of `euhedral-core` (`Frame`,
//! `LatticeSource`, ...) are not: import them from `euhedral_core`.
//!
//! Feature: `testing` adds `testing::FakeTimeline`, `testing::StepClock`, and `testing::stage::StageHarness`.

// Modules that need `unsafe` (`Sequencer`, `StageGraph`, `HostCompletion`) allow
// it themselves, each use with a `// SAFETY:` comment; nowhere else.
#![deny(unsafe_code)]
#![cfg_attr(
    test,
    allow(
        clippy::disallowed_types,
        clippy::disallowed_methods,
        reason = "test fixtures lock their records and run peer threads"
    )
)]
pub mod clock;
pub mod graph_work_pool;
pub mod host_completion;
pub mod lanes;
pub mod retire_slot;
pub mod sequencer;
pub mod stage_graph;
pub(crate) mod sync;
#[cfg(feature = "testing")]
pub mod testing;
pub mod work_pool;

pub use clock::Clock;
pub use euhedral_hardware_utils::monitor::ThreadUsage;
pub use graph_work_pool::TrackedWorkPool;
pub use lanes::{
    ControlError, FailureDomain, LaneControl, LaneId, LanePool, LanePoolBuilder, Marker, QueueId,
    Timeline, merge_marker,
};
pub use retire_slot::RetireSlot;
pub use sequencer::{DEFAULT_TICKETS, Entry, Progress, Sequencer, Slot, Ticket, TicketsRefused};
pub use stage_graph::{
    DEFAULT_POOLED_FRAMES, DEFAULT_POOLED_RUNS, DEFAULT_RETRY_BACKSTOP, EdgeKind, ExternalEdge,
    Gate, GateRef, GateSource, GateTarget, GraphError, GraphRuntime, HostCompletion, HostFire,
    Placement, QuantumOutcome, QuantumRef, RetryCounts, Stage, StageCx, StageError, StageGraph,
    StageGraphSpec, StageId, StageSpec, StartError, Submitted,
};

pub use work_pool::{
    DEFAULT_CHUNK, Deferrable, Deferred, Readiness, Wait, WorkPool, WorkPoolError, WorkPoolSpec,
    WorkSource, WorkSourceSpec,
};

/// Compiles and runs the examples in the crate README as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;
