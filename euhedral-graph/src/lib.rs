//! No-wait dataflow on the Euhedral control plane: sequencing, joins, device lanes, work pools
//! and stage graphs.
//!
//! The dataflow has no waits by design. Work is *submitted* and returns at once, and what follows it
//! starts on one of two events:
//! - **the submission** (a device successor orders itself behind the predecessor's [`Marker`] on
//!   the device);
//! - **the completion**: a frame that waits in a [`WorkPool`] until its marker is reached (or its device
//!   callback marks the wait done, or its failure domain is declared dead), or one `euhedral-io`'s `AsyncIo` finds when a lattice worker runs its poll frame.
//!
//! No stage frame takes a lock of its own. A [`StageGraph`]'s per-quantum state is a pooled run, handed from stage to
//! stage by counts, plain fields and closable stacks, and after warm-up a quantum allocates nothing. The pools of runs
//! and frames are bounded multi-consumer queues, whose consumer side is a try-claim that a take retries (a bounded
//! number of polls) instead of waiting on.
//!
//! No piece owns a thread. The sources ([`WorkPool`], [`LaneSource`], and `euhedral-io`'s `AsyncIo`) are
//! `LatticeSource`s that the lattice's own requests drive, and the rest are structures run from frame callbacks.
//!
//! | Piece | Module | What it is |
//! |---|---|---|
//! | [`Sequencer`] | [`sequencer`] | execute in any order, conclude in offer order |
//! | [`LanePool`], [`Marker`], [`DeviceQueue`], [`FailureDomain`] | [`lanes`] | device lanes, markers and a failure domain's dead flag |
//! | [`StageGraph`] | [`stage_graph`] | static stage DAGs run per quantum |
//! | [`WorkPool`] | [`work_pool`] | partitions of work for a lattice; frames that wait until ready |
//!
//! Every public type is also re-exported at the crate root. Types of `euhedral-core` (`Frame`,
//! `LatticeSource`, ...) are not: import them from `euhedral_core`.
//!
//! Feature: `testing` adds `testing::FakeDevice` and `testing::StageHarness`. Asynchronous
//! file and socket I/O (`AsyncIo`) is in `euhedral-io`.

// Modules that need `unsafe` (`Sequencer`, `StageGraph`, `HostCompletion`, `RetireSlot`, `LaneSource`, `testing::lanes`) allow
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
pub(crate) mod graph_work_pool;
pub(crate) mod host_completion;
pub mod lane_source;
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
pub use lane_source::{
    Deliver, DeliveryRefused, GroupId, LaneCx, LaneGroupsError, LaneInputs, LaneIntakes,
    LaneMetrics, LaneSource, LaneState, LaneSubmit, LaneWork, Outcome, Retired, UnknownLane,
};
pub use lanes::{
    ControlError, DeviceQueue, FailureDomain, LaneControl, LaneId, LanePool, LanePoolBuilder,
    Marker, QueueId,
};
pub use retire_slot::{RetireSlot, RetireTarget};
pub use sequencer::{DEFAULT_TICKETS, Entry, Progress, Sequencer, Slot, Ticket, TicketsRefused};
pub use stage_graph::{
    DEFAULT_RETRY_BACKSTOP, EdgeKind, ExternalEdge, Gate, GateRef, GraphError, GraphRuntime,
    HostCompletion, HostFire, Placement, QuantumOutcome, QuantumRef, RetryCounts, Stage, StageCx,
    StageError, StageGraph, StageGraphSpec, StageId, StageSpec, StartError, Submitted,
};

pub use work_pool::{
    Deferrable, Readiness, Wait, WorkPool, WorkPoolError, WorkPoolSpec, WorkSource,
};

/// Compiles and runs the examples in the crate README as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;
