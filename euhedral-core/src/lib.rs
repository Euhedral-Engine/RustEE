// verus: trusted
//! Frames, frame pools and pipelines executed by the Euhedral control plane.
//!
//! - [`frames`]: the [`Frame`](frames::Frame) trait every unit of work implements, and the stock
//!   frames.
//! - [`generics`]: the interfaces frames flow through, and executors.
//! - [`impls`]: pools that recycle finished frames, the default executor, and the default object a
//!   lattice clones onto each core: a fragment feeding an executor (upstream package `impl`).
//! - [`ingest`]: sinks that feed frames into a lattice from outside it: a queue producers offer
//!   to, a fixed batch, a single frame, and a runner of typed pipelines.
//! - [`config`]: how a lattice, its fragments, caches and idle workers are set up, and where each
//!   clone of a control-plane object runs.
//! - [`control_plane`]: the lattice where frames enter, and the shard per socket that places a
//!   clone of an object on each effective core and routes frames among them; the fragment that
//!   runs a core's frames on pinned workers, and the core-local cache that holds them.
//! - [`flow_control`]: the lattice frames flow down through and demand flows up through: edges,
//!   routing vertices, upstream handles and each worker's scheduler over them.
//! - [`metrics`]: the latency, throughput, in-progress and backlog meters of each worker and
//!   cache, recorded without locks when a registry is configured, and snapshots of them.
//! - [`utils`]: math, spin waiting, timing, flow statistics and calibration for the control plane.
//!
//! A frame is owned by whoever holds its `Box`: queues, executors and pools move it rather than
//! share it, so a frame needs no locking and is never touched by two threads at once.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![cfg_attr(
    test,
    allow(
        clippy::disallowed_types,
        clippy::disallowed_methods,
        reason = "test fixtures lock their records and run peer threads"
    )
)]

#[cfg(not(verus_keep_ghost))]
pub mod config;
#[cfg(not(verus_keep_ghost))]
pub mod control_plane;
#[cfg(not(verus_keep_ghost))]
pub mod flow_control;
#[cfg(not(verus_keep_ghost))]
pub mod frames;
#[cfg(not(verus_keep_ghost))]
pub mod generics;
#[cfg(not(verus_keep_ghost))]
pub mod impls;
#[cfg(not(verus_keep_ghost))]
pub mod ingest;
#[cfg(not(verus_keep_ghost))]
pub mod metrics;
#[cfg(not(verus_keep_ghost))]
pub mod utils;

/// Compiles and runs the examples in the crate README as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;

#[cfg(verus_keep_ghost)]
#[allow(
    unused_imports,
    reason = "Verus requires its prelude at the crate root"
)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[allow(
    dead_code,
    reason = "native adapters call the shared ingest and frame operations"
)]
mod verus;

#[cfg(verus_keep_ghost)]
pub mod frame_ordering {
    pub use crate::verus::frame_ordering_receipts::{
        SeedDraw, SwitchRead, SwitchWrite, acquire_observes_release,
    };
    pub use crate::verus::header_values::{
        _VERUS_VERIFIED_new_stopped_switch as new_stopped_switch,
        _VERUS_VERIFIED_sample_liveness as sample_liveness,
        _VERUS_VERIFIED_stop_shared as stop_shared,
    };
    pub use crate::verus::pipeline_routing::{_VERUS_VERIFIED_draw_seed as draw_seed, new_seed};
    pub use euhedral_weak_memory::thread_view::ViewSeen;
}

#[cfg(verus_keep_ghost)]
pub mod generic_ordering {
    pub mod downstream {
        pub use crate::verus::downstream_publication::{
            Finish, Notice, Post, Publication, Writer, actual, order, sc_write,
        };
    }

    pub mod drain {
        pub use crate::verus::drain_state::{
            CLOSED, Change, Decision, ResultOfChange, State, acquires, permitted,
        };
    }

    pub mod key {
        pub use crate::verus::key_home::{Exchange, Home, Update, owns};
    }

    pub mod pacing {
        pub use crate::verus::key_pacing::{
            Backoff, Pacing, Reset, clamp, deadline, duration, initial, nanos, ready, valid,
            window, wrote,
        };
    }

    pub mod source {
        pub use crate::verus::source_claim::{Attempt, Gate, Permit, Release};
    }

    pub use euhedral_weak_memory::thread_view::ViewSeen;
}
