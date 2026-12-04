//! Asynchronous, backend-neutral GPU access on the Euhedral control plane.
//!
//! Streams are device lanes, markers order work across streams on the device, retirement is a completion that
//! continues as a frame, kernels are loaded at run time, and a recurring sequence of submissions is recorded once and
//! replayed. Nothing here waits on the device from a lattice worker.
//!
//! | Piece | Module | What it is |
//! |---|---|---|
//! | [`Gpu`], [`Stream`], [`Enqueue`] | `api` | a device, an ordered queue of device work, and what a submission enqueues |
//! | [`Lane`], [`open_shared_lanes`], [`SharedLanes`] | `api`, `lanes` | a lane that any worker submits to through `&self`, and a device's lanes as a typed pool of them |
//! | [`Module`], [`Kernel`], [`Args`] | `api`, `args` | code loaded at run time and its typed arguments |
//! | [`Sequence`], [`Graph`] | `api` | a recurring sequence of submissions, recorded once and replayed |
//! | [`GraphCache`], [`SharedGraphCache`], [`GraphHold`] | `graph_cache`, `hold` | graphs by key: a hit updates and replays, a miss records; on shared lanes, instances per key for any number of workers, and the values the work reads held by the caller |
//! | [`open_lane_sources`], [`LaneSpec`] | `lanes` | a device's streams as lane sources: a pool, its intakes and a `LaneSource` per lane |
//! | [`retire_into`], [`RetireListener`] | `retire`, `api` | retirement: each armed retirement delivers exactly one completion (carrying the device error status on fault), the owner drains and dispatches, and it continues as a frame offered to the caller's sink |
//! | [`ModuleCache`] | `module_cache` | compiled modules keyed by a content hash |
//! | `fake::FakeGpu` (feature `fake`) | `fake` | a stepped device for tests, with no wall clock |
//! | `cuda::CudaGpu` (feature `cuda`) | `cuda` | the CUDA backend on `euhedral-memory`'s driver and context |
//!
//! Every public type is also re-exported at the crate root. The README has the key concepts and a runnable example.

#![cfg_attr(
    test,
    allow(
        clippy::disallowed_types,
        clippy::disallowed_methods,
        reason = "test fixtures lock their records and run peer threads"
    )
)]

mod api;
mod args;
#[cfg(feature = "cuda")]
pub mod cuda;
mod error;
#[cfg(feature = "fake")]
pub mod fake;
mod graph_cache;
mod handles;
mod hold;
mod instances;
#[cfg(any(feature = "fake", feature = "cuda"))]
mod kept;
mod lanes;
mod module_cache;
mod poison;
mod retire;
mod ring;
mod shape;
mod spans;
mod sync;
mod tensor_map;
#[cfg(test)]
#[path = "../tests/common/scratch.rs"]
mod test_scratch;

pub use api::{
    CompileOptions, DeviceAttributes, Enqueue, Gpu, Graph, Kernel, KernelOptions, Lane,
    LaneEnqueue, LaneStream, Lanes, Module, POISONED_STATUS, RawStream, Rerecorded, RetireListener,
    RetireTicket, Sequence, Stream, StreamOptions, StreamPriority,
};
pub use args::{ArgMismatch, Args, Dim3, KernelArg, Launch, MAX_ALIGN, MAX_ARGS};
pub use error::GpuError;
pub use graph_cache::{
    DEFAULT_FAILED_AGE_OUT_USES, DEFAULT_GRAPHS, GraphBody, GraphCache, GraphStats,
    MAX_FAILED_RECORDINGS, Ran, SharedGraphCache,
};
pub use hold::GraphHold;
pub use lanes::{LaneSpec, OpenedLanes, SharedLanes, open_lane_sources, open_shared_lanes};
pub use module_cache::{CacheKey, KeyMaterial, ModuleCache, cache_key};
pub use poison::Poison;
pub use retire::{OnceFrame, RetireError, UNPOLLED_RETIREMENTS, retire_into, retire_into_with};
pub use shape::{CopyKind, Fingerprint, ShapeHasher};
pub use spans::Span;
pub use tensor_map::{
    Interleave, L2Promotion, MAX_RANK, MapDataType, OobFill, Swizzle, TensorMap, TiledMap,
};

/// Compiles and runs the examples in the crate README as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;
