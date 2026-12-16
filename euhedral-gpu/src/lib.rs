//! Asynchronous, backend-neutral GPU access on the Euhedral control plane.
//!
//! Streams are device lanes, markers order work across streams on the device, retirement is a
//! completion that continues as a frame, kernels are loaded at run time, and a recurring sequence
//! of submissions is recorded once and replayed. Nothing here waits on the device from a lattice
//! worker.
//!
//! | Piece | Module | What it is |
//! |---|---|---|
//! | [`Gpu`], [`Stream`], [`Enqueue`] | `api` | a device, an ordered queue of device work, and what a submission enqueues |
//! | [`Lane`], [`open_shared_lanes`], [`SharedLanes`], [`SubmitGate`] | `api`, `lanes` | a lane that any worker submits to through `&self`, typed lane pools, and the shared/exclusive submission gate |
//! | [`Module`], [`Kernel`], [`Args`] | `api`, `args` | code loaded at run time and its typed arguments |
//! | [`Sequence`], [`Graph`] | `api` | a recurring sequence of submissions, recorded once and replayed |
//! | [`GraphCache`], [`SharedGraphCache`], [`EvictionPolicy`], [`GraphHold`] | `graph_cache`, `lanes` | graphs by key with pluggable eviction ([`LruEviction`], [`LfuEviction`]): a hit updates and replays, a miss records; on shared lanes, instances per key for any number of workers, and caller-held values |
//! | [`RetirePool`], [`RetirePoolSpec`], [`RetireNotify`], [`retire_into`] | `retire` | direct callback-fed pullable retirement source with forced and graceful completion |
//! | [`EventPool`], [`EventQuery`], [`SlotReservation`], [`EventPin`] | `event_pool` | lock-free pool of reusable event slots with monotonic marker numbers and reference-counted pins |
//! | [`ModuleCache`] | `module_cache` | compiled modules keyed by a content hash |
//! | `fake::FakeGpu` (feature `fake`) | `fake` | a stepped device for tests, with no wall clock |
//! | `cuda::CudaGpu` (feature `cuda`) | `cuda` | the CUDA backend on `euhedral-memory`'s driver and context |
//! | `vulkan::VulkanGpu` (feature `vulkan`) | `vulkan` | the Vulkan 1.2+ backend on `euhedral-memory`'s dynamically loaded `VulkanDevice` |
//!
//! Every public type is also re-exported at the crate root. The README has the key concepts and a
//! runnable example.

#![cfg_attr(
    test,
    allow(
        clippy::disallowed_types,
        clippy::disallowed_methods,
        reason = "test fixtures lock their records and run peer threads"
    )
)]

pub mod api;
pub mod args;
#[cfg(feature = "cuda")]
pub mod cuda;
pub mod error;
pub mod event_pool;
#[cfg(feature = "fake")]
pub mod fake;
pub mod graph_cache;
pub mod lanes;
pub mod module_cache;
pub mod retire;
pub mod shape;
mod sync;
pub mod tensor_map;
#[cfg(test)]
#[path = "../tests/common/scratch.rs"]
mod test_scratch;
#[cfg(feature = "vulkan")]
pub mod vulkan;

pub use api::{
    CompileOptions, DeviceAttributes, Enqueue, Gpu, Graph, Kernel, KernelOptions, Lane,
    LaneEnqueue, LaneStream, Lanes, Module, POISONED_STATUS, RawStream, Rerecorded, RetireTicket,
    Sequence, Stream, StreamOptions, StreamPriority,
};
pub use args::{ArgMismatch, Args, Dim3, KernelArg, Launch, MAX_ALIGN, MAX_ARGS};
pub use error::GpuError;
pub use euhedral_core::frames::OnceFrame;
pub use event_pool::{EventPin, EventPool, EventQuery, SlotReservation};
pub use graph_cache::{
    CacheCore, DEFAULT_FAILED_AGE_OUT_USES, DEFAULT_GRAPHS, EvictionPolicy, FailedOutcome,
    GraphBody, GraphCache, GraphStats, KeyStates, LfuEviction, LruEviction, MAX_FAILED_RECORDINGS,
    MarkOutcome, Ran, SeeOutcome, SharedGraphCache,
};
pub use lanes::{
    ExclusiveSubmitGuard, GraphHold, Kept, Poison, SharedLanes, SharedSubmitGuard, Span, SpanBook,
    SubmitGate, open_shared_lanes,
};
pub use module_cache::{CacheKey, KeyMaterial, ModuleCache, cache_key};
pub use retire::{
    Continuation, DEFAULT_RETIRE_CHUNK_SIZE, Parcel, RetireError, RetireNotify, RetirePool,
    RetirePoolSpec, Retirements, SlotNotify, retire_into, retire_into_with,
};
pub use shape::{CopyKind, Fingerprint, ShapeHasher};
pub use tensor_map::{
    Interleave, L2Promotion, MAX_RANK, MapDataType, OobFill, Swizzle, TensorMap, TiledMap,
};

/// Compiles and runs the examples in the crate README as doctests.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;
