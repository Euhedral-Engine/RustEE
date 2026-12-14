//! Backend-neutral GPU traits and option types.
//!
//! - [`Gpu`]: a device that opens streams as lanes of a [`LanePool`](euhedral_graph::LanePool) and
//!   records recurring sequences.
//! - [`Stream`]: single-owner submitter of one ordered device queue (`&mut self`, `Send`, `!Sync`).
//! - [`Lane`], [`LaneEnqueue`], [`LaneStream`]: shared handle (`Send + Sync`) for concurrent worker
//!   submission through `&self`.
//! - [`Enqueue`]: owned-stream and sequence submission operations with value retention.
//! - [`Module`] and [`Kernel`]: runtime-loaded GPU code and entry points.
//! - [`Sequence`] and [`Graph`]: recurring submission sequences, recorded once and replayed.

pub mod device;
pub mod graph;
pub mod lane;
pub mod module;
pub mod stream;

pub use device::{
    CompileOptions, DeviceAttributes, Gpu, KernelOptions, StreamOptions, StreamPriority,
};
pub use graph::{Graph, Rerecorded, Sequence};
pub use lane::{Lane, LaneEnqueue, LaneStream, Lanes};
pub use module::{Kernel, Module};
#[cfg(any(feature = "fake", feature = "cuda"))]
pub(crate) use module::{over_shared_limit, validate_occupancy_block_threads};
#[cfg(any(feature = "fake", feature = "cuda"))]
pub(crate) use stream::check_pitched;
pub use stream::{Enqueue, POISONED_STATUS, RawStream, RetireTicket, Stream};
