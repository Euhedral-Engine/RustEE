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
//!
//! By design, `euhedral-gpu` provides no blocking host wait on a
//! [`Marker`](euhedral_graph::Marker). Callers releasing memory after queued submissions use the
//! non-blocking retirement path: arm a [`RetireSlot`](euhedral_graph::RetireSlot) via
//! [`LaneControl::notify_retired`](euhedral_graph::LaneControl::notify_retired) or retire through
//! [`RetirePool`](crate::RetirePool) (with `complete_gracefully` and `on_complete` when draining).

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
pub use module::{Kernel, Module, over_shared_limit, validate_occupancy_block_threads};
pub use stream::{Enqueue, POISONED_STATUS, RawStream, RetireTicket, Stream, check_pitched};
