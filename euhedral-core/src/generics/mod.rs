//! The interfaces frames flow through: lattice sources, receivers and interceptors, and the
//! simpler hand-off points frames use themselves.

use crate::frames::runnable::invoke;
use crate::frames::{discard, dispatch_owner, on_error};

#[path = "base/batch.rs"]
mod generic_batch;
#[path = "base/defaults.rs"]
mod generic_defaults;
#[path = "base/execution.rs"]
mod generic_execution;

pub mod cloneable;
pub mod downstream_slot;
pub mod drain_count;
pub mod executor;
mod frame_pusher;
mod frame_sink;
pub mod key_slot;
pub mod lattice;
pub mod source_cell;

pub use cloneable::CloneableObject;
pub use downstream_slot::{AlreadyAttached, DownstreamSlot, FastReceiverRef, SourceComplete};
pub(crate) use downstream_slot::{FastReceiver, FastReceiverKind};
pub use drain_count::{DrainCount, RetireOutcome};
pub use executor::{AbstractExecutor, contain_completion_panic};
pub use frame_pusher::FramePusher;
pub use frame_sink::FrameSink;
pub use key_slot::{KeyPacing, KeyPacingError, KeySlot};
pub use lattice::{LatticeInterceptor, LatticeReceiver, LatticeSource, LatticeTerminal};
pub use source_cell::{SourceCell, SourceGuard};
