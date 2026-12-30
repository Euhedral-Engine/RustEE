//! The interfaces frames flow through: lattice sources, receivers and interceptors, and the
//! simpler hand-off points frames use themselves.

pub mod cloneable;
pub mod downstream_slot;
pub mod drain_count;
pub mod executor {
    pub use crate::frames::executor::{AbstractExecutor, contain_completion_panic};
}
pub mod key_slot;
pub mod lattice;
pub mod source_cell;

pub use cloneable::CloneableObject;
pub use downstream_slot::{AlreadyAttached, DownstreamSlot, FastReceiverRef, SourceComplete};
pub(crate) use downstream_slot::{FastReceiver, FastReceiverKind};
pub use drain_count::{DrainCount, RetireOutcome};
pub use executor::{AbstractExecutor, contain_completion_panic};
pub use key_slot::{KeyPacing, KeyPacingError, KeySlot};
pub use lattice::{LatticeInterceptor, LatticeReceiver, LatticeSource, LatticeTerminal};
pub use source_cell::{SourceCell, SourceGuard};

use crate::frames::FrameBox;

/// Accepts frames for scheduling, such as the next stage of a
/// [`PipelineFrame`](crate::frames::PipelineFrame).
pub trait FrameSink: Send + Sync {
    /// Takes `frame`, or hands that same frame back when it cannot.
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox>;
}

/// Takes ownership of frames handed back by the frames themselves, such as finished
/// [`CallbackFrame`](crate::frames::CallbackFrame)s.
///
/// Any `Fn(T) + Send + Sync` closure is a pusher.
pub trait FramePusher<T>: Send + Sync {
    fn push(&self, frame: T);
}

impl<T, P> FramePusher<T> for P
where
    P: Fn(T) + Send + Sync,
{
    fn push(&self, frame: T) {
        self(frame)
    }
}
