//! Application state attached to one stream and handed to each of its frames.

use std::any::Any;
use std::fmt;
use std::sync::Arc;

use euhedral_data_structures::sync::ClaimCell;

/// A value the application puts on a stream when it opens.
///
/// Every frame of that stream can reach it; it is dropped once, after the stream's last frame,
/// however the stream ends (finished, reset, killed or lost with its connection).
pub struct StreamState {
    value: Box<dyn Any + Send>,
}

impl StreamState {
    /// Wraps `value` as the state of one stream.
    pub fn new<T: Any + Send>(value: T) -> Self {
        Self {
            value: Box::new(value),
        }
    }

    pub(crate) fn into_slot(self) -> Arc<StateSlot> {
        Arc::new(StateSlot {
            cell: ClaimCell::new(self.value),
        })
    }
}

impl fmt::Debug for StreamState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StreamState").finish_non_exhaustive()
    }
}

/// Why [`ServerResponder::with_state`](crate::frame::ServerResponder::with_state) did not run its
/// closure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StateAccessError {
    /// The stream has no state.
    Absent,
    /// The state is not a value of the requested type.
    WrongType,
    /// Another frame of the same stream is using the state right now. Only a stream on an
    /// unordered route can see this: frames of an ordered stream run one after another.
    Busy,
}

impl fmt::Display for StateAccessError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Absent => f.write_str("stream has no state"),
            Self::WrongType => f.write_str("stream state has a different type"),
            Self::Busy => f.write_str("stream state is in use by another frame"),
        }
    }
}

impl std::error::Error for StateAccessError {}

/// Shared holder of one stream's state; the last `Arc` to go drops the value.
pub(crate) struct StateSlot {
    cell: ClaimCell<Box<dyn Any + Send>>,
}

impl fmt::Debug for StateSlot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StateSlot").finish_non_exhaustive()
    }
}

impl StateSlot {
    /// Runs `f` on the state as a `T`, without waiting if another frame holds it.
    pub(crate) fn with<T: Any, R>(
        &self,
        f: impl FnOnce(&mut T) -> R,
    ) -> Result<R, StateAccessError> {
        let mut guard = self.cell.try_claim().ok_or(StateAccessError::Busy)?;
        let value = guard
            .downcast_mut::<T>()
            .ok_or(StateAccessError::WrongType)?;
        Ok(f(value))
    }
}

/// Runs `f` on the optional slot's state, or reports that there is none.
pub(crate) fn with_slot<T: Any, R>(
    slot: Option<&Arc<StateSlot>>,
    f: impl FnOnce(&mut T) -> R,
) -> Result<R, StateAccessError> {
    slot.ok_or(StateAccessError::Absent)?.with(f)
}
