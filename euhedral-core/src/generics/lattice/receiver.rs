use super::LatticeTerminal;
use crate::frames::{Failure, FrameBox};
use crate::generics::generic_defaults as defaults;
use std::any::Any;

/// Receives frames and terminal notifications from a source.
pub trait LatticeReceiver: LatticeTerminal {
    /// Takes ownership of the frame.
    fn push(&self, frame: FrameBox);

    /// Signals that the source has finished pushing frames.
    fn on_complete(&self);

    /// Reports a source failure.
    fn on_error(&self, error: Failure);

    /// Runs an action immediately by default.
    ///
    /// If you coordinate source access, override this method to run actions exactly
    /// once in submission order, one at a time outside any pull or request. Run
    /// immediately when idle. Otherwise hand off to the worker releasing the source
    /// without waiting.
    fn serialize(&self, action: Box<dyn FnOnce() + Send>) {
        defaults::invoke(action);
    }

    /// Returns an erased receiver handle for direct dispatch, if available.
    #[doc(hidden)]
    fn fast_receiver_erased(&self) -> Option<Box<dyn Any>> {
        defaults::absent()
    }
}
