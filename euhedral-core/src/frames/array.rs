use super::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame, execute_all};
use crate::impls::Recycler;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

/// A frame that runs a fixed batch of frames inline, in order.
///
/// Each live member is executed in order, stopping at the first error (which becomes the batch's
/// error). Inner frames are never finalized (`do_finally`, `do_finally_with_error`, and `recycle`
/// are not called on them).
///
/// When a pooled batch returns to its [`Recycler`] (after completion, kill, or an inner error), it
/// retains its inner frames (executed, dead/skipped, or unrun after an error) until the next owner
/// takes them back via [`replace`](Self::replace) or the recycler drops the batch.
pub struct ArrayFrame {
    frames: Box<[FrameBox]>,
    recycler: Option<Recycler<ArrayFrame>>,
}

impl ArrayFrame {
    /// An ordered batch that dies with `kill_switch` and is dropped when it finishes.
    pub fn new(
        id_hash: u64,
        frames: impl Into<Box<[FrameBox]>>,
        kill_switch: Option<Arc<AtomicBool>>,
    ) -> TypedFrame<Self> {
        Self::with_recycler(id_hash, frames, None, kill_switch)
    }

    /// A batch that returns to `recycler` when it finishes, is killed, or fails.
    ///
    /// The returned batch retains all of its inner frames (without finalizing them) until the next
    /// owner takes them back via [`replace`](Self::replace) or the recycler drops the batch.
    pub fn with_recycler(
        id_hash: u64,
        frames: impl Into<Box<[FrameBox]>>,
        recycler: Option<Recycler<ArrayFrame>>,
        kill_switch: Option<Arc<AtomicBool>>,
    ) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::with_kill_switch(id_hash, kill_switch),
            Self {
                frames: frames.into(),
                recycler,
            },
        )
    }

    pub fn frames(&self) -> &[FrameBox] {
        &self.frames
    }

    /// Swaps in a new batch and hands back the previous one.
    ///
    /// On a recycled batch, the returned slice still holds the previous run's inner frames
    /// (executed, dead/skipped, or unrun after an error), none of which were finalized.
    pub fn replace(&mut self, frames: impl Into<Box<[FrameBox]>>) -> Box<[FrameBox]> {
        std::mem::replace(&mut self.frames, frames.into())
    }
}

impl Frame for ArrayFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        execute_all(self.frames.iter_mut())
    }

    fn recycle(frame: TypedFrame<Self>) {
        Recycler::recycle_owned(frame, |frame| frame.recycler.as_ref());
    }
}

#[cfg(test)]
#[path = "../../tests/unit/frames/array.rs"]
mod tests;
