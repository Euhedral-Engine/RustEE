use super::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame, execute_all};
use crate::impls::Recycler;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

/// A frame that runs a fixed batch of frames inline, in order.
///
/// Each member that is alive is executed; members are not finalized, and the first member error
/// ends the batch and becomes the batch's error.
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

    /// A batch that returns to `recycler` when it finishes.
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

    /// Swaps in a new batch and hands back the old one.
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
#[path = "../../tests/unit/frames/array/tests.rs"]
mod tests;
