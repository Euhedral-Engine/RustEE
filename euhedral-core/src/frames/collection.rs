use super::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame, execute_all};
use crate::impls::Recycler;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

/// A frame that runs the frames of any collection inline, in iteration order.
///
/// Behaves like [`ArrayFrame`](super::ArrayFrame) for collections that can grow or shrink between
/// runs, such as a `Vec` or `VecDeque` the owner refills.
pub struct CollectionFrame<C> {
    frames: C,
    recycler: Option<Recycler<CollectionFrame<C>>>,
}

impl<C> CollectionFrame<C>
where
    C: Send + 'static,
    for<'a> &'a mut C: IntoIterator<Item = &'a mut FrameBox>,
{
    /// An ordered batch that dies with `kill_switch` and is dropped when it finishes.
    pub fn new(id_hash: u64, frames: C, kill_switch: Option<Arc<AtomicBool>>) -> TypedFrame<Self> {
        Self::with_recycler(id_hash, frames, None, kill_switch)
    }

    /// A batch that returns to `recycler` when it finishes.
    pub fn with_recycler(
        id_hash: u64,
        frames: C,
        recycler: Option<Recycler<CollectionFrame<C>>>,
        kill_switch: Option<Arc<AtomicBool>>,
    ) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::with_kill_switch(id_hash, kill_switch),
            Self { frames, recycler },
        )
    }

    pub fn frames(&self) -> &C {
        &self.frames
    }

    pub fn frames_mut(&mut self) -> &mut C {
        &mut self.frames
    }

    /// Swaps in a new collection and hands back the old one.
    pub fn replace(&mut self, frames: C) -> C {
        std::mem::replace(&mut self.frames, frames)
    }
}

impl<C> Frame for CollectionFrame<C>
where
    C: Send + 'static,
    for<'a> &'a mut C: IntoIterator<Item = &'a mut FrameBox>,
{
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        execute_all(&mut self.frames)
    }

    fn recycle(frame: TypedFrame<Self>) {
        Recycler::recycle_owned(frame, |frame| frame.recycler.as_ref());
    }
}

#[cfg(test)]
#[path = "../../tests/unit/frames/collection/tests.rs"]
mod tests;
