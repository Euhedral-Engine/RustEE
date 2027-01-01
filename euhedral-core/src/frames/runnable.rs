use super::{Frame, FrameError, FrameHeader, TypedFrame};
use crate::impls::Recycler;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

#[path = "runnable/task.rs"]
mod task;
pub(crate) use task::run as invoke;

/// The task a [`RunnableFrame`] runs, shareable between the frames of one pool.
pub type Task = Arc<dyn Fn() + Send + Sync>;

/// A frame that runs a task.
pub struct RunnableFrame {
    task: Task,
    recycler: Option<Recycler<RunnableFrame>>,
}

impl RunnableFrame {
    /// An ordered frame that runs `task` and is dropped when it finishes.
    pub fn new(id_hash: u64, task: Task) -> TypedFrame<Self> {
        Self::with_recycler(id_hash, task, None, None)
    }

    /// A frame that returns to `recycler` when it finishes and dies with `kill_switch`.
    pub fn with_recycler(
        id_hash: u64,
        task: Task,
        recycler: Option<Recycler<RunnableFrame>>,
        kill_switch: Option<Arc<AtomicBool>>,
    ) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::with_kill_switch(id_hash, kill_switch),
            Self { task, recycler },
        )
    }
}

impl Frame for RunnableFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        task::run(|| (self.task)());
        Ok(())
    }

    fn recycle(frame: TypedFrame<Self>) {
        Recycler::recycle_owned(frame, |frame| frame.recycler.as_ref());
    }
}

#[cfg(test)]
#[path = "../../tests/unit/frames/runnable.rs"]
mod tests;
