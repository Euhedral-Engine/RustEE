//! The handle a stage gives its host work, and the frame that waits for it.

#![allow(
    unsafe_code,
    reason = "the parked node is a leaked box, taken back by the one party the stack hands it to"
)]

use std::fmt;
use std::ptr::NonNull;
use std::sync::Arc;

use crate::completions::Wake;
use crate::take_all::{Link, Linked, Sealed, TakeAllStack};

/// What runs, on the thread that fires, when the host work is done. Gets the cell back to ask whether it failed.
pub(crate) type Resume = Box<dyn FnOnce(Arc<HostCell>) + Send>;

struct Parked {
    link: Link<Parked>,
    resume: Resume,
}

// SAFETY: the link belongs to this node alone.
unsafe impl Linked for Parked {
    fn link(&self) -> &Link<Self> {
        &self.link
    }
}

/// The meeting point of a stage's host work and the frame that waits for it, in either order: sealed `Submitted` when
/// the work fired, `Swept` when its handle was dropped unfired.
pub(crate) struct HostCell {
    parked: TakeAllStack<Parked>,
}

impl HostCell {
    /// Parks `resume` until the cell is sealed; runs it at once, here, if it already is.
    pub(crate) fn park(self: &Arc<Self>, resume: Resume) {
        let node = NonNull::from(Box::leak(Box::new(Parked {
            link: Link::new(),
            resume,
        })));
        // SAFETY: the node is a fresh allocation in no stack, and stays until the stack hands it back (a seal's list,
        // or this call's `Err`).
        if unsafe { self.parked.push(node) }.is_err() {
            // SAFETY: the push refused the node, so it is ours again.
            let parked = unsafe { Box::from_raw(node.as_ptr()) };
            (parked.resume)(self.clone());
        }
    }

    fn settle(self: &Arc<Self>, sealed: Sealed) {
        for node in self.parked.seal(sealed) {
            // SAFETY: the seal gave this thread the list, and each node is read before it is yielded.
            let parked = unsafe { Box::from_raw(node.as_ptr()) };
            (parked.resume)(self.clone());
        }
    }

    /// Whether the host work fired or its handle was dropped.
    pub(crate) fn done(&self) -> bool {
        self.parked.sealed().is_some()
    }

    /// Whether the handle was dropped without firing.
    pub(crate) fn failed(&self) -> bool {
        self.parked.sealed() == Some(Sealed::Swept)
    }
}

impl Wake for HostCell {
    fn is_ready(&self) -> bool {
        self.done()
    }
}

/// The graph's end of a stage's host work, returned in [`Submitted::completion`](crate::stage_graph::Submitted): the
/// quantum does not retire, and no completion edge of the stage is released, until the paired [`HostFire`] fires.
/// Thread safe.
pub struct HostCompletion(pub(crate) Arc<HostCell>);

impl HostCompletion {
    /// A completion and the handle that fires it. The stage keeps the completion in its [`Submitted`] and gives the
    /// handle to its host work, which may fire it before or after the stage returns, from any thread.
    ///
    /// [`Submitted`]: crate::stage_graph::Submitted
    pub fn new() -> (Self, HostFire) {
        let cell = Arc::new(HostCell {
            parked: TakeAllStack::new(),
        });
        (Self(cell.clone()), HostFire(Some(cell)))
    }
}

impl fmt::Debug for HostCompletion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HostCompletion")
            .field("done", &self.0.done())
            .finish()
    }
}

/// What a stage's host work fires when it is done. Thread safe; fires once, from any thread.
///
/// Dropped without firing, it fails the quantum with [`StageError::Fatal`](crate::stage_graph::StageError) for the
/// stage and releases the quantum, as a fire does.
pub struct HostFire(Option<Arc<HostCell>>);

impl HostFire {
    /// The host work is done: the stage's quantum goes on. Thread safe, from any thread, before or after the stage
    /// returns. After a forced `complete()` of the graph the quantum is stranded and the fire runs nothing of it.
    pub fn fire(mut self) {
        if let Some(cell) = self.0.take() {
            cell.settle(Sealed::Submitted);
        }
    }
}

impl Drop for HostFire {
    fn drop(&mut self) {
        if let Some(cell) = self.0.take() {
            cell.settle(Sealed::Swept);
        }
    }
}

impl fmt::Debug for HostFire {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HostFire").finish_non_exhaustive()
    }
}
