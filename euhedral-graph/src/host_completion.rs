//! The handle a stage gives its host work, and the frame that waits for it.

#![allow(
    unsafe_code,
    reason = "the parked node is a leaked box, taken back by the one party the stack hands it to"
)]

use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::ptr::NonNull;
use std::sync::Arc;

use euhedral_data_structures::sync::{Link, Linked, Sealed, TakeAllStack};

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

/// The meeting point of a stage's host work and the frame that waits for it, in either order: sealed `Delivered` when
/// the work fired, `Abandoned` when its handle was dropped unfired.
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
            if let Err(payload) = catch_unwind(AssertUnwindSafe(move || {
                (parked.resume)(self.clone());
            })) {
                log::error!("HostCompletion::park callback panicked during settlement");
                let _ = catch_unwind(AssertUnwindSafe(move || drop(payload)));
            }
        }
    }

    /// Whether the host work fired or its handle was dropped.
    pub(crate) fn done(&self) -> bool {
        self.parked.sealed().is_some()
    }

    /// Whether the handle was dropped without firing.
    pub(crate) fn failed(&self) -> bool {
        self.parked.sealed() == Some(Sealed::Abandoned)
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

    /// Parks `resume` until the paired [`HostFire`] fires or drops; runs `resume(failed)` at once
    /// on the calling thread if already settled (`failed` is `false` when fired and `true` when
    /// dropped unfired). Thread safe.
    ///
    /// When parked before settlement, `resume` runs on the thread that fires or drops the
    /// [`HostFire`], so keep it short and non-blocking. If a parked callback panics during
    /// settlement, the panic is caught and logged so remaining parked callbacks still run and
    /// dropping [`HostFire`] during unwind never aborts; if already settled, `resume` runs inline
    /// on the calling thread.
    pub fn park(&self, resume: impl FnOnce(bool) + Send + 'static) {
        self.0.park(Box::new(move |cell| resume(cell.failed())));
    }

    /// Whether the paired [`HostFire`] has fired or been dropped. Thread safe; never blocks.
    pub fn is_done(&self) -> bool {
        self.0.done()
    }

    /// Whether the paired [`HostFire`] was dropped without firing. Thread safe; never blocks.
    pub fn is_failed(&self) -> bool {
        self.0.failed()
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
            cell.settle(Sealed::Delivered);
        }
    }
}

impl Drop for HostFire {
    fn drop(&mut self) {
        if let Some(cell) = self.0.take() {
            cell.settle(Sealed::Abandoned);
        }
    }
}

impl fmt::Debug for HostFire {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HostFire").finish_non_exhaustive()
    }
}
