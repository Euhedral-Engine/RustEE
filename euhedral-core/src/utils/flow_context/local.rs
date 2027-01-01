//! Native thread-local storage and callback dispatch.

use super::{FlowContext, Slot};

thread_local! {
    static SLOT: Slot = const { Slot::new() };
}

impl FlowContext {
    /// Runs `f` with this thread's context, or with `None` if the thread has not initialized one.
    #[inline]
    pub fn with<R>(f: impl FnOnce(Option<&FlowContext>) -> R) -> R {
        SLOT.with(|slot| f(slot.current()))
    }

    /// Gives this thread a context, keeping the counters of one it already has.
    #[inline]
    pub fn initialize() {
        SLOT.with(Slot::initialize);
    }

    /// Removes this thread's context; a later [`initialize`](Self::initialize) starts from zero.
    #[inline]
    pub fn clear() {
        SLOT.with(Slot::clear);
    }
}
