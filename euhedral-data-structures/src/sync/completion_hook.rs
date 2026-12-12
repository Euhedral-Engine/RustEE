use super::ClaimCell;
use super::loom::{AtomicBool, Ordering};

/// What a [`CompletionHook`] runs.
pub type Callback = Box<dyn FnOnce() + Send>;

/// A callback that runs once, when something finishes, on whichever thread finishes it.
///
/// Thread safe and lock-free: no call waits. The owner of the thing that finishes calls [`fire`](Self::fire) at
/// its finishing point; whoever wants to hear of it calls [`register`](Self::register).
///
/// - A callback registered before [`fire`](Self::fire) runs on the thread that fires.
/// - One registered after runs at once, on the registering thread.
/// - A later registration replaces an earlier one that has not run, and the earlier is dropped without running.
/// - Registrations are made one at a time: one that overlaps another registration is dropped without running.
///
/// The callback runs after the hook has let go of it, so it may register again; it must not wait.
pub struct CompletionHook {
    fired: AtomicBool,
    slot: ClaimCell<Option<Callback>>,
}

impl CompletionHook {
    #[cfg(not(loom))]
    pub const fn new() -> Self {
        Self {
            fired: AtomicBool::new(false),
            slot: ClaimCell::new(None),
        }
    }

    #[cfg(loom)]
    pub fn new() -> Self {
        Self {
            fired: AtomicBool::new(false),
            slot: ClaimCell::new(None),
        }
    }

    /// Runs `callback` when the hook fires, or at once if it already has.
    pub fn register(&self, callback: Callback) {
        if self.fired.load(Ordering::SeqCst) {
            callback();
            return;
        }
        let Some(mut slot) = self.slot.try_claim() else {
            // The claim is held by a firing, or by another registration that this one overlaps.
            if self.fired.load(Ordering::SeqCst) {
                callback();
            }
            return;
        };
        *slot = Some(callback);
        slot.release_seq_cst();
        // A fire that found the slot claimed left the callback to this check.
        if self.fired.load(Ordering::SeqCst) {
            self.run_stored();
        }
    }

    /// Fires the hook and runs the registered callback. Returns whether this call fired it; a later call
    /// does nothing.
    pub fn fire(&self) -> bool {
        if self.fired.swap(true, Ordering::SeqCst) {
            return false;
        }
        self.run_stored();
        true
    }

    /// Whether the hook has fired.
    pub fn is_fired(&self) -> bool {
        self.fired.load(Ordering::Acquire)
    }

    fn run_stored(&self) {
        let Some(mut slot) = self.slot.try_claim() else {
            return;
        };
        let callback = slot.take();
        drop(slot);
        if let Some(callback) = callback {
            callback();
        }
    }
}

impl Default for CompletionHook {
    fn default() -> Self {
        Self::new()
    }
}

impl std::fmt::Debug for CompletionHook {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CompletionHook")
            .field("fired", &self.is_fired())
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/sync/completion_hook.rs"]
mod tests;
