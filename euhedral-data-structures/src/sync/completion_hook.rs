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
/// - A registration is refused, and the callback handed back unrun, while another callback is registered or
///   while another registration is in progress. There is no replacing.
/// - [`rearm`](Self::rearm) makes a hook that has fired wait for its next [`fire`](Self::fire).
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

    /// Runs `callback` when the hook fires, or at once if it already has. Returns the callback untouched
    /// when one is already registered or another registration is in progress.
    pub fn register(&self, callback: Callback) -> Result<(), Callback> {
        if self.fired.load(Ordering::SeqCst) {
            callback();
            return Ok(());
        }
        let Some(mut slot) = self.slot.try_claim() else {
            // The claim is held by a firing, or by another registration.
            if self.fired.load(Ordering::SeqCst) {
                callback();
                return Ok(());
            }
            return Err(callback);
        };
        if slot.is_some() {
            slot.release_seq_cst();
            self.run_if_fired();
            return Err(callback);
        }
        *slot = Some(callback);
        slot.release_seq_cst();
        self.run_if_fired();
        Ok(())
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

    /// Makes a hook that has fired wait for its next [`fire`](Self::fire). A callback registered since it
    /// fired has already run.
    pub fn rearm(&self) {
        self.fired.store(false, Ordering::SeqCst);
    }

    /// Whether the hook has fired.
    pub fn is_fired(&self) -> bool {
        self.fired.load(Ordering::Acquire)
    }

    /// A fire that found the slot claimed left the stored callback to the claimer's check.
    fn run_if_fired(&self) {
        if self.fired.load(Ordering::SeqCst) {
            self.run_stored();
        }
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

/// Fires its hook when dropped, on a normal return and on unwinding alike.
#[must_use = "dropping the guard at once fires the hook"]
pub struct FireOnDrop<'a>(&'a CompletionHook);

impl CompletionHook {
    /// A guard that fires the hook when it drops, so the callback runs even if the code between panics.
    pub fn fire_on_drop(&self) -> FireOnDrop<'_> {
        FireOnDrop(self)
    }
}

impl Drop for FireOnDrop<'_> {
    fn drop(&mut self) {
        self.0.fire();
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

#[cfg(all(loom, test))]
#[path = "../../tests/unit/sync/completion_hook_loom.rs"]
mod loom_tests;
