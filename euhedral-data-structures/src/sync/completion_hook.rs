use super::loom::{AtomicBool, Ordering};
use super::{ClaimCell, ClaimGuard};

/// What a [`CompletionHook`] runs.
pub type Callback = Box<dyn FnOnce() + Send>;

/// A thread-safe hook that runs accepted callbacks once when it fires.
///
/// Thread safe and lock-free: no call waits. The owner of the thing that finishes calls [`fire`](Self::fire) at
/// its finishing point; whoever wants to hear of it calls [`register`](Self::register).
///
/// - The firing thread runs a stored callback when it claims the slot.
/// - A registering thread that holds the slot during a concurrent fire may run the stored callback,
///   including when its own callback is refused.
/// - One registered after runs at once, on the registering thread.
/// - A registration is refused, and the callback handed back unrun, while another callback is registered or
///   while another registration is in progress. There is no replacing.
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
        let Some(slot) = self.slot.try_claim() else {
            // The claim is held by a firing, or by another registration.
            if self.fired.load(Ordering::SeqCst) {
                callback();
                return Ok(());
            }
            return Err(callback);
        };
        self.register_claimed(slot, callback)
    }

    #[inline]
    fn register_claimed(
        &self,
        mut slot: ClaimGuard<'_, Option<Callback>>,
        callback: Callback,
    ) -> Result<(), Callback> {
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

impl Default for CompletionHook {
    fn default() -> Self {
        Self::new()
    }
}

impl std::fmt::Debug for CompletionHook {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CompletionHook")
            .field("fired", &self.fired.load(Ordering::Relaxed))
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/sync/completion_hook.rs"]
mod tests;

#[cfg(all(loom, test))]
#[path = "../../tests/unit/sync/completion_hook_loom.rs"]
mod loom_tests;
