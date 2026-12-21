// verus: trusted
#[cfg(loom)]
use super::loom::AtomicBool;
#[cfg(loom)]
use super::loom::Ordering;
#[cfg(not(loom))]
use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;
#[cfg(not(loom))]
use vstd::prelude::*;
#[cfg(not(loom))]
use vstd::thread::IsThread;

#[cfg(not(loom))]
mod fired;
mod slot;

#[cfg(verus_keep_ghost)]
#[path = "completion_hook/verus/fired_history.rs"]
mod fired_history;
#[cfg(verus_keep_ghost)]
#[path = "completion_hook/verus/wake.rs"]
mod wake;

#[cfg(all(not(loom), not(verus_keep_ghost)))]
type FireInvariant = ();
#[cfg(verus_keep_ghost)]
type FireInvariant = euhedral_weak_memory::invariant::ObjectiveInvariant<
    (
        euhedral_weak_memory::atomic_weak::AtomicPointsTo<bool>,
        vstd::prelude::nat,
    ),
    euhedral_weak_memory::atomic_weak::AtomicPointsTo<bool>,
    fired_history::FirePredicate,
>;
use super::{ClaimCell, ClaimGuard};

#[cfg(not(loom))]
type HookOrder = LocalOrder;

#[cfg(loom)]
struct HookOrder;

#[cfg(loom)]
impl HookOrder {
    fn begin() -> Self {
        Self
    }
}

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
    #[cfg(loom)]
    fired: AtomicBool,
    #[cfg(not(loom))]
    fired: fired::FiredFlag,
    slot: ClaimCell<Option<Callback>>,
}

impl CompletionHook {
    #[cfg(not(loom))]
    pub const fn new() -> Self {
        Self {
            fired: fired::FiredFlag::new(Ghost::assume_new()),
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
        let mut order = HookOrder::begin();
        if self.load_fired(&mut order) {
            slot::invoke_once(callback);
            return Ok(());
        }
        let Some(slot) = self.claim_slot(&mut order) else {
            // The claim is held by a firing, or by another registration.
            if self.load_fired(&mut order) {
                slot::invoke_once(callback);
                return Ok(());
            }
            return Err(callback);
        };
        self.register_claimed(slot, callback, &mut order)
    }

    #[inline]
    fn register_claimed(
        &self,
        mut slot: ClaimGuard<'_, Option<Callback>>,
        callback: Callback,
        order: &mut HookOrder,
    ) -> Result<(), Callback> {
        let result = slot::register(&mut *slot, callback);
        self.recheck_after_releasing(slot, order);
        result
    }

    /// Fires the hook and runs the registered callback. Returns whether this call fired it; a later call
    /// does nothing.
    pub fn fire(&self) -> bool {
        let mut order = HookOrder::begin();
        #[cfg(not(loom))]
        {
            let (already, guard, _, _) = self.fired.publish_and_claim(&self.slot, &mut order);
            if already {
                return false;
            }
            Self::run_claimed(guard);
        }
        #[cfg(loom)]
        {
            if self.fired.swap(true, Ordering::SeqCst) {
                return false;
            }
            self.run_stored(&mut order);
        }
        true
    }

    #[inline]
    fn load_fired(&self, _order: &mut HookOrder) -> bool {
        #[cfg(not(loom))]
        {
            self.fired.recheck(_order, Tracked::assume_new()).0
        }
        #[cfg(loom)]
        self.fired.load(Ordering::SeqCst)
    }

    #[inline]
    fn claim_slot(&self, _order: &mut HookOrder) -> Option<ClaimGuard<'_, Option<Callback>>> {
        #[cfg(not(loom))]
        {
            self.slot.try_claim_ordered(_order)
        }
        #[cfg(loom)]
        self.slot.try_claim()
    }

    // When fire cannot claim the slot, the registering holder rechecks after releasing it.
    #[inline]
    fn recheck_after_releasing(
        &self,
        slot: ClaimGuard<'_, Option<Callback>>,
        order: &mut HookOrder,
    ) {
        #[cfg(not(loom))]
        {
            let (_, claimed, _, _, _, _) = self.fired.recheck_and_retry(&self.slot, slot, order);
            Self::run_claimed(claimed);
        }
        #[cfg(loom)]
        {
            slot.release_seq_cst();
            if self.load_fired(order) {
                self.run_stored(order);
            }
        }
    }

    #[cfg(loom)]
    fn run_stored(&self, order: &mut HookOrder) {
        Self::run_claimed(self.claim_slot(order));
    }

    fn run_claimed(slot: Option<ClaimGuard<'_, Option<Callback>>>) {
        let Some(mut slot) = slot else {
            return;
        };
        let callback = slot::take(&mut *slot);
        drop(slot);
        if let Some(callback) = callback {
            slot::invoke_once(callback);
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
        #[cfg(not(loom))]
        let fired = self.fired.hint();
        #[cfg(loom)]
        let fired = self.fired.load(Ordering::Relaxed);
        f.debug_struct("CompletionHook")
            .field("fired", &fired)
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/sync/completion_hook.rs"]
mod tests;

#[cfg(all(loom, test))]
#[path = "../../tests/unit/sync/completion_hook_loom.rs"]
mod loom_tests;
