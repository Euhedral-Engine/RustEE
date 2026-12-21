// verus: trusted
#[cfg(loom)]
use super::loom::AtomicBool;
#[cfg(loom)]
use super::loom::Ordering;
#[cfg(not(loom))]
use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;
#[cfg(not(loom))]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(not(loom))]
use vstd::prelude::*;
#[cfg(not(loom))]
use vstd::thread::IsThread;

#[cfg(not(loom))]
mod fired;
#[cfg(not(loom))]
mod registration;
#[cfg(not(loom))]
mod progress;
mod slot;

#[cfg(verus_keep_ghost)]
#[path = "completion_hook/verus/progress_machine.rs"]
mod progress_machine;

#[cfg(verus_keep_ghost)]
use progress_machine::{Instance as ProgressInstance, Pending, Phase, ProgressInvariant, Submission};
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type ProgressInstance = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type Pending = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type Submission = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type Phase = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type ProgressInvariant = ();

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

#[cfg(loom)]
type StoredCallback = Callback;
#[cfg(not(loom))]
type StoredCallback = registration::Entry<Callback>;

/// What a [`CompletionHook`] runs.
pub type Callback = Box<dyn FnOnce() + Send>;

/// A thread-safe hook that runs accepted callbacks once when it fires.
///
/// Thread safe and lock-free: no call waits. The owner of the thing that finishes calls [`fire`](Self::fire) at
/// its finishing point; whoever wants to hear of it calls [`register`](Self::register).
///
/// - The firing thread runs a stored callback when it claims the slot.
/// - An overlapping registering thread can win the retry and run the stored callback, including
///   when its own callback is refused.
/// - One registered after runs at once, on the registering thread.
/// - A registration is refused, and the callback handed back unrun, while another callback is registered or
///   while another registration is in progress. There is no replacing.
///
/// The callback runs after the hook releases the slot, so it may register again. It must not wait.
/// A callback panic propagates on the thread that invokes it. Delivery and refusal guarantees
/// describe calls that return normally.
pub struct CompletionHook {
    #[cfg(loom)]
    fired: AtomicBool,
    #[cfg(not(loom))]
    fired: fired::FiredFlag,
    slot: ClaimCell<Option<StoredCallback>>,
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
        #[cfg(not(loom))]
        {
            use registration::Registration;
            let (decision, view, ticket, submission) = registration::begin(&self.fired, &self.slot, &mut order);
            let offered = registration::Entry::new(callback, submission);
            match decision {
                Registration::Run => {
                    registration::finish_registration(self.fired.progress(), ticket, Ok(()), Some(offered)).0
                }
                Registration::Refused => {
                    registration::finish_registration(self.fired.progress(), ticket, Err(offered), None).0
                }
                Registration::Held(slot) => {
                    self.register_with_view(slot, offered, &mut order, view, ticket)
                }
            }
        }
        #[cfg(loom)]
        {
            if self.load_fired(&mut order) {
                slot::invoke_once(callback);
                return Ok(());
            }
            let Some(slot) = self.claim_slot(&mut order) else {
                if self.load_fired(&mut order) {
                    slot::invoke_once(callback);
                    return Ok(());
                }
                return Err(callback);
            };
            self.register_claimed(slot, callback, &mut order)
        }
    }

    #[cfg(not(loom))]
    #[inline]
    fn register_with_view(
        &self,
        slot: ClaimGuard<'_, Option<StoredCallback>>,
        callback: StoredCallback,
        order: &mut HookOrder,
        view: Tracked<ViewSeen>,
        ticket: Tracked<Pending>,
    ) -> Result<(), Callback> {
        let (result, callback, _, ticket, _) =
            registration::finish(&self.fired, &self.slot, slot, callback, order, view, ticket);
        registration::finish_registration(self.fired.progress(), ticket, result, callback).0
    }

    #[cfg(any(loom, test))]
    #[inline]
    fn register_claimed(
        &self,
        slot: ClaimGuard<'_, Option<StoredCallback>>,
        callback: Callback,
        order: &mut HookOrder,
    ) -> Result<(), Callback> {
        #[cfg(not(loom))]
        {
            let (ticket, submission) = registration::start_registration(&self.fired);
            let offered = registration::Entry::new(callback, submission);
            self.register_with_view(slot, offered, order, Tracked::assume_new(), ticket)
        }
        #[cfg(loom)]
        {
            let mut slot = slot;
            let result = slot::register(&mut *slot, callback);
            slot.release_seq_cst();
            if self.load_fired(order) {
                self.run_stored(order);
            }
            result
        }
    }

    /// Marks the hook fired and tries to take the stored callback. An overlapping registration can
    /// run the stored callback after this call returns. Returns whether this call marked the hook fired.
    pub fn fire(&self) -> bool {
        let mut order = HookOrder::begin();
        #[cfg(not(loom))]
        {
            let (first, callback, ticket, _) = registration::prepare_fire(&self.fired, &self.slot, &mut order);
            registration::finish_fire(self.fired.progress(), ticket, first, callback).0
        }
        #[cfg(loom)]
        {
            if self.fired.swap(true, Ordering::SeqCst) {
                return false;
            }
            self.run_stored(&mut order);
            true
        }
    }

    #[cfg(any(loom, test))]
    #[inline]
    fn load_fired(&self, _order: &mut HookOrder) -> bool {
        #[cfg(not(loom))]
        {
            self.fired.recheck(_order, Tracked::assume_new()).0
        }
        #[cfg(loom)]
        self.fired.load(Ordering::SeqCst)
    }

    #[cfg(any(loom, test))]
    #[inline]
    fn claim_slot(&self, _order: &mut HookOrder) -> Option<ClaimGuard<'_, Option<StoredCallback>>> {
        #[cfg(not(loom))]
        {
            self.slot.try_claim_ordered(_order)
        }
        #[cfg(loom)]
        self.slot.try_claim()
    }

    #[cfg(loom)]
    fn run_stored(&self, order: &mut HookOrder) {
        Self::run_claimed(self.claim_slot(order));
    }

    #[cfg(loom)]
    fn run_claimed(slot: Option<ClaimGuard<'_, Option<StoredCallback>>>) {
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
