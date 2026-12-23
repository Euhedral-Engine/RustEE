// verus: trusted
#[cfg(all(not(loom), test))]
use super::claim_cell::ReleaseSite;
#[cfg(loom)]
use super::loom::AtomicBool;
#[cfg(loom)]
use super::loom::Ordering;
#[cfg(all(not(loom), test))]
use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;
#[cfg(all(not(loom), test))]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(not(loom))]
use vstd::prelude::*;
#[cfg(not(loom))]
use vstd::thread::IsThread;

#[cfg(not(loom))]
mod fired;
#[cfg(not(loom))]
mod progress;
#[cfg(not(loom))]
#[path = "../../tests/unit/sync/completion_hook/publication.rs"]
mod publication;
#[cfg(not(loom))]
mod registration;
mod slot;

#[cfg(verus_keep_ghost)]
#[path = "completion_hook/verus/protocol_key.rs"]
mod protocol_key;
#[cfg(verus_keep_ghost)]
use protocol_key::ProtocolKey;
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type ProtocolKey = ();

#[cfg(verus_keep_ghost)]
#[path = "completion_hook/verus/progress_journal.rs"]
mod progress_journal;

#[cfg(verus_keep_ghost)]
#[path = "completion_hook/verus/progress_machine.rs"]
mod progress_machine;

#[cfg(verus_keep_ghost)]
use progress_journal::TraceReceipt as RecordedCall;
#[cfg(verus_keep_ghost)]
use progress_machine::{
    Call, CallState, FirstClaim, FirstFireReceipt, FirstGate, Instance as ProgressInstance,
    Invoked, MaybeRan, Offer, Pending, Phase, Placed, ProgressInvariant, ProgressSeed, Publication,
    PublishPermit, Ran, RegistrationDecision, RegistrationStart, Runs, Submission,
};
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type ProgressInstance = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type Call = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type Pending = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type Submission = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type Offer<T> = std::marker::PhantomData<T>;
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type MaybeRan<T> = std::marker::PhantomData<T>;
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type RegistrationStart = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type RegistrationDecision = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type FirstFireReceipt = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type FirstGate = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type PublishPermit = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type Publication = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type FirstClaim = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type Placed = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type Invoked = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type Runs = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type RecordedCall = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type Phase = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type ProgressInvariant = ();
#[cfg(all(not(loom), not(verus_keep_ghost)))]
type ProgressSeed = ();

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
        vstd::tokens::InstanceId,
    ),
    (
        euhedral_weak_memory::atomic_weak::AtomicPointsTo<bool>,
        (
            Option<progress_machine::FirstGate>,
            Option<progress_machine::FirstClaim>,
        ),
    ),
    fired_history::FirePredicate,
>;
#[cfg(loom)]
use super::ClaimCell;
#[cfg(any(loom, test))]
use super::ClaimGuard;

#[cfg(all(not(loom), test))]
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
#[cfg(all(not(loom), test))]
type StoredCallback = progress::Entry<Callback>;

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
    #[cfg(loom)]
    slot: ClaimCell<Option<StoredCallback>>,
    #[cfg(not(loom))]
    protocol: registration::Hook<Callback>,
}

impl CompletionHook {
    #[cfg(not(loom))]
    pub const fn new() -> Self {
        Self {
            protocol: registration::Hook::new(Ghost::assume_new()),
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
        #[cfg(not(loom))]
        {
            self.protocol.register(callback, |callback| callback()).0
        }
        #[cfg(loom)]
        {
            let mut order = HookOrder::begin();
            if self.load_fired(&mut order) {
                callback();
                return Ok(());
            }
            let Some(slot) = self.claim_slot(&mut order) else {
                if self.load_fired(&mut order) {
                    callback();
                    return Ok(());
                }
                return Err(callback);
            };
            self.register_claimed(slot, callback, &mut order)
        }
    }

    #[cfg(all(not(loom), test))]
    #[inline]
    fn register_with_view(
        &self,
        slot: ClaimGuard<'_, Option<StoredCallback>>,
        callback: StoredCallback,
        order: &mut HookOrder,
        view: Tracked<ViewSeen>,
        (mut call, ticket): (Tracked<Call>, Tracked<Pending>),
        (site, started): (Tracked<ReleaseSite>, Tracked<RegistrationStart>),
    ) -> Result<(), Callback> {
        let (result, callback, _, ticket, trace, recorded, _, fire_claim) = registration::finish(
            &self.protocol.fired,
            &self.protocol.slot,
            slot,
            callback,
            order,
            view,
            (ticket, site),
        );
        registration::finish_registration(
            self.protocol.fired.progress(),
            registration::lend_call(&mut call),
            ticket,
            result,
            callback,
            registration::with_recheck(trace),
            (recorded, started, registration::claim_ref(&fire_claim)),
            |callback| callback(),
        )
        .0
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
            let mut call = self.protocol.fired.progress().open_call();
            let (ticket, submission, offer, site, started) = registration::start_registration(
                &self.protocol.fired,
                registration::lend_call(&mut call),
                registration::ghost_of(&callback),
            );
            let offered = progress::Entry::new(callback, submission, offer);
            self.register_with_view(
                slot,
                offered,
                order,
                // Assumed: a fresh view token; the native test entry has no caller view to pass on.
                Tracked::assume_new(),
                (call, ticket),
                (site, started),
            )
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
        #[cfg(not(loom))]
        {
            self.protocol
                .fire(|callback| callback(), verus_exec_expr! { Tracked(None) })
                .0
        }
        #[cfg(loom)]
        {
            let mut order = HookOrder::begin();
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
            // Assumed: a fresh view token; this test-only read has no caller view to pass on.
            self.protocol.fired.recheck(_order, Tracked::assume_new()).0
        }
        #[cfg(loom)]
        self.fired.load(Ordering::SeqCst)
    }

    #[cfg(any(loom, test))]
    #[inline]
    fn claim_slot(&self, _order: &mut HookOrder) -> Option<ClaimGuard<'_, Option<StoredCallback>>> {
        #[cfg(not(loom))]
        {
            self.protocol.slot.try_claim_ordered(_order)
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
        #[cfg(not(loom))]
        let fired = self.protocol.fired.hint();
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
