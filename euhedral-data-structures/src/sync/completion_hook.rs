// verus: trusted
use vstd::prelude::*;
use vstd::thread::IsThread;

mod fired;
mod progress;
#[path = "../../tests/unit/sync/completion_hook/publication.rs"]
mod publication;
mod registration;
mod slot;

#[cfg(verus_keep_ghost)]
#[path = "completion_hook/verus/protocol_key.rs"]
mod protocol_key;
#[cfg(verus_keep_ghost)]
pub use protocol_key::ProtocolKey;
#[cfg(not(verus_keep_ghost))]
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
    Call, CallState, FirstGate, Instance as ProgressInstance, Invoked, Pending, Phase,
    ProgressInvariant, ProgressSeed, PublishPermit, RegistrationStart, SharedMode, Submission,
    UnsharedMode,
};
#[cfg(verus_keep_ghost)]
pub use progress_machine::{
    FirstClaim, FirstFireReceipt, MaybeRan, Offer, Placed, Publication, Ran, RegistrationDecision,
    Runs,
};
#[cfg(verus_keep_ghost)]
pub use registration::{Already, Evidence, Hook, UnsharedHook};
#[cfg(not(verus_keep_ghost))]
type ProgressInstance = ();
#[cfg(not(verus_keep_ghost))]
type Call = ();
#[cfg(not(verus_keep_ghost))]
type Pending = ();
#[cfg(not(verus_keep_ghost))]
type Submission = ();
#[cfg(not(verus_keep_ghost))]
type Offer<T> = std::marker::PhantomData<T>;
#[cfg(not(verus_keep_ghost))]
type MaybeRan<T> = std::marker::PhantomData<T>;
#[cfg(not(verus_keep_ghost))]
type RegistrationStart = ();
#[cfg(not(verus_keep_ghost))]
type RegistrationDecision = ();
#[cfg(not(verus_keep_ghost))]
type FirstFireReceipt = ();
#[cfg(not(verus_keep_ghost))]
type FirstGate = ();
#[cfg(not(verus_keep_ghost))]
type PublishPermit = ();
#[cfg(not(verus_keep_ghost))]
type Publication = ();
#[cfg(not(verus_keep_ghost))]
type FirstClaim = ();
#[cfg(not(verus_keep_ghost))]
type UnsharedMode = ();
#[cfg(not(verus_keep_ghost))]
type SharedMode = ();
#[cfg(not(verus_keep_ghost))]
type Placed = ();
#[cfg(not(verus_keep_ghost))]
type Invoked = ();
#[cfg(not(verus_keep_ghost))]
type Runs = ();
#[cfg(not(verus_keep_ghost))]
type RecordedCall = ();
#[cfg(not(verus_keep_ghost))]
type Phase = ();
#[cfg(not(verus_keep_ghost))]
type ProgressInvariant = ();
#[cfg(not(verus_keep_ghost))]
type ProgressSeed = ();

#[cfg(verus_keep_ghost)]
#[path = "completion_hook/verus/fired_history.rs"]
mod fired_history;
#[cfg(verus_keep_ghost)]
#[path = "completion_hook/verus/wake.rs"]
mod wake;
#[cfg(verus_keep_ghost)]
pub use wake::{DeliveryCut, accepted_ran_once_refused_never};

#[cfg(not(verus_keep_ghost))]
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
    protocol: registration::Hook<Callback>,
}

impl CompletionHook {
    pub const fn new() -> Self {
        Self {
            protocol: registration::Hook::new(Ghost::assume_new()),
        }
    }

    /// Runs `callback` when the hook fires, or at once if it already has. Returns the callback untouched
    /// when one is already registered or another registration is in progress.
    pub fn register(&self, callback: Callback) -> Result<(), Callback> {
        self.protocol.register(callback, |callback| callback()).0
    }

    /// Marks the hook fired and tries to take the stored callback. An overlapping registration can
    /// run the stored callback after this call returns. Returns whether this call marked the hook fired.
    pub fn fire(&self) -> bool {
        self.protocol
            .fire(|callback| callback(), verus_exec_expr! { Tracked(None) })
            .0
    }
}

impl Default for CompletionHook {
    fn default() -> Self {
        Self::new()
    }
}

impl std::fmt::Debug for CompletionHook {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let fired = self.protocol.fired.hint();
        f.debug_struct("CompletionHook")
            .field("fired", &fired)
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/sync/completion_hook.rs"]
mod tests;
