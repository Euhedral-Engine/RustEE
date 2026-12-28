// verus: trusted
//! Lock-free cells shared across threads.
//!
//! - [`ClaimCell`]: plain state that one thread at a time claims with a compare-and-set that fails instead of
//!   waiting.
//! - [`CompletionHook`]: a hook that runs accepted callbacks once when it fires.
//! - [`Mailbox`]: a single-slot, latest-wins hand-off cell holding at most one owned value.
//! - [`Owned`]: plain state handed from owner to owner by an ordering the surrounding code establishes; every access is
//!   `unsafe`.
//! - [`TakeAllStack`], [`Linked`], [`Link`], [`Sealed`], [`Taken`]: an intrusive stack that any thread pushes to and one
//!   thread seals and takes whole.
//!
//! Locks and waits for lifecycle work, and the debug check that keeps them off the hot path:
//!
//! - [`LifecycleMutex`], [`LifecycleRwLock`]: the lock types meant for start, stop and rebalance state.
//! - [`Waiters`]: a cold-path waiter list for start, stop and rebalance waits.
//! - [`HotScope`]: marks the code a thread runs once per unit of work; a lifecycle lock taken inside one aborts in
//!   debug builds.

pub mod claim_cell;
pub mod completion_hook;
pub mod lifecycle;
pub mod mailbox;
#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/sync/lifecycle/guards.rs"]
mod ordered_guards;
#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/sync/owned/handoff.rs"]
mod ordered_owned;
pub mod owned;
pub mod take_all;
pub mod waiters;

pub use claim_cell::{ClaimCell, ClaimGuard};
pub use completion_hook::{Callback, CompletionHook};
pub use lifecycle::{ColdGuard, HotGuard, HotScope, LifecycleMutex, LifecycleRwLock};
pub use mailbox::Mailbox;
pub use owned::Owned;
pub use take_all::{Link, Linked, Sealed, TakeAllStack, Taken};
pub use waiters::Waiters;

#[cfg(verus_keep_ghost)]
pub use claim_cell::{
    ClaimAttempt, ClaimCursor, ClaimSample, ClaimSnapshot, FailedRead, FlagRead, PreviousRelease,
    ReleaseData, ReleaseOwner, ReleaseRole, ReleaseValue, ReleasedMessage, StandaloneRelease,
    UnsharedClaimCell, claim_history, failure_precedes_free_tip, ordered_messages,
    release_still_in_history,
};
#[cfg(verus_keep_ghost)]
pub use completion_hook::{
    Already, DeliveryCut, Evidence, FirstClaim, FirstFireReceipt, Hook, MaybeRan, Offer, Placed,
    ProtocolKey, Publication, Ran, RegistrationDecision, Runs, UnsharedHook,
    accepted_ran_once_refused_never,
};
#[cfg(verus_keep_ghost)]
pub use lifecycle::{
    GrantedAccess, LockCall, mutex_owner, mutex_value, poisoned_value, recovered, recovered_try,
    rw_read_owner, rw_read_value, rw_write_owner, rw_write_value,
};
#[cfg(verus_keep_ghost)]
pub use mailbox::{
    Action as MailboxAction, Completed as MailboxCompleted, Cursor as MailboxCursor,
    Disposal as MailboxDisposal, Exchange as MailboxExchange, ExchangeStep as MailboxExchangeStep,
    Failure as MailboxFailure, Observation as MailboxObservation,
    Publication as MailboxPublication, Published as MailboxPublished, Recheck as MailboxRecheck,
    Retired as MailboxRetired, Ticket as MailboxTicket, ValueAuth, ValueWitness, capture_claim,
    stopped_at_final_release,
};
#[cfg(verus_keep_ghost)]
pub use owned::OwnedPermission;
#[cfg(verus_keep_ghost)]
pub use take_all::{
    Admission, EpochPublication, FreshLink, HandedBack, HeadRead, HeadVersion, LinkBinding,
    LinkLease, LinkWord, Loans as StackLoans, NodeLease, Refusal, Reset, Seal, SealAttempt,
    SealRecord, StackAccess, Winner, next_pointer, owns_link, pointer_origins, sealed_address,
    version as head_version,
};
#[cfg(verus_keep_ghost)]
pub use waiters::{
    ConditionObservation, DeadlineObservation, DrainReceipt, WaitExit, WakeReceipt, clock_tick,
};
