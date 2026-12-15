//! Lock-free cells shared across threads.
//!
//! - [`ClaimCell`]: plain state that one thread at a time claims with a compare-and-set that fails instead of
//!   waiting.
//! - [`CompletionHook`]: a callback that runs once, when something finishes, on the thread that finishes it.
//! - [`DrainCount`], [`RetireOutcome`]: a lock-free live-unit counter with one-shot graceful drain and
//!   follow-up admission while live units remain.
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
pub mod drain_count;
pub mod lifecycle;
pub(crate) mod loom;
pub mod mailbox;
pub mod owned;
pub mod take_all;
pub mod waiters;

pub use claim_cell::{ClaimCell, ClaimGuard};
pub use completion_hook::{Callback, CompletionHook};
pub use drain_count::{DrainCount, RetireOutcome};
pub use lifecycle::{ColdGuard, HotGuard, HotScope, LifecycleMutex, LifecycleRwLock};
pub use mailbox::Mailbox;
pub use owned::Owned;
pub use take_all::{Link, Linked, Sealed, TakeAllStack, Taken};
pub use waiters::Waiters;
