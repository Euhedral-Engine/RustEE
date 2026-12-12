//! Lock-free cells shared across threads.
//!
//! - [`ClaimCell`]: plain state that one thread at a time claims with a compare-and-set that fails instead of
//!   waiting.
//! - [`CompletionHook`]: a callback that runs once, when something finishes, on the thread that finishes it.
//! - [`Owned`]: plain state handed from owner to owner by an ordering the surrounding code establishes; every access is
//!   `unsafe`.
//! - [`TakeAllStack`], [`Linked`], [`Link`], [`Sealed`], [`Taken`]: an intrusive stack that any thread pushes to and one
//!   thread seals and takes whole.
//!
//! Locks for lifecycle work, and the debug check that keeps them off the hot path:
//!
//! - [`LifecycleMutex`], [`LifecycleRwLock`]: the lock types meant for start, stop and rebalance state.
//! - [`HotScope`]: marks the code a thread runs once per unit of work; a lifecycle lock taken inside one aborts in
//!   debug builds.

mod claim_cell;
mod completion_hook;
mod lifecycle;
pub(crate) mod loom;
mod owned;
mod take_all;

pub use claim_cell::{ClaimCell, ClaimGuard};
pub use completion_hook::{Callback, CompletionHook, FireOnDrop};
pub use lifecycle::{ColdGuard, HotGuard, HotScope, LifecycleMutex, LifecycleRwLock};
pub use owned::Owned;
pub use take_all::{Link, Linked, Sealed, TakeAllStack, Taken};
