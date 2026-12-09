//! Lock-free cells shared across threads.
//!
//! - [`ClaimCell`]: plain state that one thread at a time claims with a compare-and-set that fails instead of
//!   waiting.
//! - [`ArcCell`]: a shared `Arc` that any thread loads without a lock and one cold path replaces.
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

mod arc_cell;
mod claim_cell;
mod lifecycle;
pub(crate) mod loom;
mod owned;
mod take_all;

pub use arc_cell::ArcCell;
pub use claim_cell::{ClaimCell, ClaimGuard};
pub use lifecycle::{ColdGuard, HotGuard, HotScope, LifecycleMutex, LifecycleRwLock};
pub use owned::Owned;
pub use take_all::{Link, Linked, Sealed, TakeAllStack, Taken};
