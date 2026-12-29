// verus: trusted
//! A single-slot, latest-wins lock-free hand-off cell.

use std::fmt;
use std::marker::PhantomData;
use vstd::prelude::*;

mod boxes;
mod checked;
#[cfg(verus_keep_ghost)]
#[path = "mailbox/verus/handoff.rs"]
mod handoff;
mod head;
#[cfg(verus_keep_ghost)]
#[path = "mailbox/verus/history.rs"]
mod history;
mod operations;
mod protocol;
#[path = "../../tests/unit/sync/mailbox/publication.rs"]
mod publication;
#[cfg(verus_keep_ghost)]
#[path = "mailbox/verus/state.rs"]
mod state;

mod types {
    #[cfg(verus_keep_ghost)]
    pub(super) type ClaimSnapshot = crate::sync::claim_cell::ownership::ClaimOwnership::samples;
    #[cfg(not(verus_keep_ghost))]
    pub(super) type ClaimSnapshot = ();

    #[cfg(verus_keep_ghost)]
    pub type ExchangeStep = super::history::MailboxHistory::exchanges;
    #[cfg(not(verus_keep_ghost))]
    pub(super) type ExchangeStep = ();

    #[cfg(verus_keep_ghost)]
    pub(super) type History = super::history::MailboxHistory::Instance;
    #[cfg(verus_keep_ghost)]
    pub type Observation = super::history::MailboxHistory::observations;
    #[cfg(verus_keep_ghost)]
    pub(super) use super::state::{Invariant as SlotInvariant, Lease as SlotLease};

    #[cfg(not(verus_keep_ghost))]
    pub(super) type History = ();
    #[cfg(not(verus_keep_ghost))]
    pub(super) type Observation = ();
    #[cfg(not(verus_keep_ghost))]
    pub(super) type SlotInvariant<T> = std::marker::PhantomData<fn() -> T>;
    #[cfg(not(verus_keep_ghost))]
    pub(super) type SlotLease<T> = std::marker::PhantomData<fn() -> T>;

    pub type ValueAuth<T> = vstd::resource::ghost_var::GhostVarAuth<vstd::prelude::Ghost<T>>;
    pub type ValueWitness<T> = vstd::resource::ghost_var::GhostVar<vstd::prelude::Ghost<T>>;
}

#[cfg(verus_keep_ghost)]
pub use boxes::Disposal;
#[cfg(verus_keep_ghost)]
pub use checked::{Publication, Published, Recheck, Retired};
#[cfg(verus_keep_ghost)]
pub use handoff::{capture_claim, stopped_at_final_release};
#[cfg(verus_keep_ghost)]
pub use head::{Action, Completed, Cursor, Ticket};
#[cfg(verus_keep_ghost)]
pub use history::Exchange;
#[cfg(verus_keep_ghost)]
pub use protocol::Failure;
#[cfg(verus_keep_ghost)]
pub use types::{ExchangeStep, Observation, ValueAuth, ValueWitness};

verus! {

/// A single-slot, latest-wins hand-off cell holding at most one owned `T`.
///
/// Writers publish by swapping in a freshly boxed value and dropping any superseded value; the
/// consumer swaps the slot back to null and takes sole ownership of the value. Nothing is shared
/// between threads after a hand-off, and dropping the mailbox frees any undrained value.
///
/// Thread safe: `Send` and `Sync` whenever `T: Send`.
#[verifier::accept_recursive_types(T)]
pub struct Mailbox<T> {
    head: head::Head<T>,
    _marker: PhantomData<*mut T>,
}

} // verus!

// SAFETY: `Mailbox` transfers sole ownership of `T` from writer to reader (or drops it on
// replacement or drop) and never shares `&T` across threads, so `T: Send` suffices for both
// `Send` and `Sync`.
unsafe impl<T: Send> Send for Mailbox<T> {}
// SAFETY: as above; concurrent `replace` and `take` calls each receive exclusive ownership of any
// non-null pointer they swap out of `ptr`.
unsafe impl<T: Send> Sync for Mailbox<T> {}

impl<T> fmt::Debug for Mailbox<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Mailbox")
            .field("empty", &self.head.debug_empty())
            .finish()
    }
}

impl<T> Drop for Mailbox<T> {
    fn drop(&mut self) {
        let ready = self.head.prepare_drop();
        checked::destroy(&mut self.head, ready);
    }
}

#[cfg(test)]
#[path = "../../tests/unit/sync/mailbox.rs"]
mod tests;
