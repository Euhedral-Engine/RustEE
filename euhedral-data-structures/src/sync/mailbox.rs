// verus: trusted
//! A single-slot, latest-wins lock-free hand-off cell.

use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;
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
#[cfg(not(loom))]
mod protocol;
#[cfg(verus_keep_ghost)]
#[path = "mailbox/verus/state.rs"]
mod state;

mod types {
    #[cfg(verus_keep_ghost)]
    pub(super) type ClaimSnapshot = crate::sync::claim_cell::ownership::ClaimOwnership::samples;
    #[cfg(all(not(loom), not(verus_keep_ghost)))]
    pub(super) type ClaimSnapshot = ();

    #[cfg(verus_keep_ghost)]
    pub(super) type ExchangeStep = super::history::MailboxHistory::exchanges;
    #[cfg(all(not(loom), not(verus_keep_ghost)))]
    pub(super) type ExchangeStep = ();

    #[cfg(verus_keep_ghost)]
    pub(super) type History = super::history::MailboxHistory::Instance;
    #[cfg(verus_keep_ghost)]
    pub(super) type Observation = super::history::MailboxHistory::observations;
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

    pub(super) type ValueAuth<T> = vstd::resource::ghost_var::GhostVarAuth<vstd::prelude::Ghost<T>>;
    pub(super) type ValueWitness<T> = vstd::resource::ghost_var::GhostVar<vstd::prelude::Ghost<T>>;
}

/// A single-slot, latest-wins hand-off cell holding at most one owned `T`.
///
/// Writers publish by swapping in a freshly boxed value and dropping any superseded value; the
/// consumer swaps the slot back to null and takes sole ownership of the value. Nothing is shared
/// between threads after a hand-off, and dropping the mailbox frees any undrained value.
///
/// Thread safe: `Send` and `Sync` whenever `T: Send`.
pub struct Mailbox<T> {
    head: head::Head<T>,
    _marker: PhantomData<*mut T>,
}

// SAFETY: `Mailbox` transfers sole ownership of `T` from writer to reader (or drops it on
// replacement or drop) and never shares `&T` across threads, so `T: Send` suffices for both
// `Send` and `Sync`.
unsafe impl<T: Send> Send for Mailbox<T> {}
// SAFETY: as above; concurrent `replace` and `take` calls each receive exclusive ownership of any
// non-null pointer they swap out of `ptr`.
unsafe impl<T: Send> Sync for Mailbox<T> {}

impl<T> Mailbox<T> {
    /// An empty mailbox.
    pub const fn new() -> Self {
        Self {
            head: head::Head::new(Ghost::assume_new()).0,
            _marker: PhantomData,
        }
    }

    /// Publishes `value`, dropping any undrained value it supersedes, with `AcqRel` ordering.
    pub fn replace(&self, value: T) {
        checked::replace::<T, false>(
            &self.head,
            value,
            &mut LocalOrder::begin(),
            self.head.begin(),
        );
    }

    /// Publishes `value`, dropping any undrained value it supersedes, with `SeqCst` ordering for
    /// Dekker pairing with a [`ClaimCell`](super::ClaimCell) release.
    pub fn replace_seq_cst(&self, value: T) {
        checked::replace::<T, true>(
            &self.head,
            value,
            &mut LocalOrder::begin(),
            self.head.begin(),
        );
    }

    /// Takes the pending value if present. Allocates nothing and avoids an atomic read-modify-write
    /// when the slot is empty.
    pub fn take(&self) -> Option<T> {
        checked::take(
            &self.head,
            verus_exec_expr! { Tracked(None) },
            verus_exec_expr! { Ghost(None) },
            self.head.begin(),
        )
        .0
    }

    /// Whether the slot is empty, observed with `SeqCst` ordering for Dekker re-checks.
    pub fn is_empty_seq_cst(&self) -> bool {
        checked::recheck(
            &self.head,
            &mut LocalOrder::begin(),
            verus_exec_expr! { Tracked(None) },
        )
        .0
    }
}

impl<T> Default for Mailbox<T> {
    fn default() -> Self {
        Self::new()
    }
}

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

#[cfg(all(test, not(loom)))]
#[path = "../../tests/unit/sync/mailbox.rs"]
mod tests;
