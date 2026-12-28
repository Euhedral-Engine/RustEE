// verus: proven
//! Lock-free, fixed-capacity per-class `u64` value pool.
//!
//! Thread safe: [`SizeClassPool`] is `Send + Sync`, and [`push`](SizeClassPool::push),
//! [`pop`](SizeClassPool::pop), and [`drain_class`](SizeClassPool::drain_class) may be called
//! concurrently from any thread.

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

use super::EMPTY_INDEX;
use super::banked_lifo::{BankedLifo, LifoHead};
use crate::atomics::CachePadded;
use crate::atomics::padding::padded_get;
#[cfg(verus_keep_ghost)]
use crate::atomics::verus::padding::padded_inner;
use value_slots::ValueSlots;

mod available_slots;
mod construction;
mod dispatch;
mod drain_guard;
mod operations;
#[cfg(verus_keep_ghost)]
mod proof;
mod return_slot;
mod settle;
mod value_slots;

#[cfg(verus_keep_ghost)]
pub use available_slots::{CreditCall, CreditReceipt, CreditRequest, SlotReturn};
#[cfg(verus_keep_ghost)]
pub use construction::{SizeClassPoolInitial, class_link_namespace};
#[cfg(verus_keep_ghost)]
pub use proof::{
    DrainReceipt, LedgerKey, PopReceipt, PushReceipt, ReturnRights, SizeClassPoolAccess,
    SizeClassPoolGroup, ValuePublication, WithdrawnEntry, class_slots_of, tally,
};

verus! {

/// Error returned when [`SizeClassPool::with_max_entries`] receives zero or a limit above
/// [`SizeClassPool::MAX_ENTRIES`], or when the required storage cannot be reserved.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SizeClassPoolCapacityError {
    /// The rejected `max_entries` argument.
    pub requested: usize,
}

/// Lock-free, per-class LIFO pool of `u64` values across `CLASSES` size classes.
///
/// Construction allocates storage for the total entry limit across all classes. Push, pop, and
/// drain use that storage without allocating.
///
/// Thread safe (`Send + Sync`).
pub struct SizeClassPool<const CLASSES: usize> {
    heads: [CachePadded<LifoHead>; CLASSES],
    lifo: BankedLifo,
    slots: ValueSlots,
    #[allow(dead_code, reason = "value vault is used only in proofs")]
    vault: Tracked<drain_guard::ValueVault>,
    #[allow(dead_code, reason = "Default cannot return proof rights separately")]
    default_startup: Tracked<Option<(ViewSeen, construction::SizeClassPoolInitial)>>,
}

const MAX_CLASS_ENTRIES: usize = SizeClassPool::<0>::MAX_ENTRIES;

pub open spec fn capacity_limit() -> nat {
    let by_layout = (isize::MAX as nat) / 16;
    let by_index = (u32::MAX - 1) as nat;
    if by_layout < by_index { by_layout } else { by_index }
}

impl<const CLASSES: usize> SizeClassPool<CLASSES> {
    /// Default total entry capacity.
    pub const DEFAULT_MAX_ENTRIES: usize = 65_536;

    /// Maximum entry limit supported by pool construction.
    pub const MAX_ENTRIES: usize = if (isize::MAX as usize) / 16 < (u32::MAX - 1) as usize {
        (isize::MAX as usize) / 16
    } else {
        (u32::MAX - 1) as usize
    };

    pub open spec fn supported_entries() -> nat {
        capacity_limit()
    }

    pub closed spec fn slots(&self) -> nat {
        self.slots.capacity()
    }

    /// Whether `view` has observed the pool's credit atomic at or after timestamp `at`.
    pub closed spec fn credit_seen(&self, view: ThreadView, at: nat) -> bool {
        self.slots.credit_seen(view, at)
    }

    /// Carries credit timestamp visibility forward along thread-view containment.
    pub proof fn carry_credit_seen(&self, earlier: ThreadView, later: ThreadView, at: nat)
        requires
            self.credit_seen(earlier, at),
            later.contains(earlier),
        ensures
            self.credit_seen(later, at),
    {
        self.slots.carry_credit_seen(earlier, later, at);
    }

    pub(in crate::pool::size_class_pool) proof fn project_credit_seen(
        &self,
        view: ThreadView,
        at: nat,
    )
        ensures
            self.credit_seen(view, at) == self.slots.credit_seen(view, at),
    {}

    /// Identity of the proof value vault and history backing this pool.
    pub closed spec fn vault_id(&self) -> vstd::tokens::InstanceId {
        self.vault@.history_id()
    }

    spec fn head_at(&self, class: nat) -> LifoHead
        recommends class < CLASSES,
    {
        padded_inner(self.heads@[class as int])
    }

    #[inline]
    fn class_head(&self, class: usize) -> (head: &LifoHead)
        requires class < CLASSES,
        ensures *head == self.head_at(class as nat),
        opens_invariants none
        no_unwind
    {
        padded_get(&self.heads[class])
    }

    #[inline]
    fn find_class_head(&self, class: usize) -> (head: Option<&LifoHead>)
        ensures
            head.is_some() == (class < CLASSES),
            head.is_some() ==> *head.unwrap() == self.head_at(class as nat),
        opens_invariants none
        no_unwind
    {
        if class < CLASSES {
            Some(self.class_head(class))
        } else {
            None
        }
    }

    /// Returns the compile-time number of classes.
    #[inline]
    pub fn classes(&self) -> (classes: usize)
        ensures classes == CLASSES,
    {
        CLASSES
    }

    /// Returns the maximum total number of stored entries across all classes.
    #[inline]
    pub fn max_entries(&self) -> (capacity: usize)
        ensures capacity == self.slots(),
    {
        self.slots.len()
    }
}

} // verus!

#[cfg(test)]
#[path = "../../tests/unit/pool/size_class_pool.rs"]
mod tests;
