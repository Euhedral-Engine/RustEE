// verus: proven
//! Receipts of the claim flag's atomic steps. Only the steps' own contracts can mint one.

#[cfg(verus_keep_ghost)]
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{AtomicHistory, StoreData, UpdateData};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, store_release, update_fail};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

/// The flag was cleared by the release store it names.
#[allow(dead_code, reason = "only the proof reads the receipt")]
pub(in crate::queues) tracked struct FlagReleased {
    ghost flag: Loc,
    ghost role: Option<Loc>,
    ghost cell: CellId,
    ghost store: StoreData,
}

impl FlagReleased {
    pub(in crate::queues) closed spec fn flag(&self) -> Loc { self.flag }

    pub(in crate::queues) closed spec fn role(&self) -> Option<Loc> { self.role }

    pub(in crate::queues) closed spec fn cell(&self) -> CellId { self.cell }

    pub(in crate::queues) closed spec fn store(&self) -> StoreData { self.store }

    /// Minted while the invariant is open, from the points-to before and after the release store.
    pub(super) proof fn mint<V>(
        tracked authority: &GhostVarAuth<V>, role: Option<Loc>,
        before: AtomicPointsTo<bool>, after: AtomicPointsTo<bool>, old_view: ThreadView, new_view: ThreadView,
        store: StoreData,
    ) -> (tracked receipt: Self)
        requires
            store.order == Ordering::Release,
            store_release(before, after, old_view, new_view, false, store.timestamp, store.message_view),
        ensures
            receipt.flag() == authority.id(), receipt.role() == role, receipt.cell() == after.loc(),
            receipt.store() == store,
    {
        Self { flag: authority.id(), role, cell: after.loc(), store }
    }
}

/// The flag was taken: the compare-exchange it names read `true`.
#[allow(dead_code, reason = "only the proof reads the receipt")]
pub(in crate::queues) tracked struct FlagRefused {
    ghost flag: Loc,
    ghost cell: CellId,
    ghost load: UpdateData,
    ghost history: AtomicHistory<bool>,
}

impl FlagRefused {
    pub(in crate::queues) closed spec fn flag(&self) -> Loc { self.flag }

    pub(in crate::queues) closed spec fn cell(&self) -> CellId { self.cell }

    pub(in crate::queues) closed spec fn load(&self) -> UpdateData { self.load }

    /// The history the refused load read from.
    pub(in crate::queues) closed spec fn history(&self) -> AtomicHistory<bool> { self.history }

    /// Minted while the invariant is open, from the points-to before and after the failed compare-exchange.
    pub(super) proof fn mint<V>(
        tracked authority: &GhostVarAuth<V>,
        before: AtomicPointsTo<bool>, after: AtomicPointsTo<bool>, old_view: ThreadView, new_view: ThreadView,
        load: UpdateData,
    ) -> (tracked receipt: Self)
        requires update_fail(before, after, old_view, new_view, true, Ordering::Relaxed, load),
        ensures
            receipt.flag() == authority.id(), receipt.cell() == after.loc(),
            receipt.load() == load, receipt.history() == before.hist(),
            receipt.history().get(load.load_timestamp) == Some((true, load.load_message_view)),
    {
        Self { flag: authority.id(), cell: after.loc(), load, history: before.hist() }
    }
}

} // verus!
