// verus: trusted
//! An acquired immutable payload remains borrowed for at most the cell's lifetime.

use euhedral_weak_memory::atomic_weak::StoreData;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewAt, ViewSeen};
use vstd::cell::CellId;
use vstd::cell::pcell_maybe_uninit::PCell;
#[cfg(verus_keep_ghost)]
use vstd::cell::pcell_maybe_uninit::PointsTo;
use vstd::prelude::*;

verus! {

#[allow(dead_code, reason = "publication witness fields erase from native code")]
pub(super) tracked struct Borrow<T> {
    ghost cell: CellId,
    ghost value: T,
    ghost publication: StoreData,
}

impl<T> Borrow<T> {
    pub(super) closed spec fn cell(&self) -> CellId {
        self.cell
    }

    pub(super) closed spec fn value(&self) -> T {
        self.value
    }

    pub(super) closed spec fn publication(&self) -> StoreData {
        self.publication
    }

    pub(super) proof fn acquire(
        tracked payload: &ViewAt<PointsTo<T>>, tracked seen: ViewSeen, publication: StoreData,
    ) -> (tracked borrow: Self)
        requires
            payload.value().is_init(),
            seen@.contains(publication.message_view),
            publication.message_view.contains(payload.thread_view()),
        ensures
            borrow.cell() == payload.value().id(),
            borrow.value() == payload.value().value(),
            borrow.publication() == publication,
    {
        Borrow { cell: payload.value().id(), value: payload.value().value(), publication }
    }
}

/// The caller has acquired the release that initialized the cell. The slot remains
/// immutable until its exclusively borrowed destructor, so the cell borrow covers
/// the returned reference even after the publication invariant has been closed.
#[inline(always)]
#[verifier::external_body]
pub(super) fn borrow_published<'a, T>(
    cell: &'a PCell<T>, Tracked(witness): Tracked<Borrow<T>>,
) -> (value: &'a T)
    requires witness.cell() == cell.id(),
    ensures *value == witness.value(),
    opens_invariants none
    no_unwind
{
    cell.borrow(Tracked::assume_new())
}

} // verus!
