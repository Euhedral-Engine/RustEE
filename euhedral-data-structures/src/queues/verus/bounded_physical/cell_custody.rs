// verus: proven
//! Logical slot histories while the consumer borrows the tracked front word.

use super::{CellHistory, Cells, PhysicalKey};
use crate::queues::verus::bounded_spsc::Window;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

pub(in crate::queues) type LoanedCell<V> = Option<(usize, CellHistory<V>)>;

/// Only the tracked map owns the slot histories that operations can borrow.
pub(in crate::queues) open spec fn all_cells<V>(owned: Cells<V>, loan: LoanedCell<V>) -> Cells<V> {
    match loan {
        Some((index, cell)) => owned.insert(index, cell),
        None => owned,
    }
}

pub(in crate::queues) proof fn frame_insert<V>(
    owned: Cells<V>, loan: LoanedCell<V>, index: usize, cell: CellHistory<V>,
)
    requires loan matches Some((front, _)) ==> front != index,
    ensures all_cells(owned.insert(index, cell), loan) == all_cells(owned, loan).insert(index, cell),
{
    assert(all_cells(owned.insert(index, cell), loan) =~= all_cells(owned, loan).insert(index, cell));
}

/// A rear store changes its own row without changing the borrowed front snapshot.
pub(in crate::queues) proof fn frame_replace<V>(
    owned: Cells<V>, loan: LoanedCell<V>, index: usize, before: CellHistory<V>, after: CellHistory<V>,
)
    requires loan matches Some((front, _)) ==> front != index,
    ensures
        all_cells(owned.insert(index, before), loan) == all_cells(owned, loan).insert(index, before),
        all_cells(owned.insert(index, after), loan).insert(index, before)
            == all_cells(owned.insert(index, before), loan),
{
    frame_insert(owned, loan, index, before);
    frame_insert(owned, loan, index, after);
    let complete = all_cells(owned, loan);
    assert(complete.insert(index, after).insert(index, before) =~= complete.insert(index, before));
}

pub(in crate::queues) open spec fn loan_floor<V>(loan: LoanedCell<V>) -> Option<(nat, ThreadView)> {
    match loan {
        Some((_, cell)) => Some(cell.1@),
        None => None,
    }
}

pub(in crate::queues) open spec fn loan_matches<R, E, V>(
    key: PhysicalKey<R, E, V>, window: Window<R>, owned: Cells<V>, loan: LoanedCell<V>,
) -> bool {
    loan matches Some((index, _)) ==> {
        &&& window.claim.is_some()
        &&& index == key.index(window.first() - 1)
        &&& !owned.contains_key(index)
    }
}

} // verus!
