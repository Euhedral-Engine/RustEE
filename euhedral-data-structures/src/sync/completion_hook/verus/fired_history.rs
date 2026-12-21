// verus: proven
//! The fired flag keeps its initial false write and subsequently publishes true.

use euhedral_weak_memory::atomic_weak::{AtomicHistory, AtomicPointsTo};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;

verus! {

pub(in crate::sync) struct FirePredicate;

impl InvariantPredicate<(CellId, nat), AtomicPointsTo<bool>> for FirePredicate {
    open spec fn inv(key: (CellId, nat), points_to: AtomicPointsTo<bool>) -> bool {
        &&& key.0 == points_to.loc()
        &&& fire_history(points_to.hist(), key.1)
    }
}

pub open spec fn fire_history(history: AtomicHistory<bool>, initial: nat) -> bool {
    &&& history.get_value(initial) == Some(false)
    &&& forall|t: nat| #[trigger] history.contains_timestamp(t) ==> initial <= t
    &&& forall|t: nat| #[trigger] history.get_value(t) == Some(false) ==> t == initial
}

} // verus!
