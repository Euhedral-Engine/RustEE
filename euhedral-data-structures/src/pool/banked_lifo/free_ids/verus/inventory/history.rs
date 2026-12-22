// verus: proven
//! Continuity of bitmap occupations across recorded revisions.

use super::{InventoryChange, InventorySnapshot};
use vstd::prelude::*;

verus! {

impl InventorySnapshot {
    pub open spec fn carries_older_occupations(self, older: Self) -> bool {
        forall|index: nat| #[trigger] self.occupations.dom().contains(index)
            && self.occupations[index] <= older.revision
            ==> older.occupations.get(index) == self.occupations.get(index)
    }

    pub(super) proof fn advance_occupation_history(self, change: InventoryChange, older: Self)
        requires older.revision <= self.revision, self.carries_older_occupations(older),
        ensures self.updated(change).carries_older_occupations(older),
    {
        let next = self.updated(change);
        assert forall|index: nat| #[trigger] next.occupations.dom().contains(index)
            && next.occupations[index] <= older.revision
            implies older.occupations.get(index) == next.occupations.get(index) by {
            assert(index != change.index());
            assert(self.occupations.dom().contains(index));
        }
    }
}

} // verus!
