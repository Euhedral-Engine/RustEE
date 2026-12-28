// verus: proven
//! Continuity of bitmap occupations across recorded revisions.

use super::{InventoryChange, InventorySnapshot};
use vstd::prelude::*;

verus! {

impl InventorySnapshot {
    /// The allocation domain and registered bitmap locations are fixed by
    /// the constructor. An epoch reservation has no record sponsor.
    pub open spec fn issued_by(
        self, registration: Option<super::ProposalRegistry>, capacity: nat, locations: Seq<vstd::cell::CellId>,
    ) -> bool {
        forall|id: nat| #[trigger] self.births.dom().contains(id) ==> {
            let claim = self.births[id];
            &&& claim.registered(capacity, locations)
            &&& claim.record_sponsor.is_some() == registration.is_some()
            &&& claim.record_sponsor.is_some() ==> claim.record_sponsor.unwrap().0 == registration.unwrap().0
        }
    }

    pub(super) proof fn record_issue(
        self, registration: Option<super::ProposalRegistry>, capacity: nat, locations: Seq<vstd::cell::CellId>,
        change: InventoryChange,
    )
        requires
            self.issued_by(registration, capacity, locations), change.registered(capacity, locations),
            !change.available ==> change.record_sponsor.is_some() == registration.is_some(),
            !change.available && registration.is_some() ==> change.record_sponsor.unwrap().0 == registration.unwrap().0,
        ensures self.updated(change).issued_by(registration, capacity, locations),
    {
        let next = self.updated(change);
        assert forall|id: nat| #[trigger] next.births.dom().contains(id) implies {
            let claim = next.births[id];
            &&& claim.registered(capacity, locations)
            &&& claim.record_sponsor.is_some() == registration.is_some()
            &&& claim.record_sponsor.is_some() ==> claim.record_sponsor.unwrap().0 == registration.unwrap().0
        } by {
            if change.available || id != next.revision {
                assert(self.births.dom().contains(id));
            }
        }
    }

    /// Every successful claim adds one occupied position and every
    /// return removes one. A read which writes the same bits adds neither.
    pub open spec fn counted(self) -> bool {
        &&& self.revision + self.occupied.len() == 2 * self.births.len()
        &&& self.change.is_some() && !self.change.unwrap().available
            ==> self.births.get(self.revision) == self.change
        &&& forall|id: nat| #[trigger] self.births.dom().contains(id) ==> {
            let claim = self.births[id];
            0 < id <= self.revision && claim.valid() && !claim.available
        }
    }

    pub open spec fn includes(self, older: Self) -> bool {
        &&& older.revision <= self.revision
        &&& forall|id: nat| id <= older.revision ==>
            #[trigger] self.births.get(id) == older.births.get(id)
    }

    pub(super) proof fn preserve_claims(self, older: Self, change: InventoryChange)
        requires self.includes(older),
        ensures self.updated(change).includes(older),
    {
        let next = self.updated(change);
        assert forall|id: nat| id <= older.revision implies
            #[trigger] next.births.get(id) == older.births.get(id) by {
            assert(id != next.revision);
            assert(self.births.get(id) == older.births.get(id));
        }
    }

    pub(super) proof fn count_change(self, change: InventoryChange)
        requires
            self.counted(), change.valid(), change.available == self.occupied.contains(change.index()),
        ensures self.updated(change).counted(),
    {
        let next = self.updated(change);
        if change.available {
            assert(next.occupied.len() + 1 == self.occupied.len());
        } else {
            assert(!self.births.dom().contains(next.revision));
            assert(next.births.dom() =~= self.births.dom().insert(next.revision));
            assert(next.births.len() == self.births.len() + 1);
            assert(next.occupied.len() == self.occupied.len() + 1);
        }
        assert forall|id: nat| #[trigger] next.births.dom().contains(id) implies {
            let claim = next.births[id];
            0 < id <= next.revision && claim.valid() && !claim.available
        } by {
            if id != next.revision || change.available {
                assert(self.births.dom().contains(id));
            }
        }
    }

    pub open spec fn new_claims(self, older: Self) -> Set<nat> {
        self.births.dom().difference(older.births.dom())
    }

    /// Every record or epoch bitmap obeys this bound, including calls
    /// paused at an occupied entry across the beginning of the interval.
    pub(in crate::pool::banked_lifo) proof fn bound_changes(self, older: Self)
        requires self.includes(older), self.counted(), older.counted(),
        ensures
            self.revision <= older.revision + older.occupied.len() + 2 * self.new_claims(older).len(),
            self.revision + self.occupied.len()
                == older.revision + older.occupied.len() + 2 * self.new_claims(older).len(),
            forall|id: nat| #[trigger] self.new_claims(older).contains(id) ==> {
                let claim = self.births[id];
                &&& self.births.dom().contains(id) && older.revision < id <= self.revision
                &&& claim.valid() && !claim.available
            },
    {
        let all = self.births.dom();
        let prior = older.births.dom();
        assert(prior.subset_of(all)) by {
            assert forall|id: nat| #[trigger] prior.contains(id) implies all.contains(id) by {
                assert(id <= older.revision);
                assert(self.births.get(id) == older.births.get(id));
            }
        }
        assert forall|id: nat| #[trigger] self.new_claims(older).contains(id) implies {
            let claim = self.births[id];
            &&& self.births.dom().contains(id) && older.revision < id <= self.revision
            &&& claim.valid() && !claim.available
        } by {
            if id <= older.revision {
                assert(self.births.get(id) == older.births.get(id));
            }
        }
        crate::pool::banked_lifo::trusted::quota::count_remaining(all, prior);
    }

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

impl super::Inventory {
    pub(in crate::pool::banked_lifo) proof fn count_changes(
        tracked &self, tracked first: &super::bitmap_inventory::samples, tracked last: &super::bitmap_inventory::samples,
    )
        requires first.instance_id() == self.id(), last.instance_id() == self.id(), first.key() <= last.key(),
        ensures
            first.value().counted() && last.value().counted() && last.value().includes(first.value()),
            first.value().revision == first.key(), last.value().revision == last.key(),
            last.key() <= first.key() + first.value().occupied.len() + 2 * last.value().new_claims(first.value()).len(),
    {
        self.machine.counted_interval(first.key(), first.value(), last.key(), last.value(), first, last);
        last.value().bound_changes(first.value());
    }
}

} // verus!
