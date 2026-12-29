// verus: proven
//! Authentication of the raw lanes and parked actors sampled by one cohort RMW.

use vstd::prelude::*;
use vstd::tokens::InstanceId;

use crate::pool::banked_lifo::tagged::cohort::verus::CensusAnchor;
use crate::pool::banked_lifo::trusted::CohortRoots;
use crate::pool::banked_lifo::trusted::backings::{BackingPred, BackingState};
use crate::pool::banked_lifo::trusted::rejected_records::{
    RejectedKey, RejectedRecord, RejectedRow, rejected_lanes_match,
};
use crate::pool::banked_lifo::trusted::slot_actors::{
    ParkedActors, RawActorRight, RawLane, SlotActorCatalog,
};

verus! {

pub(super) tracked struct RawLaneSnapshot {
    tracked anchor: CensusAnchor,
    ghost catalog: InstanceId,
    ghost parked: Map<nat, nat>,
    ghost lanes: Map<nat, RawLane>,
    ghost rejected: Map<RejectedKey, RejectedRecord>,
}

impl RawLaneSnapshot {
    pub(in crate::pool::banked_lifo) closed spec fn at(
        self, root: CohortRoots::messages, catalog: InstanceId,
    ) -> bool {
        self.anchor.root() == root && self.catalog == catalog
    }

    pub(in crate::pool::banked_lifo) closed spec fn parked(self) -> Map<nat, nat> { self.parked }

    pub(in crate::pool::banked_lifo) closed spec fn lanes(self) -> Map<nat, RawLane> { self.lanes }

    pub(in crate::pool::banked_lifo) closed spec fn rejected(self) -> Map<RejectedKey, RejectedRecord> { self.rejected }

    /// The actor's raw right reads the same lane the sample holds for it.
    pub(in crate::pool::banked_lifo) closed spec fn holds_lane(self, right: RawActorRight) -> bool {
        self.lanes.get(right.key()) == right.value()
    }

    /// A held rejected row is in the sample unchanged.
    pub(in crate::pool::banked_lifo) closed spec fn holds_row(self, row: RejectedRow) -> bool {
        self.rejected.get(row.key()) == Some(row.value())
    }

    pub(super) proof fn read(
        tracked anchor: CensusAnchor, tracked catalog: &SlotActorCatalog,
        tracked backing: &BackingState, tracked parked: &ParkedActors,
        tracked right: Option<&RawActorRight>, tracked row: Option<&RejectedRow>,
    ) -> (tracked sample: Self)
        requires
            BackingPred::well_formed(*backing, backing.0.id()),
            backing.0.catalog() == catalog.id(), parked.instance_id() == catalog.id(),
            right.is_some() ==> right.unwrap().instance_id() == catalog.id(),
            row.is_some() ==> row.unwrap().instance_id() == backing.0.id(),
        ensures
            right.is_some() ==> sample.holds_lane(*right.unwrap()),
            right.is_some() ==> sample.lanes().get(right.unwrap().key()) == right.unwrap().value(),
            row.is_some() ==> sample.holds_row(*row.unwrap()),
            sample.at(anchor.root(), catalog.id()),
            sample.parked() == parked.value(),
            (sample.rejected(), sample.lanes()) == BackingPred::rejected_census(*backing),
            rejected_lanes_match(sample.rejected(), sample.lanes()),
            forall|key: RejectedKey| #[trigger] sample.rejected().dom().contains(key)
                ==> sample.rejected()[key].valid(key) && sample.rejected()[key].catalog == catalog.id()
                    && sample.rejected()[key].binding.key.budget.0 == backing.0.budget(),
            sample.lanes().dom().disjoint(sample.parked().dom()),
            sample.lanes().dom().subset_of(Set::<nat>::range(0, catalog.capacity() as nat)),
    {
        catalog.raw_lane_scope(parked, &backing.1.1.1.0);
        BackingPred::project_rejected_census(*backing);
        backing.0.live_rejection_rows(&backing.1.0);
        if right.is_some() {
            let tracked held = right.tracked_unwrap();
            catalog.observed_raw_lane(held.key(), held.value(), held, &backing.1.1.1.0);
        }
        if row.is_some() {
            let tracked held = row.tracked_unwrap();
            backing.0.current_rejected(held.key(), held.value(), &backing.1.0, held);
        }
        let (rejected, lanes) = BackingPred::rejected_census(*backing);
        RawLaneSnapshot {
            anchor, catalog: catalog.id(), parked: parked.value(), lanes, rejected,
        }
    }
}

} // verus!
