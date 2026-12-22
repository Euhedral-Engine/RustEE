// verus: proven
//! Authentication of the raw lanes and parked actors sampled by one cohort RMW.

use vstd::prelude::*;
use vstd::tokens::InstanceId;

use crate::pool::banked_lifo::tagged::cohort::verus::CensusAnchor;
use crate::pool::banked_lifo::trusted::CohortRoots;
use crate::pool::banked_lifo::trusted::backings::{BackingPred, BackingState};
use crate::pool::banked_lifo::trusted::rejected_records::{
    RejectedKey, RejectedRecord, rejected_lanes_match,
};
use crate::pool::banked_lifo::trusted::root_records::PublicationKey;
use crate::pool::banked_lifo::trusted::slot_actors::{ParkedActors, SlotActorCatalog};

verus! {

pub(super) tracked struct RawLaneSnapshot {
    tracked anchor: CensusAnchor,
    ghost catalog: InstanceId,
    ghost parked: Map<nat, nat>,
    ghost live: Map<nat, PublicationKey>,
    ghost lanes: Map<nat, RejectedKey>,
    ghost rejected: Map<RejectedKey, RejectedRecord>,
}

impl RawLaneSnapshot {
    pub(in crate::pool::banked_lifo) closed spec fn at(
        self, root: CohortRoots::messages, catalog: InstanceId,
    ) -> bool {
        self.anchor.root() == root && self.catalog == catalog
    }

    pub(in crate::pool::banked_lifo) closed spec fn parked(self) -> Map<nat, nat> { self.parked }

    pub(in crate::pool::banked_lifo) closed spec fn live(self) -> Map<nat, PublicationKey> { self.live }

    pub(in crate::pool::banked_lifo) closed spec fn lanes(self) -> Map<nat, RejectedKey> { self.lanes }

    pub(in crate::pool::banked_lifo) closed spec fn rejected(self) -> Map<RejectedKey, RejectedRecord> { self.rejected }

    pub(super) proof fn read(
        tracked anchor: CensusAnchor, tracked catalog: &SlotActorCatalog,
        tracked backing: &BackingState, tracked parked: &ParkedActors,
    ) -> (tracked sample: Self)
        requires
            BackingPred::well_formed(*backing, backing.0.id()),
            backing.0.catalog() == catalog.id(), parked.instance_id() == catalog.id(),
        ensures
            sample.at(anchor.root(), catalog.id()),
            sample.parked() == parked.value(),
            sample.live() == backing.1.1.1.value(),
            sample.live().dom().disjoint(sample.parked().dom()),
            sample.live().dom().subset_of(Set::<nat>::range(0, catalog.capacity() as nat)),
            (sample.rejected(), sample.lanes()) == BackingPred::rejected_census(*backing),
            rejected_lanes_match(sample.rejected(), sample.lanes()),
            forall|key: RejectedKey| #[trigger] sample.rejected().dom().contains(key)
                ==> sample.rejected()[key].valid(key) && sample.rejected()[key].catalog == catalog.id()
                    && sample.rejected()[key].binding.key.budget.0 == backing.0.budget(),
            sample.lanes().dom().disjoint(sample.parked().dom()),
            sample.lanes().dom().subset_of(Set::<nat>::range(0, catalog.capacity() as nat)),
    {
        catalog.raw_lane_scope(parked, &backing.1.1.1);
        BackingPred::project_rejected_census(*backing);
        backing.0.live_rejection_rows(&backing.1.0);
        let (rejected, lanes) = BackingPred::rejected_census(*backing);
        RawLaneSnapshot {
            anchor, catalog: catalog.id(), parked: parked.value(), live: backing.1.1.1.value(), lanes, rejected,
        }
    }
}

} // verus!
