// verus: proven
//! Authentication of the raw lanes and parked actors sampled by one cohort RMW.

use vstd::prelude::*;
use vstd::tokens::InstanceId;

use crate::pool::banked_lifo::tagged::cohort::verus::CensusAnchor;
use crate::pool::banked_lifo::trusted::CohortRoots;
use crate::pool::banked_lifo::trusted::slot_actors::{
    ParkedActors, RawLaneCensus, SlotActorCatalog,
};

verus! {

pub(super) tracked struct RawLaneSnapshot {
    tracked anchor: CensusAnchor,
    ghost catalog: InstanceId,
    ghost parked: Map<nat, nat>,
    ghost lanes: Map<nat, (InstanceId, nat)>,
}

impl RawLaneSnapshot {
    pub(in crate::pool::banked_lifo) closed spec fn at(
        self, root: CohortRoots::messages, catalog: InstanceId,
    ) -> bool {
        self.anchor.root() == root && self.catalog == catalog
    }

    pub(in crate::pool::banked_lifo) closed spec fn parked(self) -> Map<nat, nat> { self.parked }

    pub(in crate::pool::banked_lifo) closed spec fn lanes(self) -> Map<nat, (InstanceId, nat)> { self.lanes }

    pub(super) proof fn read(
        tracked anchor: CensusAnchor, tracked catalog: &SlotActorCatalog,
        tracked parked: &ParkedActors, tracked lanes: &RawLaneCensus,
    ) -> (tracked sample: Self)
        requires parked.instance_id() == catalog.id(), lanes.instance_id() == catalog.id(),
        ensures
            sample.at(anchor.root(), catalog.id()),
            sample.parked() == parked.value(), sample.lanes() == lanes.value(),
            sample.lanes().dom().disjoint(sample.parked().dom()),
            sample.lanes().dom().subset_of(Set::<nat>::range(0, catalog.capacity() as nat)),
    {
        catalog.raw_lane_scope(parked, lanes);
        RawLaneSnapshot { anchor, catalog: catalog.id(), parked: parked.value(), lanes: lanes.value() }
    }
}

} // verus!
