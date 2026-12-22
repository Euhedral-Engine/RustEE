// verus: proven
//! Bitmap occupations and the actor roster at a cohort head sample.

use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;

use super::super::free_ids::FreeIds;
use super::MetadataKey;
use super::inventory::bitmap_inventory;
use super::slot_actor_roster::{HeadActorState, RosterInvariant, registered_roster};
use super::slot_actors::members_of;

verus! {

pub(in crate::pool::banked_lifo) tracked struct CensusSource<'a> {
    pub tracked records: &'a FreeIds,
    pub tracked epochs: &'a FreeIds,
    pub tracked roster: &'a RosterInvariant,
}

pub(in crate::pool::banked_lifo) tracked struct CohortCensus {
    pub tracked records: bitmap_inventory::samples,
    pub tracked epochs: bitmap_inventory::samples,
    pub ghost head: (InstanceId, nat, InstanceId),
    pub ghost revision: nat,
    pub ghost parked: Map<nat, nat>,
    pub ghost available: Set<nat>,
}

impl CensusSource<'_> {
    pub(in crate::pool::banked_lifo) open spec fn namespaces(self) -> ISet<int> {
        iset![self.records.inventory_namespace(), self.epochs.inventory_namespace(), self.roster.namespace()]
    }

    pub(in crate::pool::banked_lifo) open spec fn registered(
        self, records: InstanceId, epoch_keys: Map<nat, MetadataKey>,
        catalog: InstanceId, capacity: u32, head_ns: int,
    ) -> bool {
        let record_ns = self.records.inventory_namespace();
        let epoch_ns = self.epochs.inventory_namespace();
        let roster_ns = self.roster.namespace();
        &&& self.records.wf() && self.records.start_id() == records
        &&& self.epochs.wf() && self.epochs.keys() == epoch_keys
        &&& self.roster.constant() == (catalog, capacity)
        &&& record_ns != epoch_ns && record_ns != roster_ns && epoch_ns != roster_ns
        &&& head_ns != record_ns && head_ns != epoch_ns && head_ns != roster_ns
    }

    pub(in crate::pool::banked_lifo) proof fn sample(
        tracked &self, tracked held: &HeadActorState, head: (InstanceId, nat, InstanceId),
        capacity: u32, available: u32, revision: nat,
        tracked actor_credit: OpenInvariantCredit, tracked record_credit: OpenInvariantCredit,
        tracked epoch_credit: OpenInvariantCredit,
    ) -> (tracked census: CohortCensus)
        requires
            self.records.wf(), self.epochs.wf(),
            self.roster.constant() == (head.0, capacity),
            self.records.inventory_namespace() != self.epochs.inventory_namespace(),
            self.roster.namespace() != self.records.inventory_namespace(),
            self.roster.namespace() != self.epochs.inventory_namespace(),
            held.0.id() == head.0 && held.0.capacity() == capacity,
            registered_roster(held.0, head.1, head.2, held.1, held.2),
            held.1.dom().len() == available,
        ensures census.at(*self, head, capacity, available, revision),
        opens_invariants self.namespaces()
    {
        let tracked records = self.records.inventory();
        let tracked epochs = self.epochs.inventory();
        let tracked sampled;
        open_atomic_invariant_in_proof!(actor_credit => self.roster.inner() => current => {
            held.0.project_roster(head.1, head.2, held.1, &held.2, &current.1);
            let tracked records = records.sample_current(record_credit);
            let tracked epochs = epochs.sample_current(epoch_credit);
            sampled = CohortCensus {
                records, epochs, head, revision, parked: current.1.value(), available: held.1.dom(),
            };
            assert(sampled.parked == current.1.value());
            assert(sampled.available == held.1.dom());
        });
        range_set_properties(0nat, capacity as nat);
        assert forall|actor: nat| #[trigger] sampled.available.contains(actor)
            implies Set::<nat>::range(0, capacity as nat).contains(actor) by {
            assert(held.1.dom().contains(actor));
            assert(actor < capacity);
        }
        sampled
    }
}

impl CohortCensus {
    pub(in crate::pool::banked_lifo) open spec fn at(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId), capacity: u32,
        available: u32, revision: nat,
    ) -> bool {
        &&& self.head == head && self.revision == revision
        &&& self.records.instance_id() == source.records.inventory_id()
        &&& self.records.key() == self.records.value().revision && self.records.value().valid()
        &&& self.epochs.instance_id() == source.epochs.inventory_id()
        &&& self.epochs.key() == self.epochs.value().revision && self.epochs.value().valid()
        &&& self.available == members_of(self.parked, head.1)
        &&& self.available.len() == available
        &&& self.available.subset_of(Set::<nat>::range(0, capacity as nat))
    }
}

} // verus!
