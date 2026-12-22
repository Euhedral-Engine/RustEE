// verus: proven
//! Bitmap occupations and the actor roster at a cohort head sample.

use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;

use crate::pool::banked_lifo::free_ids::FreeIds;
use crate::pool::banked_lifo::trusted::backings::{BackingInvariant, BackingPred};
use crate::pool::banked_lifo::trusted::inventory::bitmap_inventory;
use crate::pool::banked_lifo::trusted::slot_actor_roster::{
    HeadActorState, RosterInvariant, registered_roster,
};
use crate::pool::banked_lifo::trusted::slot_actors::members_of;
use crate::pool::banked_lifo::trusted::{CohortRoots, MetadataKey};

verus! {

pub(in crate::pool::banked_lifo) tracked struct CensusSource<'a> {
    pub tracked records: &'a FreeIds,
    pub tracked epochs: &'a FreeIds,
    pub tracked roster: &'a RosterInvariant,
    pub tracked backing: &'a BackingInvariant,
}

pub(in crate::pool::banked_lifo) tracked struct CohortCensus {
    tracked records: bitmap_inventory::samples,
    tracked epochs: bitmap_inventory::samples,
    ghost head: (InstanceId, nat, InstanceId),
    ghost root: CohortRoots::messages,
    ghost parked: Map<nat, nat>,
    ghost available: Set<nat>,
    ghost raw_lanes: Map<nat, (InstanceId, nat)>,
}

impl CensusSource<'_> {
    pub(in crate::pool::banked_lifo) open spec fn namespaces(self) -> ISet<int> {
        iset![self.records.inventory_namespace(), self.epochs.inventory_namespace(), self.roster.namespace(),
            self.backing.namespace()]
    }

    pub(in crate::pool::banked_lifo) open spec fn registered(
        self, records: InstanceId, epoch_keys: Map<nat, MetadataKey>,
        catalog: InstanceId, capacity: u32, head_ns: int, backing: InstanceId,
    ) -> bool {
        let record_ns = self.records.inventory_namespace();
        let epoch_ns = self.epochs.inventory_namespace();
        let roster_ns = self.roster.namespace();
        &&& self.records.wf() && self.records.start_id() == records
        &&& self.epochs.wf() && self.epochs.keys() == epoch_keys
        &&& self.roster.constant() == (catalog, capacity)
        &&& self.backing.constant().1 == backing && self.backing.constant().2 == catalog
        &&& self.backing.namespace() != record_ns && self.backing.namespace() != epoch_ns
        &&& self.backing.namespace() != roster_ns && self.backing.namespace() != head_ns
        &&& record_ns != epoch_ns && record_ns != roster_ns && epoch_ns != roster_ns
        &&& head_ns != record_ns && head_ns != epoch_ns && head_ns != roster_ns
    }

    pub(in crate::pool::banked_lifo::tagged::cohort::sample) proof fn sample(
        tracked &self, tracked held: &HeadActorState, head: (InstanceId, nat, InstanceId),
        capacity: u32, available: u32, tracked root: &CohortRoots::messages,
        tracked actor_credit: OpenInvariantCredit, tracked record_credit: OpenInvariantCredit,
        tracked epoch_credit: OpenInvariantCredit, tracked backing_credit: OpenInvariantCredit,
    ) -> (tracked census: CohortCensus)
        requires
            self.records.wf(), self.epochs.wf(),
            self.roster.constant() == (head.0, capacity),
            self.backing.constant().2 == head.0,
            self.backing.namespace() != self.records.inventory_namespace(),
            self.backing.namespace() != self.epochs.inventory_namespace(),
            self.backing.namespace() != self.roster.namespace(),
            self.records.inventory_namespace() != self.epochs.inventory_namespace(),
            self.roster.namespace() != self.records.inventory_namespace(),
            self.roster.namespace() != self.epochs.inventory_namespace(),
            held.0.id() == head.0 && held.0.capacity() == capacity,
            registered_roster(held.0, head.1, head.2, held.1, held.2),
            held.1.dom().len() == available,
        ensures census.at(*self, head, capacity, available, *root),
        opens_invariants self.namespaces()
    {
        let tracked records = self.records.inventory();
        let tracked epochs = self.epochs.inventory();
        let tracked sampled;
        open_atomic_invariant_in_proof!(actor_credit => self.roster.inner() => current => {
            held.0.project_roster(head.1, head.2, held.1, &held.2, &current.1);
            open_atomic_invariant_in_proof!(backing_credit => self.backing.inner() => backing => {
                BackingPred::opened(self.backing.constant(), &backing);
                let tracked records = records.sample_current(record_credit);
                let tracked epochs = epochs.sample_current(epoch_credit);
                held.0.raw_lane_range(&backing.1.1.1);
                let raw_lanes = backing.1.1.1.value();
                assert forall|actor: nat| #[trigger] held.1.dom().contains(actor) implies !raw_lanes.dom().contains(actor) by {
                    let tracked member = held.1.tracked_borrow(actor);
                    held.0.observed_raw_lane(actor, None, &member.1, &backing.1.1.1);
                }
                sampled = CohortCensus {
                    records, epochs, head, root: *root, parked: current.1.value(), available: held.1.dom(), raw_lanes,
                };
            });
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
    pub(in crate::pool::banked_lifo) closed spec fn head(self) -> (InstanceId, nat, InstanceId) { self.head }

    pub(in crate::pool::banked_lifo) closed spec fn root(self) -> CohortRoots::messages { self.root }

    pub(in crate::pool::banked_lifo) closed spec fn records(self) -> bitmap_inventory::samples { self.records }

    pub(in crate::pool::banked_lifo) closed spec fn epochs(self) -> bitmap_inventory::samples { self.epochs }

    pub(in crate::pool::banked_lifo) closed spec fn parked(self) -> Map<nat, nat> { self.parked }

    pub(in crate::pool::banked_lifo) closed spec fn available(self) -> Set<nat> { self.available }

    pub(in crate::pool::banked_lifo) closed spec fn raw_lanes(self) -> Map<nat, (InstanceId, nat)> { self.raw_lanes }

    pub(in crate::pool::banked_lifo) proof fn record_snapshot(tracked &self) -> (tracked snapshot: &bitmap_inventory::samples)
        ensures *snapshot == self.records(),
    {
        &self.records
    }

    pub(in crate::pool::banked_lifo) proof fn epoch_snapshot(tracked &self) -> (tracked snapshot: &bitmap_inventory::samples)
        ensures *snapshot == self.epochs(),
    {
        &self.epochs
    }

    pub(in crate::pool::banked_lifo) open spec fn at(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId), capacity: u32,
        available: u32, root: CohortRoots::messages,
    ) -> bool {
        &&& self.head() == head && self.root() == root
        &&& self.records().instance_id() == source.records.inventory_id()
        &&& self.records().key() == self.records().value().revision && self.records().value().valid()
        &&& self.epochs().instance_id() == source.epochs.inventory_id()
        &&& self.epochs().key() == self.epochs().value().revision && self.epochs().value().valid()
        &&& self.available() == members_of(self.parked(), head.1)
        &&& self.available().len() == available
        &&& self.available().subset_of(Set::<nat>::range(0, capacity as nat))
        &&& self.raw_lanes().dom().disjoint(self.available())
        &&& self.raw_lanes().dom().subset_of(Set::<nat>::range(0, capacity as nat))
    }
}

} // verus!
