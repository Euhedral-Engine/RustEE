// verus: proven
//! Live counted memberships and raw lanes at one cohort RMW.

use vstd::prelude::*;

use crate::pool::banked_lifo::trusted::backings::{BackingPred, BackingState, MemberKey};
use crate::pool::banked_lifo::trusted::id_model::OccupationId;
use crate::pool::banked_lifo::trusted::inventory::{Revision, bitmap_inventory};
use crate::pool::banked_lifo::trusted::root_records::PublicationKey;
use crate::pool::banked_lifo::trusted::slot_actors::{ParkedActors, RawLane, SlotActorCatalog};

verus! {

pub(in crate::pool::banked_lifo) ghost struct CountedMember {
    pub member: MemberKey,
    pub publication: PublicationKey,
    pub occupation: OccupationId,
}

pub(in crate::pool::banked_lifo) ghost struct MemberCensus {
    members: Map<nat, CountedMember>,
    admitted: Map<nat, MemberKey>,
    records: bitmap_inventory::samples,
}

impl MemberCensus {
    pub(in crate::pool::banked_lifo) closed spec fn members(self) -> Map<nat, CountedMember> { self.members }

    pub(in crate::pool::banked_lifo) closed spec fn admitted(self) -> Map<nat, MemberKey> { self.admitted }

    pub(in crate::pool::banked_lifo) closed spec fn projects(
        self, records: bitmap_inventory::samples, capacity: u32, parked: Map<nat, nat>,
    ) -> bool {
        &&& self.records == records
        &&& self.admitted.dom().disjoint(parked.dom())
        &&& self.admitted.dom().subset_of(Set::<nat>::range(0, capacity as nat))
        &&& self.members.dom().subset_of(self.admitted.dom())
        &&& forall|actor: nat| #[trigger] self.members.dom().contains(actor) ==> {
            let counted = self.members[actor];
            &&& counted.member == self.admitted[actor]
            &&& Revision::of(records).has_occupation(counted.occupation)
        }
    }

    pub(super) proof fn read(
        tracked records: &bitmap_inventory::samples, tracked catalog: &SlotActorCatalog,
        tracked backing: &BackingState, tracked parked: &ParkedActors,
    ) -> (sample: Self)
        requires
            BackingPred::well_formed(*backing, backing.0.id()),
            backing.0.catalog() == catalog.id(), parked.instance_id() == catalog.id(),
        ensures
            sample.projects(*records, catalog.capacity(), parked.value()),
            sample.admitted() == backing.1.1.0.1.value(),
    {
        let tracked current = &backing.1.1.0.1;
        catalog.admitted_scope(parked, current);
        let admitted = current.value();
        let support = backing.1.0.value().members;
        let revision = Revision::of(*records);
        let live = admitted.dom().filter(|actor: nat| {
            let key = admitted[actor];
            &&& support.dom().contains(key) && support[key].record.is_some()
            &&& revision.has_occupation(support[key].record.unwrap().occupation())
        });
        let members = Map::new(live, |actor: nat| {
            let key = admitted[actor];
            let units = support[key].record.unwrap();
            CountedMember { member: key, publication: (units.publication.instance_id(), units.birth), occupation: units.occupation() }
        });
        assert(members.dom().subset_of(admitted.dom()));
        assert forall|actor: nat| #[trigger] members.dom().contains(actor) implies {
            &&& members[actor].member == admitted[actor]
            &&& revision.has_occupation(members[actor].occupation)
        } by { assert(live.contains(actor)); }
        Self { members, admitted, records: *records }
    }

    /// The member can share its second position only with a raw lane for the same occupation.
    pub(in crate::pool::banked_lifo) open spec fn second_position(
        self, raw: Map<nat, RawLane>, actor: nat,
    ) -> Option<OccupationId> {
        if self.members().dom().contains(actor) {
            let occupation = self.members()[actor].occupation;
            if !raw.dom().contains(actor) || raw[actor].occupation == occupation {
                Some(occupation)
            } else { None }
        } else { None }
    }

    pub(super) proof fn project_second_position(
        self, records: bitmap_inventory::samples, capacity: u32, parked: Map<nat, nat>, raw: Map<nat, RawLane>, actor: nat,
    )
        requires self.projects(records, capacity, parked), self.second_position(raw, actor).is_some(),
        ensures
            self.admitted().get(actor) == Some(self.members()[actor].member),
            actor < capacity && !parked.dom().contains(actor),
            Revision::of(records).has_occupation(self.second_position(raw, actor).unwrap()),
            raw.dom().contains(actor) ==> raw[actor].occupation == self.second_position(raw, actor).unwrap(),
    {
        assert(self.members().dom().contains(actor));
    }
}

} // verus!
