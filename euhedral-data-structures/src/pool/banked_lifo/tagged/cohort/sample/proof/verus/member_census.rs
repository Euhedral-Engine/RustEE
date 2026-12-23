// verus: proven
//! Live counted memberships and raw lanes at one cohort RMW.

use vstd::prelude::*;

use crate::pool::banked_lifo::trusted::backings::{
    BackingPred, BackingState, MemberKey, MemberSupport,
};
use crate::pool::banked_lifo::trusted::id_model::OccupationId;
use crate::pool::banked_lifo::trusted::inventory::{Revision, bitmap_inventory};
use crate::pool::banked_lifo::trusted::refs_model::ReferenceUnits;
use crate::pool::banked_lifo::trusted::root_records::PublicationKey;
use crate::pool::banked_lifo::trusted::slot_actors::{ParkedActors, RawLane, SlotActorCatalog};

use super::census::CohortCensus;

verus! {

pub(in crate::pool::banked_lifo) ghost struct CountedMember {
    pub member: MemberKey,
    pub publication: PublicationKey,
    pub occupation: OccupationId,
}

pub(in crate::pool::banked_lifo) ghost struct MemberCensus {
    members: Map<nat, CountedMember>,
    enrolled: Map<nat, MemberKey>,
    ledger: Map<MemberKey, MemberSupport>,
    records: bitmap_inventory::samples,
}

impl MemberCensus {
    pub(in crate::pool::banked_lifo) closed spec fn members(self) -> Map<nat, CountedMember> { self.members }

    pub(in crate::pool::banked_lifo) closed spec fn enrolled(self) -> Map<nat, MemberKey> { self.enrolled }

    /// The ledger record of an enrolled actor whose occupation is live in the sample.
    pub(in crate::pool::banked_lifo) closed spec fn live_record(self, actor: nat) -> Option<ReferenceUnits> {
        if self.enrolled.dom().contains(actor) {
            let key = self.enrolled[actor];
            if self.ledger.dom().contains(key) && self.ledger[key].record.is_some()
                && Revision::of(self.records).has_occupation(self.ledger[key].record.unwrap().occupation())
            { self.ledger[key].record } else { None }
        } else { None }
    }

    /// `members` is exactly the enrolled actors with a live ledger record, named by that record.
    pub(in crate::pool::banked_lifo) closed spec fn projects(
        self, records: bitmap_inventory::samples, capacity: u32, parked: Map<nat, nat>,
    ) -> bool {
        &&& self.records == records
        &&& self.enrolled.dom().disjoint(parked.dom())
        &&& self.enrolled.dom().subset_of(Set::<nat>::range(0, capacity as nat))
        &&& self.members.dom().subset_of(self.enrolled.dom())
        &&& forall|actor: nat| #[trigger] self.members.dom().contains(actor) <==> self.live_record(actor).is_some()
        &&& forall|actor: nat| #[trigger] self.members.dom().contains(actor) ==> {
            let counted = self.members[actor];
            let units = self.live_record(actor).unwrap();
            &&& counted.member == self.enrolled[actor]
            &&& counted.publication == (units.publication.instance_id(), units.birth)
            &&& counted.occupation == units.occupation()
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
            sample.enrolled() == backing.1.1.0.1.value(),
    {
        let tracked current = &backing.1.1.0.1;
        catalog.enrolled_scope(parked, current);
        let enrolled = current.value();
        let support = backing.1.0.value().members;
        let revision = Revision::of(*records);
        let live = enrolled.dom().filter(|actor: nat| {
            let key = enrolled[actor];
            &&& support.dom().contains(key) && support[key].record.is_some()
            &&& revision.has_occupation(support[key].record.unwrap().occupation())
        });
        let members = Map::new(live, |actor: nat| {
            let key = enrolled[actor];
            let units = support[key].record.unwrap();
            CountedMember { member: key, publication: (units.publication.instance_id(), units.birth), occupation: units.occupation() }
        });
        assert(members.dom().subset_of(enrolled.dom()));
        assert forall|actor: nat| #[trigger] members.dom().contains(actor) implies {
            &&& members[actor].member == enrolled[actor]
            &&& revision.has_occupation(members[actor].occupation)
        } by { assert(live.contains(actor)); }
        let sample = Self { members, enrolled, ledger: support, records: *records };
        assert forall|actor: nat| #[trigger] sample.members.dom().contains(actor) <==> sample.live_record(actor).is_some() by {
            if enrolled.dom().contains(actor) { assert(live.contains(actor) == sample.live_record(actor).is_some()); }
        }
        sample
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
            self.enrolled().get(actor) == Some(self.members()[actor].member),
            actor < capacity && !parked.dom().contains(actor),
            Revision::of(records).has_occupation(self.second_position(raw, actor).unwrap()),
            raw.dom().contains(actor) ==> raw[actor].occupation == self.second_position(raw, actor).unwrap(),
    {
        assert(self.members().dom().contains(actor));
    }
}

impl CohortCensus {
    /// The position the member shares with its raw lane, from this sample's own records and lanes.
    pub(in crate::pool::banked_lifo) open spec fn second_position(self, actor: nat) -> Option<OccupationId> {
        self.memberships().second_position(self.raw_lanes(), actor)
    }

    pub(in crate::pool::banked_lifo) proof fn project_second_position(self, capacity: u32, actor: nat)
        requires
            self.memberships().projects(self.records(), capacity, self.parked()),
            self.second_position(actor).is_some(),
        ensures
            self.memberships().enrolled().get(actor) == Some(self.memberships().members()[actor].member),
            actor < capacity && !self.parked().dom().contains(actor),
            Revision::of(self.records()).has_occupation(self.second_position(actor).unwrap()),
            self.raw_lanes().dom().contains(actor) ==> self.raw_lanes()[actor].occupation == self.second_position(actor).unwrap(),
    {
        self.memberships().project_second_position(self.records(), capacity, self.parked(), self.raw_lanes(), actor);
    }
}

} // verus!
