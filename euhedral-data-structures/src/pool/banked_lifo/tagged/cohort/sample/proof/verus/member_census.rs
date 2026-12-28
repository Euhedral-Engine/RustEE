// verus: proven
//! Counted memberships, live, departing or completed and not yet settled, and raw lanes at one cohort RMW.

use vstd::prelude::*;

use crate::pool::banked_lifo::trusted::CohortRoots;
use crate::pool::banked_lifo::trusted::backings::{
    BackingPred, BackingState, MemberHandle, MemberKey, ReleaseRight,
};
use crate::pool::banked_lifo::trusted::id_model::OccupationId;
use crate::pool::banked_lifo::trusted::inventory::{Revision, bitmap_inventory};
use crate::pool::banked_lifo::trusted::refs_model::ReferenceUnits;
use crate::pool::banked_lifo::trusted::root_records::PublicationKey;
use crate::pool::banked_lifo::trusted::slot_actors::{ParkedActors, RawLane, SlotActorCatalog};
use crate::pool::banked_lifo::trusted::{ActorPhase, SlotActor};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::tokens::InstanceId;

use super::census::{CensusSource, CohortCensus};

verus! {

pub(in crate::pool::banked_lifo) ghost struct CountedMember {
    pub member: MemberKey,
    pub publication: PublicationKey,
    pub occupation: OccupationId,
}

pub(in crate::pool::banked_lifo) ghost struct MemberCensus {
    members: Map<nat, CountedMember>,
    enrolled: Map<nat, MemberKey>,
    ledger: Map<MemberKey, ReferenceUnits>,
    records: bitmap_inventory::samples,
}

/// A running holder's actor and the member handle whose row counts its unit, with no raw right.
pub(in crate::pool::banked_lifo) tracked struct HeldMember<'a> {
    tracked actor: &'a SlotActor,
    tracked member: &'a MemberHandle,
    ghost view: ThreadView,
}

impl<'a> HeldMember<'a> {
    pub(in crate::pool::banked_lifo) closed spec fn actor(self) -> SlotActor { *self.actor }

    pub(in crate::pool::banked_lifo) closed spec fn member(self) -> MemberHandle { *self.member }

    pub(in crate::pool::banked_lifo) closed spec fn view(self) -> ThreadView { self.view }

    pub(in crate::pool::banked_lifo) closed spec fn registered(self, backing: InstanceId, catalog: InstanceId) -> bool {
        &&& self.actor.instance_id() == catalog && self.member.instance_id() == backing
        &&& self.member.value().unit().is_some()
        &&& self.actor.value() == ActorPhase::for_member(self.member.key())
    }

    pub(in crate::pool::banked_lifo) proof fn borrow(
        tracked actor: &'a SlotActor, tracked member: &'a MemberHandle, view: ThreadView,
    ) -> (tracked held: Self)
        requires
            member.value().unit().is_some(),
            actor.value() == ActorPhase::for_member(member.key()),
        ensures
            held.actor() == *actor, held.member() == *member, held.view() == view,
            held.registered(member.instance_id(), actor.instance_id()),
    {
        Self { actor, member, view }
    }

    /// The occupation the holder's counted unit names.
    pub(in crate::pool::banked_lifo) closed spec fn occupation(self) -> OccupationId {
        self.member.value().unit().unwrap().occupation()
    }
}

impl MemberCensus {
    pub(in crate::pool::banked_lifo) closed spec fn members(self) -> Map<nat, CountedMember> { self.members }

    pub(in crate::pool::banked_lifo) closed spec fn enrolled(self) -> Map<nat, MemberKey> { self.enrolled }

    pub(in crate::pool::banked_lifo) closed spec fn ledger(self) -> Map<MemberKey, ReferenceUnits> { self.ledger }

    /// A completed row still has a sponsor until its units have been released.
    pub(in crate::pool::banked_lifo) open spec fn covered(self) -> bool {
        forall|key: MemberKey| #[trigger] self.ledger().dom().contains(key)
            ==> BackingPred::enrolled_under(self.enrolled(), key)
    }

    pub(super) proof fn hold_completed(
        self, tracked right: &ReleaseRight, tracked backing: &BackingState,
    )
        requires
            BackingPred::well_formed(*backing, right.instance_id()),
            self.ledger() == backing.1.0.value().counted_units(),
        ensures self.ledger().get(right.key()) == right.value(),
    {
        backing.0.released_row(right.key(), right.value(), &backing.1.0, right);
        assert(backing.1.0.value().released.dom().contains(right.key()));
    }

    /// The ledger record of an enrolled actor whose occupation is live in the sample.
    pub(in crate::pool::banked_lifo) closed spec fn live_record(self, actor: nat) -> Option<ReferenceUnits> {
        if self.enrolled.dom().contains(actor) {
            let key = self.enrolled[actor];
            if self.ledger.dom().contains(key) && Revision::of(self.records).has_occupation(self.ledger[key].occupation())
            { Some(self.ledger[key]) } else { None }
        } else { None }
    }

    /// The holder is the enrolled actor of its key, and its record is live exactly when its occupation is.
    pub(in crate::pool::banked_lifo) closed spec fn holds(self, holder: HeldMember<'_>) -> bool {
        let actor = holder.actor().key();
        let record = holder.member().value().unit().unwrap();
        &&& self.enrolled.get(actor) == Some(holder.member().key())
        &&& self.live_record(actor) == if Revision::of(self.records).has_occupation(record.occupation()) {
            Some(record) } else { None }
    }

    pub(super) proof fn held_scope(
        self, holder: HeldMember<'_>, records: bitmap_inventory::samples, capacity: u32, parked: Map<nat, nat>,
    )
        requires self.projects(records, capacity, parked), self.holds(holder),
        ensures
            holder.actor().key() < capacity && !parked.dom().contains(holder.actor().key()),
            self.members().dom().contains(holder.actor().key())
                == Revision::of(records).has_occupation(holder.occupation()),
            self.members().dom().contains(holder.actor().key()) ==>
                self.members()[holder.actor().key()].occupation == holder.occupation(),
    {
        let actor = holder.actor().key();
        assert(self.enrolled.dom().contains(actor));
    }

    pub(super) proof fn hold(
        self, tracked held: &HeldMember<'_>, tracked catalog: &SlotActorCatalog, tracked backing: &BackingState,
    )
        requires
            BackingPred::well_formed(*backing, backing.0.id()),
            held.registered(backing.0.id(), catalog.id()), backing.0.catalog() == catalog.id(),
            self.enrolled() == backing.1.1.0.1.value(),
            self.ledger() == backing.1.0.value().counted_units(),
        ensures
            self.holds(*held),
            !backing.1.1.1.0.value().dom().contains(held.actor().key()),
    {
        BackingPred::counts_unit(backing, held.member);
        assert(self.ledger().dom().contains(held.member.key()));
        assert(self.ledger()[held.member.key()] == held.member.value().unit().unwrap());
        catalog.enrolled_at(held.actor.key(), held.member.key(), held.actor, &backing.1.1.0.1);
        catalog.lanes_uncounted_scope(&backing.1.1.0.1, &backing.1.1.1.0);
    }

    /// `members` is exactly the enrolled actors whose ledger row, live, departing or completed and not yet settled,
    /// counts a unit of an occupation live in the sample, named by that unit.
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
            sample.covered(),
            sample.enrolled() == backing.1.1.0.1.value(),
            sample.ledger() == backing.1.0.value().counted_units(),
            sample.members().dom().disjoint(backing.1.1.1.0.value().dom()),
    {
        let tracked current = &backing.1.1.0.1;
        catalog.enrolled_scope(parked, current);
        catalog.lanes_uncounted_scope(current, &backing.1.1.1.0);
        let enrolled = current.value();
        let ledger = backing.1.0.value().counted_units();
        backing.0.counted_rows(&backing.1.0);
        assert forall|key: MemberKey| #[trigger] ledger.dom().contains(key)
            implies BackingPred::enrolled_under(enrolled, key) by {
            let state = backing.1.0.value();
            assert(state.unit_of(key).is_some());
            if !state.members.dom().contains(key) {
                assert(!state.departing.dom().contains(key));
                assert(state.released.dom().contains(key) && state.released[key].record.is_some());
            }
        }
        let revision = Revision::of(*records);
        let live = enrolled.dom().filter(|actor: nat| {
            let key = enrolled[actor];
            &&& ledger.dom().contains(key)
            &&& revision.has_occupation(ledger[key].occupation())
        });
        let members = Map::new(live, |actor: nat| {
            let key = enrolled[actor];
            let units = ledger[key];
            CountedMember { member: key, publication: (units.publication.instance_id(), units.birth), occupation: units.occupation() }
        });
        assert(members.dom().subset_of(enrolled.dom()));
        assert forall|actor: nat| #[trigger] members.dom().contains(actor) implies {
            &&& members[actor].member == enrolled[actor]
            &&& revision.has_occupation(members[actor].occupation)
        } by { assert(live.contains(actor)); }
        let sample = Self { members, enrolled, ledger, records: *records };
        assert forall|actor: nat| #[trigger] sample.members.dom().contains(actor) <==> sample.live_record(actor).is_some() by {
            if enrolled.dom().contains(actor) { assert(live.contains(actor) == sample.live_record(actor).is_some()); }
        }
        sample
    }

    /// A counted member holds its second position alone: its actor has no raw lane.
    pub(in crate::pool::banked_lifo) open spec fn second_position(self, actor: nat) -> Option<OccupationId> {
        if self.members().dom().contains(actor) { Some(self.members()[actor].occupation) } else { None }
    }

    pub(in crate::pool::banked_lifo) proof fn member_for_actor(
        self, records: bitmap_inventory::samples, capacity: u32, parked: Map<nat, nat>, actor: nat,
    )
        requires self.projects(records, capacity, parked), self.second_position(actor).is_some(),
        ensures self.enrolled().dom().contains(actor), self.ledger().dom().contains(self.enrolled()[actor]),
            self.ledger()[self.enrolled()[actor]].occupation() == self.second_position(actor).unwrap(),
    {}

    pub(super) proof fn project_second_position(
        self, records: bitmap_inventory::samples, capacity: u32, parked: Map<nat, nat>, actor: nat,
    )
        requires self.projects(records, capacity, parked), self.second_position(actor).is_some(),
        ensures
            self.enrolled().get(actor) == Some(self.members()[actor].member),
            actor < capacity && !parked.dom().contains(actor),
            Revision::of(records).has_occupation(self.second_position(actor).unwrap()),
    {
        assert(self.members().dom().contains(actor));
    }
}

impl CohortCensus {
    /// No counted member's actor has a raw lane.
    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn members_lane_free(self) -> bool {
        self.memberships().members().dom().disjoint(self.raw_lanes().dom())
    }

    /// The holder's actor has no raw lane.
    #[verifier::opaque]
    pub(in crate::pool::banked_lifo) open spec fn holder_lane_free(self, source: CensusSource<'_>) -> bool {
        source.holder.is_some() ==> !self.raw_lanes().dom().contains(source.holder.unwrap().actor().key())
    }

    /// The position the member shares with its raw lane, from this sample's own records and lanes.
    pub(in crate::pool::banked_lifo) open spec fn second_position(self, actor: nat) -> Option<OccupationId> {
        self.memberships().second_position(actor)
    }

    /// A row keeps its place through transfer, departure and release.
    pub(in crate::pool::banked_lifo) proof fn project_counted(self, capacity: u32, key: MemberKey) -> (actor: nat)
        requires
            self.memberships().projects(self.records(), capacity, self.parked()),
            self.memberships().covered(), self.members_lane_free(),
            self.memberships().ledger().dom().contains(key),
        ensures
            self.memberships().enrolled().get(actor) == Some(key),
            actor < capacity && !self.parked().dom().contains(actor),
            self.second_position(actor) == if Revision::of(self.records()).has_occupation(self.memberships().ledger()[key].occupation()) {
                Some(self.memberships().ledger()[key].occupation())
            } else { None },
            self.second_position(actor).is_some() ==> !self.raw_lanes().dom().contains(actor),
    {
        let sample = self.memberships();
        let enrolled = sample.enrolled();
        assert(sample.ledger().dom().contains(key));
        let actor = choose|actor: nat| #[trigger] enrolled.dom().contains(actor) && enrolled[actor] == key;
        assert(sample.members.dom().contains(actor) == sample.live_record(actor).is_some());
        reveal(CohortCensus::members_lane_free);
        actor
    }

    /// A completed Remove or Drain still occupies an enrolled actor's second position
    /// whenever the sampled bitmap contains that exact occupation.
    pub(in crate::pool::banked_lifo) proof fn project_completed(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
        capacity: u32, available: u32, root: CohortRoots::messages, right: ReleaseRight,
    ) -> (actor: nat)
        requires
            self.at(source, head, capacity, available, root),
            source.completed.is_some(), *source.completed.unwrap() == right, right.value().is_some(),
        ensures
            self.memberships().ledger().get(right.key()) == right.value(),
            self.memberships().enrolled().get(actor) == Some(right.key()),
            actor < capacity && !self.parked().dom().contains(actor),
            self.second_position(actor) == if Revision::of(self.records()).has_occupation(right.value().unwrap().occupation()) {
                Some(right.value().unwrap().occupation())
            } else { None },
            self.second_position(actor).is_some() ==> !self.raw_lanes().dom().contains(actor),
    {
        self.project_counted(capacity, right.key())
    }

    /// A running holder's counted position exists exactly while its record occupation is live.
    pub(in crate::pool::banked_lifo) proof fn project_held_member(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
        capacity: u32, available: u32, root: CohortRoots::messages,
    )
        requires self.at(source, head, capacity, available, root), source.holder.is_some(),
        ensures ({
            let holder = source.holder.unwrap();
            let actor = holder.actor().key();
            &&& actor < capacity && !self.parked().dom().contains(actor)
            &&& self.memberships().members().dom().contains(actor)
                == Revision::of(self.records()).has_occupation(holder.occupation())
            &&& !self.raw_lanes().dom().contains(actor)
            &&& self.second_position(actor) == if Revision::of(self.records()).has_occupation(holder.occupation())
                { Some(holder.occupation()) } else { None }
        }),
    {
        let holder = source.holder.unwrap();
        let actor = holder.actor().key();
        reveal(CohortCensus::holder_lane_free);
        self.memberships().held_scope(holder, self.records(), capacity, self.parked());
    }

    pub(in crate::pool::banked_lifo) proof fn project_second_position(self, capacity: u32, actor: nat)
        requires
            self.memberships().projects(self.records(), capacity, self.parked()),
            self.members_lane_free(),
            self.second_position(actor).is_some(),
        ensures
            self.memberships().enrolled().get(actor) == Some(self.memberships().members()[actor].member),
            actor < capacity && !self.parked().dom().contains(actor),
            Revision::of(self.records()).has_occupation(self.second_position(actor).unwrap()),
            !self.raw_lanes().dom().contains(actor),
    {
        reveal(CohortCensus::members_lane_free);
        self.memberships().project_second_position(self.records(), capacity, self.parked(), actor);
    }
}

} // verus!
