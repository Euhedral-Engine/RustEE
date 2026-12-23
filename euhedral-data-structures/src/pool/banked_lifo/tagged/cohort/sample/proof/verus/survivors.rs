// verus: proven
//! Positions for references surviving a predecessor payment.

use crate::pool::banked_lifo::trusted::debt_calls::DebtKey;
use crate::pool::banked_lifo::trusted::id_model::OccupationId;
use crate::pool::banked_lifo::trusted::root_records::RootDependency;
use crate::pool::banked_lifo::trusted::slot_actors::{
    ParkedActors, RawLane, RawLaneCensus, SlotActorCatalog,
};
use crate::pool::banked_lifo::trusted::{ActorPhase, CohortRoots, RawActorRight, SlotActor};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::census::{CensusSource, CohortCensus};
use super::predecessors::PredecessorCensus;

verus! {

pub(in crate::pool::banked_lifo) ghost struct MemberPosition {
    pub debt: DebtKey,
    pub actor: nat,
    pub occupation: OccupationId,
}

impl MemberPosition {
    pub(in crate::pool::banked_lifo) open spec fn position(self) -> (nat, nat) {
        (self.actor, 1nat)
    }
}

pub(in crate::pool::banked_lifo) tracked struct MemberSurvivor<'a> {
    tracked actor: &'a SlotActor,
    tracked idle: &'a RawActorRight,
    tracked dependency: RootDependency<'a>,
    ghost debt: DebtKey,
    ghost view: ThreadView,
}

impl<'a> MemberSurvivor<'a> {
    pub(in crate::pool::banked_lifo) closed spec fn actor(self) -> SlotActor { *self.actor }

    pub(in crate::pool::banked_lifo) closed spec fn idle(self) -> RawActorRight { *self.idle }

    pub(in crate::pool::banked_lifo) closed spec fn dependency(self) -> RootDependency<'a> { self.dependency }

    pub(in crate::pool::banked_lifo) closed spec fn debt(self) -> DebtKey { self.debt }

    pub(in crate::pool::banked_lifo) closed spec fn view(self) -> ThreadView { self.view }

    pub(in crate::pool::banked_lifo) closed spec fn registered(
        self, records: InstanceId, backing: InstanceId, catalog: InstanceId,
    ) -> bool {
        let dependency = self.dependency();
        let actor = self.actor();
        let idle = self.idle();
        &&& dependency.member.is_some() && dependency.for_backing(backing)
        &&& dependency.count.backing_id() == backing && dependency.count.slot_catalog().0 == catalog
        &&& dependency.acquired(records, dependency.count.key().index, self.view())
        &&& dependency.snapshot().unwrap().ordinary()
        &&& actor.instance_id() == catalog && idle.instance_id() == catalog
        &&& idle.key() == actor.key() && idle.value().is_none()
        &&& actor.value() == ActorPhase::Admitted(
            dependency.member.unwrap().key().pending, dependency.member.unwrap().key().member)
    }

    pub(in crate::pool::banked_lifo) proof fn borrow(
        tracked actor: &'a SlotActor, tracked idle: &'a RawActorRight,
        tracked dependency: RootDependency<'a>, debt: DebtKey, view: ThreadView,
    ) -> (tracked authority: Self)
        requires
            dependency.member.is_some(), dependency.for_backing(dependency.count.backing_id()),
            dependency.count.slot_catalog().0 == actor.instance_id(),
            dependency.acquired(dependency.count.key().registry, dependency.count.key().index, view),
            dependency.snapshot().unwrap().ordinary(),
            idle.instance_id() == actor.instance_id() && idle.key() == actor.key() && idle.value().is_none(),
            actor.value() == ActorPhase::Admitted(
                dependency.member.unwrap().key().pending, dependency.member.unwrap().key().member),
        ensures
            authority.actor() == *actor, authority.idle() == *idle,
            authority.dependency() == dependency, authority.debt() == debt, authority.view() == view,
            authority.registered(dependency.count.key().registry, dependency.count.backing_id(), actor.instance_id()),
    {
        Self { actor, idle, dependency, debt, view }
    }

    pub(in crate::pool::banked_lifo) open spec fn position(self, snapshot: PredecessorCensus) -> Option<MemberPosition> {
        let remainder = snapshot.live_remainder(self.debt());
        let member = self.dependency().snapshot();
        if remainder.is_some() && member.is_some()
            && remainder.unwrap().0 == (member.unwrap().publication.instance_id(), member.unwrap().birth)
            && remainder.unwrap().1 == member.unwrap().publication.value()
        {
            Some(MemberPosition { debt: self.debt(), actor: self.actor().key(),
                occupation: remainder.unwrap().1.binding.occupation })
        } else {
            None
        }
    }

    pub(super) proof fn project(
        tracked &self, snapshot: PredecessorCensus, records: InstanceId, backing: InstanceId,
        tracked catalog: &SlotActorCatalog, tracked parked: &ParkedActors, tracked raw: &RawLaneCensus,
    ) -> (position: Option<MemberPosition>)
        requires
            self.registered(records, backing, catalog.id()),
            parked.instance_id() == catalog.id(), raw.instance_id() == catalog.id(),
        ensures
            position == self.position(snapshot),
            position.is_some() ==> {
                let actor = position.unwrap().actor;
                &&& actor < catalog.capacity() && !parked.value().dom().contains(actor)
                &&& !raw.value().dom().contains(actor)
            },
    {
        let position = self.position(snapshot);
        if position.is_some() {
            catalog.payer_unparked(self.actor().key(), self.actor().value(), self.actor, parked);
            catalog.observed_raw_lane(self.actor().key(), None, self.idle, raw);
        }
        position
    }
}

impl CohortCensus {
    pub(in crate::pool::banked_lifo) open spec fn raw_remainder_position(
        self, key: DebtKey, actor: nat,
    ) -> Option<((nat, nat), OccupationId)> {
        let remainder = self.predecessors().live_remainder(key);
        if remainder.is_some() {
            let (origin, publication) = remainder.unwrap();
            let occupation = publication.binding.occupation;
            if self.raw_lanes().get(actor) == Some(RawLane { origin, occupation }) {
                Some(((actor, 1nat), occupation))
            } else { None }
        } else { None }
    }

    pub(in crate::pool::banked_lifo) proof fn project_member_remainder(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
        capacity: u32, available: u32, root: CohortRoots::messages,
    )
        requires self.at(source, head, capacity, available, root),
        ensures self.member_remainder_position().is_some() ==> {
            let member = self.member_remainder_position().unwrap();
            &&& Some(member.occupation) == self.predecessors().occupation(member.debt)
            &&& member.actor < capacity && !self.parked().dom().contains(member.actor)
            &&& !self.raw_lanes().dom().contains(member.actor)
        },
    {
        let predecessors = self.predecessors();
        predecessors.project(root, self.records(), source.debts.constant());
        self.project_member_authority(source.survivor, capacity);
        if self.member_remainder_position().is_some() {
            let member = self.member_remainder_position().unwrap();
            assert(predecessors.ledger().discharged.dom().contains(member.debt));
        }
    }

    pub(in crate::pool::banked_lifo) proof fn member_second_position_excludes_raw(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
        capacity: u32, available: u32, root: CohortRoots::messages, key: DebtKey,
    )
        requires self.at(source, head, capacity, available, root),
        ensures self.member_remainder_position().is_some() ==>
            self.raw_remainder_position(key, self.member_remainder_position().unwrap().actor).is_none(),
    {
        self.project_member_authority(source.survivor, capacity);
        if self.member_remainder_position().is_some() {
            let member = self.member_remainder_position().unwrap();
            assert(!self.raw_lanes().dom().contains(member.actor));
        }
    }

    /// Two records can share a raw charge only if they name the same bitmap occupation.
    pub(in crate::pool::banked_lifo) proof fn same_raw_remainder_position(
        self, first: DebtKey, second: DebtKey, actor: nat,
    )
        requires self.raw_remainder_position(first, actor).is_some(), self.raw_remainder_position(second, actor).is_some(),
        ensures self.raw_remainder_position(first, actor) == self.raw_remainder_position(second, actor),
    {}

    pub(in crate::pool::banked_lifo) proof fn project_raw_remainder(
        self, source: CensusSource<'_>, head: (InstanceId, nat, InstanceId),
        capacity: u32, available: u32, root: CohortRoots::messages, key: DebtKey, actor: nat,
    )
        requires self.at(source, head, capacity, available, root),
        ensures self.raw_remainder_position(key, actor).is_some() ==> {
            let position = self.raw_remainder_position(key, actor).unwrap();
            &&& position.0 == (actor, 1nat)
            &&& actor < capacity && !self.parked().dom().contains(actor)
            &&& Some(position.1) == self.predecessors().occupation(key)
            &&& self.raw_lanes()[actor].occupation == position.1
        },
    {
        let predecessors = self.predecessors();
        predecessors.project(root, self.records(), source.debts.constant());
        if self.raw_remainder_position(key, actor).is_some() {
            assert(self.raw_lanes().dom().contains(actor));
            assert(predecessors.ledger().discharged.dom().contains(key));
        }
    }
}

} // verus!
