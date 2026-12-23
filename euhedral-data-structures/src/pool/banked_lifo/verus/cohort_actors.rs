// verus: proven
//! Actor ownership for a successful cohort availability change.

use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

use super::super::encoding::Encoding;
use super::active_chain::RootEffect;
use super::backings::{MemberId, MemberKey};
use super::root_records::CohortAction;
use super::slot_actor_custody::HeldActors;
use super::slot_actors::{
    DirectRight, EnrolledActors, HeadActorState, HeadActors, RosterInvariant, RosterState,
    actors_accounted, registered_roster,
};
use super::tagged_actors::{SlotActors, reserved};
use super::{ActorPhase, RawActorRight, SlotActor};
use vstd::tokens::InstanceId;

verus! {

pub(in crate::pool::banked_lifo) tracked struct CohortActorEdit<'a> {
    pub tracked authority: Option<&'a RosterInvariant>,
    pub tracked actor: Option<SlotActor>,
    pub tracked idle: Option<RawActorRight>,
}

impl CohortActorEdit<'_> {
    pub(in crate::pool::banked_lifo) open spec fn namespaces(self) -> ISet<int> {
        if self.authority.is_some() { iset![self.authority.unwrap().namespace()] } else { iset![] }
    }

    pub(in crate::pool::banked_lifo) open spec fn with_actor(self, actor: Option<SlotActor>) -> Self {
        Self { authority: self.authority, actor, idle: self.idle }
    }

    pub(in crate::pool::banked_lifo) open spec fn accepts(
        self, action: CohortAction, catalog: InstanceId, capacity: u32, slot: u32, raw: Option<nat>,
        head_ns: int, backing_ns: int,
    ) -> bool {
        &&& self.authority.is_some() == matches!(action, CohortAction::Push | CohortAction::Admit | CohortAction::Drain)
        &&& self.authority.is_some() ==> {
            let authority = self.authority.unwrap();
            &&& authority.constant() == (catalog, capacity)
            &&& authority.namespace() != head_ns && authority.namespace() != backing_ns
        }
        &&& self.actor.is_some() == (action == CohortAction::Push)
        &&& self.idle.is_some() == (action == CohortAction::Push && raw.is_none())
        &&& self.actor.is_some() ==> {
            let actor = self.actor.unwrap();
            &&& actor.instance_id() == catalog && actor.value() == ActorPhase::Reserved(slot)
            &&& raw.is_some() ==> raw.unwrap() == actor.key()
            &&& self.idle.is_some() ==> reserved(catalog, slot, (actor, self.idle.unwrap()))
        }
    }

    pub(in crate::pool::banked_lifo) proof fn unchanged() -> (tracked edit: Self)
        ensures edit.authority.is_none() && edit.actor.is_none() && edit.idle.is_none(),
    {
        Self { authority: None, actor: None, idle: None }
    }
}

pub(in crate::pool::banked_lifo) tracked struct CohortActorEffect {
    pub tracked member: Option<SlotActors>,
    pub tracked direct: Option<DirectRight>,
    pub tracked drain: Option<HeadActors>,
    pub tracked actor: Option<SlotActor>,
    pub tracked idle: Option<RawActorRight>,
    /// The enrolled-actor map before and after the move.
    pub ghost enrolled: Option<(Map<nat, MemberKey>, Map<nat, MemberKey>)>,
}

impl CohortActorEffect {
    pub(in crate::pool::banked_lifo) proof fn unchanged(tracked edit: CohortActorEdit<'_>) -> (tracked effect: Self)
        ensures effect.direct.is_none() && effect.member.is_none() && effect.drain.is_none() && effect.actor == edit.actor && effect.idle == edit.idle
            && effect.enrolled.is_none(),
    {
        Self { member: None, direct: None, drain: None, actor: edit.actor, idle: edit.idle, enrolled: None }
    }

    pub(in crate::pool::banked_lifo) closed spec fn for_transition(
        self, action: CohortAction, catalog: InstanceId, capacity: u32, root: RootEffect, available: nat,
    ) -> bool {
        self.describes(action, catalog, capacity, root, available)
    }

    pub(in crate::pool::banked_lifo) proof fn project_transition(
        self, action: CohortAction, catalog: InstanceId, capacity: u32, root: RootEffect, available: nat,
    )
        requires self.for_transition(action, catalog, capacity, root, available),
        ensures self.describes(action, catalog, capacity, root, available),
    {}

    pub(in crate::pool::banked_lifo) open spec fn describes(
        self, action: CohortAction, catalog: InstanceId, capacity: u32, root: RootEffect, available: nat,
    ) -> bool {
        &&& self.actor.is_none() && self.idle.is_none()
        &&& self.direct.is_some() == self.member.is_some()
        &&& self.member.is_some() == (action == CohortAction::Admit)
        &&& self.drain.is_some() == (action == CohortAction::Drain)
        &&& (self.member.is_none() && self.drain.is_none()) ==> {
            self.enrolled.is_none() || self.enrolled.unwrap().0 == self.enrolled.unwrap().1
        }
        &&& self.member.is_some() ==> {
            let (actor, idle) = self.member.unwrap();
            &&& self.direct.unwrap().instance_id() == catalog && self.direct.unwrap().element() == actor.key()
            &&& actor.key() < capacity
            &&& actor.instance_id() == catalog && actor.value() == ActorPhase::for_member(root.pop.unwrap().1.key())
            &&& idle.instance_id() == catalog && idle.key() == actor.key() && idle.value().is_none()
            &&& self.enrolled.is_some() && self.enrolled.unwrap().1
                == self.enrolled.unwrap().0.insert(actor.key(), root.pop.unwrap().1.key())
            &&& !self.enrolled.unwrap().0.dom().contains(actor.key())
        }
        &&& self.drain.is_some() ==> {
            let actors = self.drain.unwrap();
            &&& self.enrolled.is_some() && self.enrolled.unwrap().1 == self.enrolled.unwrap().0.union_prefer_right(
                Map::new(actors.dom(), |_id: nat| root.drain.unwrap().1.key()))
            &&& actors.dom().len() == available
            &&& actors.dom().disjoint(self.enrolled.unwrap().0.dom())
            &&& actors_accounted(catalog, capacity, ActorPhase::for_member(root.drain.unwrap().1.key()), actors)
        }
    }
}

pub(in crate::pool::banked_lifo) proof fn move_cohort_actors(
    action: CohortAction, registration: (InstanceId, nat, InstanceId), selector: InstanceId,
    encoding: Encoding, previous: (u32, usize), next: (u32, usize),
    slot: u32, raw: Option<nat>, head_ns: int, backing_ns: int, root: RootEffect,
    tracked actors: HeldActors,
    tracked edit: CohortActorEdit<'_>, tracked returned: Option<RawActorRight>,
    tracked credit: OpenInvariantCredit, tracked enrolled: &mut EnrolledActors,
) -> (tracked moved: (HeldActors, CohortActorEffect))
    requires
        action.allows(encoding, previous, next),
        matches!(action, CohortAction::Admit | CohortAction::Drain) ==> old(enrolled).instance_id() == registration.0,
        edit.accepts(action, registration.0, encoding.capacity(), slot, raw, head_ns, backing_ns),
        actors.0.id() == registration.2 && actors.1.instance_id() == registration.2,
        actors.1.value().is_some(),
        ({
            let held = actors.1.value().unwrap();
            &&& held.0.id() == registration.0 && held.0.capacity() == encoding.capacity()
            &&& registered_roster(held.0, registration.1, selector, held.1, held.2)
            &&& held.1.dom().len() == previous.0
        }),
        action == CohortAction::Admit ==> root.pop.is_some()
            && root.pop.unwrap().1.key().pending == root.pop.unwrap().0.instance()
            && root.pop.unwrap().1.key().member == MemberId::Pop(root.pop.unwrap().0.id()),
        action == CohortAction::Drain ==> root.drain.is_some()
            && root.drain.unwrap().1.key().pending == root.drain.unwrap().0.instance()
            && root.drain.unwrap().1.key().member == MemberId::Drain,
        returned.is_some() == raw.is_some(),
        returned.is_some() ==> {
            let right = returned.unwrap();
            &&& right.instance_id() == registration.0 && right.key() == raw.unwrap()
            &&& right.value().is_none()
        },
    ensures
        moved.0.0 == actors.0 && moved.0.1.instance_id() == registration.2,
        moved.0.1.value().is_some(),
        ({
            let held = moved.0.1.value().unwrap();
            &&& held.0.id() == registration.0 && held.0.capacity() == encoding.capacity()
            &&& registered_roster(held.0, registration.1, selector, held.1, held.2)
            &&& held.1.dom().len() == next.0
        }),
        moved.1.for_transition(action, registration.0, encoding.capacity(), root, previous.0 as nat),
        final(enrolled).instance_id() == old(enrolled).instance_id(),
        moved.1.enrolled.is_some() ==> moved.1.enrolled == Some((old(enrolled).value(), final(enrolled).value())),
        moved.1.enrolled.is_none() ==> final(enrolled).value() == old(enrolled).value(),
    opens_invariants edit.namespaces()
{
    if edit.authority.is_some() {
        let tracked authority = edit.authority.tracked_unwrap();
        let tracked incoming = if action == CohortAction::Push {
            let tracked actor = edit.actor.tracked_unwrap();
            let tracked idle = if returned.is_some() { returned.tracked_unwrap() }
                else { edit.idle.tracked_unwrap() };
            Some((actor, idle))
        } else { None };
        let tracked (storage, mut roster) = actors;
        let tracked held = storage.take(roster.value().unwrap(), &mut roster);
        let tracked applied;
        open_atomic_invariant_in_proof!(credit => authority.inner() => ledger => {
            applied = apply_cohort_actors(action, registration.1, selector, slot, root, held, &mut ledger, incoming, enrolled);
        });
        let tracked (now, effects) = applied;
        storage.put(now, &mut roster, now);
        ((storage, roster), effects)
    } else {
        (actors, CohortActorEffect::unchanged(edit))
    }
}

pub(in crate::pool::banked_lifo) proof fn apply_cohort_actors(
    action: CohortAction, ordinal: nat, selector: InstanceId, published_slot: u32, root: RootEffect,
    tracked actors: HeadActorState, tracked ledger: &mut RosterState, tracked incoming: Option<SlotActors>,
    tracked enrolled: &mut EnrolledActors,
) -> (tracked applied: (HeadActorState, CohortActorEffect))
    requires
        matches!(action, CohortAction::Push | CohortAction::Admit | CohortAction::Drain),
        matches!(action, CohortAction::Admit | CohortAction::Drain) ==> old(enrolled).instance_id() == actors.0.id(),
        old(ledger).0.id() == actors.0.id() && old(ledger).1.instance_id() == actors.0.id(),
        registered_roster(actors.0, ordinal, selector, actors.1, actors.2),
        incoming.is_some() == (action == CohortAction::Push),
        incoming.is_some() ==> reserved(actors.0.id(), published_slot, incoming.unwrap()),
        action == CohortAction::Admit ==> root.pop.is_some() && !actors.1.dom().is_empty()
            && root.pop.unwrap().1.key().pending == root.pop.unwrap().0.instance()
            && root.pop.unwrap().1.key().member == MemberId::Pop(root.pop.unwrap().0.id()),
        action == CohortAction::Drain ==> root.drain.is_some() && !actors.1.dom().is_empty()
            && root.drain.unwrap().1.key().pending == root.drain.unwrap().0.instance()
            && root.drain.unwrap().1.key().member == MemberId::Drain,
    ensures
        final(ledger).0 == old(ledger).0 && final(ledger).1.instance_id() == old(ledger).1.instance_id(),
        applied.0.0 == actors.0, final(enrolled).instance_id() == old(enrolled).instance_id(),
        applied.1.enrolled == Some((old(enrolled).value(), final(enrolled).value())),
        registered_roster(applied.0.0, ordinal, selector, applied.0.1, applied.0.2),
        applied.1.describes(action, actors.0.id(), actors.0.capacity(), root, actors.1.dom().len()),
        match action {
            CohortAction::Push => applied.0.1.dom().len() == actors.1.dom().len() + 1,
            CohortAction::Admit => applied.0.1.dom().len() + 1 == actors.1.dom().len(),
            CohortAction::Drain => applied.0.1.dom().is_empty(),
            _ => false,
        },
{
    let tracked (catalog, mut parked, ticket) = actors;
    match action {
        CohortAction::Push => {
            let tracked (actor, idle) = incoming.tracked_unwrap();
            let tracked right = catalog.park_actor(ordinal, selector, published_slot, actor, idle, &mut parked, ticket, &mut ledger.1);
            ((catalog, parked, right), CohortActorEffect { member: None, direct: None, drain: None, actor: None, idle: None,
                enrolled: Some((enrolled.value(), enrolled.value())) })
        },
        CohortAction::Admit => {
            let member = root.pop.unwrap().1.key();
            let ghost before = enrolled.value();
            let tracked (actor, idle, right, direct) = catalog.grant_actor(ordinal, selector, member, &mut parked, ticket, &mut ledger.1, enrolled);
            ((catalog, parked, right), CohortActorEffect { member: Some((actor, idle)), direct: Some(direct), drain: None, actor: None, idle: None,
                enrolled: Some((before, enrolled.value())) })
        },
        CohortAction::Drain => {
            let member = root.drain.unwrap().1.key();
            let ghost before = enrolled.value();
            let tracked (batch, right) = catalog.grant_drain(ordinal, selector, member, parked, ticket, &mut ledger.1, enrolled);
            ((catalog, Map::tracked_empty(), right), CohortActorEffect { member: None, direct: None, drain: Some(batch), actor: None, idle: None,
                enrolled: Some((before, enrolled.value())) })
        },
        _ => proof_from_false(),
    }
}

} // verus!
