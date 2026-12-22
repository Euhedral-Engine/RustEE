// verus: proven
//! Actor ownership for a successful cohort availability change.

use vstd::prelude::*;

use super::active_chain::RootEffect;
use super::backings::MemberId;
use super::root_records::CohortAction;
use super::slot_actors::{
    HeadActorState, HeadActors, RosterInvariant, RosterState, actors_accounted, registered_roster,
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
    pub tracked drain: Option<HeadActors>,
    pub tracked actor: Option<SlotActor>,
    pub tracked idle: Option<RawActorRight>,
}

impl CohortActorEffect {
    pub(in crate::pool::banked_lifo) proof fn unchanged(tracked edit: CohortActorEdit<'_>) -> (tracked effect: Self)
        ensures effect.member.is_none() && effect.drain.is_none() && effect.actor == edit.actor && effect.idle == edit.idle,
    {
        Self { member: None, drain: None, actor: edit.actor, idle: edit.idle }
    }

    pub(in crate::pool::banked_lifo) open spec fn describes(
        self, action: CohortAction, catalog: InstanceId, capacity: u32, root: RootEffect, available: nat,
    ) -> bool {
        &&& self.actor.is_none() && self.idle.is_none()
        &&& self.member.is_some() == (action == CohortAction::Admit)
        &&& self.drain.is_some() == (action == CohortAction::Drain)
        &&& self.member.is_some() ==> {
            let pop = root.pop.unwrap().0;
            let (actor, idle) = self.member.unwrap();
            &&& actor.instance_id() == catalog && actor.value() == ActorPhase::Admitted(pop.instance(), MemberId::Pop(pop.id()))
            &&& idle.instance_id() == catalog && idle.key() == actor.key() && idle.value().is_none()
        }
        &&& self.drain.is_some() ==> {
            let actors = self.drain.unwrap();
            &&& actors.dom().len() == available
            &&& actors_accounted(catalog, capacity, ActorPhase::Admitted(root.drain.unwrap().0.instance(), MemberId::Drain), actors)
        }
    }
}

pub(in crate::pool::banked_lifo) proof fn apply_cohort_actors(
    action: CohortAction, ordinal: nat, selector: InstanceId, published_slot: u32, root: RootEffect,
    tracked actors: HeadActorState, tracked ledger: &mut RosterState, tracked incoming: Option<SlotActors>,
) -> (tracked applied: (HeadActorState, CohortActorEffect))
    requires
        matches!(action, CohortAction::Push | CohortAction::Admit | CohortAction::Drain),
        old(ledger).0.id() == actors.0.id() && old(ledger).1.instance_id() == actors.0.id(),
        registered_roster(actors.0, ordinal, selector, actors.1, actors.2),
        incoming.is_some() == (action == CohortAction::Push),
        incoming.is_some() ==> reserved(actors.0.id(), published_slot, incoming.unwrap()),
        action == CohortAction::Admit ==> root.pop.is_some() && !actors.1.dom().is_empty(),
        action == CohortAction::Drain ==> root.drain.is_some(),
    ensures
        final(ledger).0 == old(ledger).0 && final(ledger).1.instance_id() == old(ledger).1.instance_id(),
        applied.0.0 == actors.0,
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
            ((catalog, parked, right), CohortActorEffect { member: None, drain: None, actor: None, idle: None })
        },
        CohortAction::Admit => {
            let pop = root.pop.unwrap().0;
            let tracked (actor, idle, right) = catalog.grant_actor(ordinal, selector, pop.instance(), MemberId::Pop(pop.id()), &mut parked, ticket, &mut ledger.1);
            ((catalog, parked, right), CohortActorEffect { member: Some((actor, idle)), drain: None, actor: None, idle: None })
        },
        CohortAction::Drain => {
            let drain = root.drain.unwrap().0;
            let tracked (batch, right) = catalog.grant_drain(ordinal, selector, drain.instance(), parked, ticket, &mut ledger.1);
            ((catalog, Map::tracked_empty(), right), CohortActorEffect { member: None, drain: Some(batch), actor: None, idle: None })
        },
        _ => proof_from_false(),
    }
}

} // verus!
