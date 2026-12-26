// verus: proven
//! Actor custody for a tagged head's physical edit.

use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::chain::ChainEdit;
use super::slot_actors::{
    HeadActorState, HeadActors, RosterAccess, RosterInvariant, RosterState, actors_accounted,
    registered_roster,
};
use super::{ActorPhase, RawActorRight, SlotActor};

verus! {

pub(in crate::pool::banked_lifo) type SlotActors = (SlotActor, RawActorRight);

pub(in crate::pool::banked_lifo) tracked struct TaggedActorEdit<'a> {
    pub tracked authority: Option<&'a RosterInvariant>,
    pub tracked incoming: Option<SlotActors>,
    pub tracked access: Option<RosterAccess>,
}

pub(in crate::pool::banked_lifo) tracked struct TaggedActorEffect {
    pub tracked single: Option<SlotActors>,
    pub tracked batch: Option<HeadActors>,
    pub tracked access: Option<RosterAccess>,
}

pub(in crate::pool::banked_lifo) open spec fn reserved(
    catalog: InstanceId, slot: u32, actors: SlotActors,
) -> bool {
    &&& actors.0.instance_id() == catalog && actors.0.value() == ActorPhase::Reserved(slot)
    &&& actors.1.instance_id() == catalog && actors.1.key() == actors.0.key() && actors.1.value().is_none()
}

pub(in crate::pool::banked_lifo) open spec fn returning(catalog: InstanceId, slot: u32, actors: SlotActors) -> bool {
    &&& actors.0.instance_id() == catalog && actors.0.value() == ActorPhase::Returning(slot)
    &&& actors.1.instance_id() == catalog && actors.1.key() == actors.0.key() && actors.1.value().is_none()
}

impl TaggedActorEdit<'_> {
    pub(in crate::pool::banked_lifo) open spec fn accepts(
        self, edit: ChainEdit, catalog: InstanceId, capacity: u32, namespace: int, next: u32,
    ) -> bool {
        &&& self.authority.is_some() == !matches!(edit, ChainEdit::Preserve)
        &&& self.access.is_some() == !matches!(edit, ChainEdit::Preserve)
        &&& self.access.is_some() ==> self.access.unwrap().valid() && self.access.unwrap().id() == catalog
        &&& self.authority.is_some() ==> {
            let authority = self.authority.unwrap();
            &&& authority.constant() == (catalog, capacity)
            &&& authority.namespace() != namespace
        }
        &&& self.incoming.is_some() == matches!(edit, ChainEdit::Push(_))
        &&& self.incoming.is_some() ==> reserved(catalog, next, self.incoming.unwrap())
    }

    pub(in crate::pool::banked_lifo) open spec fn namespaces(self) -> ISet<int> {
        if self.authority.is_some() { iset![self.authority.unwrap().namespace()] } else { iset![] }
    }

    pub(in crate::pool::banked_lifo) proof fn unchanged() -> (tracked edit: Self)
        ensures edit.authority.is_none() && edit.incoming.is_none() && edit.access.is_none(),
    {
        Self { authority: None, incoming: None, access: None }
    }
}

impl TaggedActorEffect {
    pub(in crate::pool::banked_lifo) open spec fn describes(
        self, edit: ChainEdit, catalog: InstanceId, capacity: u32, ordinal: nat, selector: InstanceId, revision: nat,
        current: u32, previous_len: nat, prior_access: Option<RosterAccess>,
    ) -> bool {
        &&& self.access.is_some() == prior_access.is_some()
        &&& match edit {
            ChainEdit::Preserve => self.single.is_none() && self.batch.is_none() && self.access == prior_access,
            ChainEdit::Push(_) => {
                let prior = prior_access.unwrap();
                &&& self.single.is_none() && self.batch.is_none()
                &&& prior.advanced(self.access.unwrap(), ordinal, prior.count(ordinal) + 1)
            },
            ChainEdit::Pop(_, _) => {
                let actor = self.single.unwrap();
                let prior = prior_access.unwrap();
                &&& self.single.is_some() && self.batch.is_none()
                &&& returning(catalog, current, actor)
                &&& prior.private() ==> prior.count(ordinal) > 0
                &&& prior.advanced(self.access.unwrap(), ordinal, (prior.count(ordinal) - 1) as nat)
            },
            ChainEdit::Detach => {
                let actors = self.batch.unwrap();
                let prior = prior_access.unwrap();
                &&& self.single.is_none() && self.batch.is_some() && actors.dom().len() == previous_len
                &&& actors_accounted(catalog, capacity, ActorPhase::Detached(ordinal, selector, revision), actors)
                &&& prior.private() ==> prior.count(ordinal) == previous_len
                &&& prior.advanced(self.access.unwrap(), ordinal, 0nat)
            },
        }
    }

    pub(in crate::pool::banked_lifo) proof fn lost(tracked input: TaggedActorEdit<'_>) -> (tracked effect: Self)
        ensures effect.single == input.incoming && effect.batch.is_none() && effect.access == input.access,
    {
        Self { single: input.incoming, batch: None, access: input.access }
    }
}

pub(in crate::pool::banked_lifo) proof fn apply_tagged_actors(
    edit: ChainEdit, ordinal: nat, selector: InstanceId, revision: nat, current: u32, next: u32,
    tracked actors: HeadActorState, tracked ledger: &mut RosterState, tracked incoming: Option<SlotActors>,
    tracked access: RosterAccess,
) -> (tracked applied: (HeadActorState, TaggedActorEffect))
    requires
        !matches!(edit, ChainEdit::Preserve),
        old(ledger).0.id() == actors.0.id() && old(ledger).1.instance_id() == actors.0.id(),
        access.valid() && access.id() == actors.0.id(),
        registered_roster(actors.0, ordinal, selector, actors.1, actors.2),
        incoming.is_some() == matches!(edit, ChainEdit::Push(_)),
        incoming.is_some() ==> reserved(actors.0.id(), next, incoming.unwrap()),
        matches!(edit, ChainEdit::Pop(_, _)) ==> current < actors.0.capacity() && !actors.1.dom().is_empty(),
    ensures
        final(ledger).0 == old(ledger).0 && final(ledger).1.instance_id() == old(ledger).1.instance_id(),
        applied.0.0 == actors.0,
        registered_roster(applied.0.0, ordinal, selector, applied.0.1, applied.0.2),
        applied.1.describes(edit, actors.0.id(), actors.0.capacity(), ordinal, selector, revision, current, actors.1.dom().len(), Some(access)),
        match edit {
            ChainEdit::Preserve => false,
            ChainEdit::Push(_) => applied.0.1.dom().len() == actors.1.dom().len() + 1,
            ChainEdit::Pop(_, _) => applied.0.1.dom().len() + 1 == actors.1.dom().len(),
            ChainEdit::Detach => applied.0.1.dom().is_empty(),
        },
{
    let tracked (catalog, mut parked, ticket) = actors;
    let tracked mut access = access;
    match edit {
        ChainEdit::Preserve => proof_from_false(),
        ChainEdit::Push(_) => {
            let tracked (actor, idle) = incoming.tracked_unwrap();
            let tracked right = catalog.park_actor(ordinal, selector, next, actor, idle, &mut parked, ticket, &mut ledger.1, &mut access);
            ((catalog, parked, right), TaggedActorEffect { single: None, batch: None, access: Some(access) })
        },
        ChainEdit::Pop(_, _) => {
            let tracked (actor, idle, right) = catalog.return_available_actor(ordinal, selector, current, &mut parked, ticket, &mut ledger.1, &mut access);
            ((catalog, parked, right), TaggedActorEffect { single: Some((actor, idle)), batch: None, access: Some(access) })
        },
        ChainEdit::Detach => {
            let phase = ActorPhase::Detached(ordinal, selector, revision);
            let tracked (batch, right) = catalog.withdraw_batch(ordinal, selector, phase, parked, ticket, &mut ledger.1, &mut access);
            ((catalog, Map::tracked_empty(), right), TaggedActorEffect { single: None, batch: Some(batch), access: Some(access) })
        },
    }
}

} // verus!
