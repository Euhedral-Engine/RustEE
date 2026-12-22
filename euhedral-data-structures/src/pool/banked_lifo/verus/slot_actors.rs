// verus: proven
//! Affine actor permits for bounded pool operations.

use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::UniqueKeyValueToken;

use super::backings::MemberId;

euhedral_weak_memory::objective_tokens!(slot_actors {
    Instance,
    actors,
    raw_rights
});

verus! {

pub ghost enum ActorPhase {
    Outside(u32),
    Reserved(u32),
    Available(InstanceId),
    Admitted(InstanceId, MemberId),
    Returning(u32),
}

impl ActorPhase {
    pub open spec fn can_pin(self) -> bool {
        matches!(self, Self::Reserved(_) | Self::Admitted(_, _))
    }

    pub open spec fn can_hold_pin(self) -> bool {
        self.can_pin() || matches!(self, Self::Returning(_))
    }

    pub open spec fn in_range(self, capacity: u32) -> bool {
        match self {
            Self::Outside(slot) | Self::Reserved(slot) | Self::Returning(slot) => slot < capacity,
            Self::Available(_) | Self::Admitted(_, _) => true,
        }
    }
}

} // verus!

tokenized_state_machine! {
    slot_actors {
        fields {
            #[sharding(constant)]
            pub capacity: u32,
            #[sharding(map)]
            pub actors: Map<nat, ActorPhase>,
            #[sharding(map)]
            pub raw_rights: Map<nat, Option<(InstanceId, nat)>>,
        }

        #[invariant]
        pub fn bounded(&self) -> bool {
            &&& self.actors.dom() == Set::<nat>::range(0, self.capacity as nat)
            &&& forall|actor: nat| #[trigger] self.actors.dom().contains(actor) ==>
                self.actors[actor].in_range(self.capacity)
        }

        #[invariant]
        pub fn active_pin_roles(&self) -> bool {
            &&& self.raw_rights.dom() == self.actors.dom()
            &&& forall|actor: nat| #[trigger] self.raw_rights.dom().contains(actor) ==>
                self.raw_rights[actor].is_some() ==> self.actors[actor].can_hold_pin()
        }

        init! {
            new(capacity: u32) {
                init capacity = capacity;
                init actors = Map::new(Set::<nat>::range(0, capacity as nat), |actor: nat| ActorPhase::Outside(actor as u32));
                init raw_rights = Map::new(Set::<nat>::range(0, capacity as nat), |actor: nat| None);
            }
        }

        transition! {
            reserve(actor: nat, slot: u32) {
                remove actors -= [actor => ActorPhase::Outside(slot)];
                add actors += [actor => ActorPhase::Reserved(slot)];
            }
        }

        transition! {
            publish(actor: nat, slot: u32, head: InstanceId) {
                have raw_rights >= [actor => None];
                remove actors -= [actor => ActorPhase::Reserved(slot)];
                add actors += [actor => ActorPhase::Available(head)];
            }
        }

        transition! {
            cancel(actor: nat, slot: u32) {
                have raw_rights >= [actor => None];
                remove actors -= [actor => ActorPhase::Reserved(slot)];
                add actors += [actor => ActorPhase::Outside(slot)];
            }
        }

        transition! {
            grant_pop(actor: nat, head: InstanceId, pending: InstanceId, member: MemberId) {
                remove actors -= [actor => ActorPhase::Available(head)];
                add actors += [actor => ActorPhase::Admitted(pending, member)];
            }
        }

        transition! {
            remove_ready(actor: nat, head: InstanceId, slot: u32) {
                require(slot < pre.capacity);
                remove actors -= [actor => ActorPhase::Available(head)];
                add actors += [actor => ActorPhase::Returning(slot)];
            }
        }

        transition! {
            checkout(actor: nat, pending: InstanceId, member: MemberId, slot: u32) {
                require(slot < pre.capacity);
                remove actors -= [actor => ActorPhase::Admitted(pending, member)];
                add actors += [actor => ActorPhase::Returning(slot)];
            }
        }

        transition! {
            recycle(actor: nat, slot: u32) {
                have raw_rights >= [actor => None];
                remove actors -= [actor => ActorPhase::Returning(slot)];
                add actors += [actor => ActorPhase::Outside(slot)];
            }
        }

        transition! {
            start_raw_pin(actor: nat, phase: ActorPhase, record: InstanceId, birth: nat) {
                have actors >= [actor => phase];
                require(phase.can_pin());
                remove raw_rights -= [actor => None];
                add raw_rights += [actor => Some((record, birth))];
            }
        }

        transition! {
            finish_raw_pin(actor: nat, record: InstanceId, birth: nat) {
                remove raw_rights -= [actor => Some((record, birth))];
                add raw_rights += [actor => None];
            }
        }

        #[inductive(start_raw_pin)]
        fn start_raw_pin_inductive(pre: Self, post: Self, actor: nat, phase: ActorPhase, record: InstanceId, birth: nat) {
            assert(post.raw_rights.dom() =~= pre.raw_rights.dom());
        }

        #[inductive(finish_raw_pin)]
        fn finish_raw_pin_inductive(pre: Self, post: Self, actor: nat, record: InstanceId, birth: nat) {
            assert(post.raw_rights.dom() =~= pre.raw_rights.dom());
        }

        property! {
            actor_in_range(actor: nat, phase: ActorPhase) {
                have actors >= [actor => phase];
                assert(actor < pre.capacity && phase.in_range(pre.capacity));
            }
        }

        #[inductive(new)]
        fn new_inductive(post: Self, capacity: u32) {}

        #[inductive(reserve)]
        fn reserve_inductive(pre: Self, post: Self, actor: nat, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(publish)]
        fn publish_inductive(pre: Self, post: Self, actor: nat, slot: u32, head: InstanceId) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(cancel)]
        fn cancel_inductive(pre: Self, post: Self, actor: nat, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(grant_pop)]
        fn grant_pop_inductive(pre: Self, post: Self, actor: nat, head: InstanceId, pending: InstanceId, member: MemberId) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(remove_ready)]
        fn remove_ready_inductive(pre: Self, post: Self, actor: nat, head: InstanceId, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(checkout)]
        fn checkout_inductive(pre: Self, post: Self, actor: nat, pending: InstanceId, member: MemberId, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(recycle)]
        fn recycle_inductive(pre: Self, post: Self, actor: nat, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }
    }
}

verus! {

pub(in crate::pool) type SlotActor = slot_actors::actors;
pub(in crate::pool) type RawActorRight = slot_actors::raw_rights;
pub(in crate::pool) type SlotActorCatalog = slot_actors::Instance;

pub(in crate::pool::banked_lifo) type HeadActors = Map<nat, (SlotActor, RawActorRight)>;

pub(in crate::pool::banked_lifo) open spec fn actors_held_in(
    catalog: SlotActorCatalog, phase: ActorPhase, actors: HeadActors,
) -> bool {
    forall|id: nat| #[trigger] actors.dom().contains(id) ==> {
        let (actor, raw) = actors[id];
        &&& id < catalog.capacity()
        &&& actor.key() == id && actor.instance_id() == catalog.id() && actor.value() == phase
        &&& raw.key() == id && raw.instance_id() == catalog.id() && raw.value().is_none()
    }
}

pub(in crate::pool::banked_lifo) open spec fn available_actors(
    catalog: SlotActorCatalog, head: InstanceId, parked: HeadActors,
) -> bool {
    actors_held_in(catalog, ActorPhase::Available(head), parked)
}

impl slot_actors::Instance {
    pub(in crate::pool::banked_lifo) proof fn park_initial_actors(
        tracked &self, head: InstanceId, tracked mut actors: Map<nat, SlotActor>,
        tracked mut rights: Map<nat, RawActorRight>,
    ) -> (tracked parked: HeadActors)
        requires
            actors.dom() == rights.dom(),
            forall|id: nat| #[trigger] actors.dom().contains(id) ==> {
                let actor = actors[id];
                let idle = rights[id];
                &&& id < self.capacity()
                &&& actor.key() == id && actor.instance_id() == self.id()
                &&& actor.value() == ActorPhase::Outside(id as u32)
                &&& idle.key() == id && idle.instance_id() == self.id() && idle.value().is_none()
            },
        ensures
            available_actors(*self, head, parked),
            parked.dom() == actors.dom(),
            forall|id: nat| #[trigger] actors.dom().contains(id) ==> parked[id].1 == rights[id],
        decreases actors.dom().len(),
    {
        if actors.dom().is_empty() {
            return Map::tracked_empty();
        }
        let id = actors.dom().choose();
        let ghost initial = (actors, rights);
        let tracked actor = actors.tracked_remove(id);
        let tracked idle = rights.tracked_remove(id);
        assert forall|other: nat| #[trigger] actors.dom().contains(other) implies {
            &&& initial.0.dom().contains(other)
            &&& actors[other] == initial.0[other]
            &&& rights[other] == initial.1[other]
        } by {}
        let tracked mut parked = self.park_initial_actors(head, actors, rights);
        let tracked reserved = self.reserve(id, id as u32, actor);
        self.park_actor(head, id as u32, reserved, idle, &mut parked);
        assert(parked.dom() =~= initial.0.dom());
        parked
    }

    pub(in crate::pool::banked_lifo) proof fn park_actor(
        tracked &self, head: InstanceId, slot: u32, tracked mut actor: SlotActor,
        tracked idle: RawActorRight, tracked parked: &mut HeadActors,
    )
        requires
            available_actors(*self, head, *old(parked)),
            actor.instance_id() == self.id(), actor.value() == ActorPhase::Reserved(slot),
            idle.instance_id() == self.id(), idle.key() == actor.key(), idle.value().is_none(),
        ensures
            available_actors(*self, head, *final(parked)),
            final(parked).dom() == old(parked).dom().insert(actor.key()),
            final(parked).dom().len() == old(parked).dom().len() + 1,
            final(parked)[actor.key()].1 == idle,
            final(parked).remove(actor.key()) == *old(parked),
    {
        self.expose(&actor);
        let id = actor.key();
        if parked.dom().contains(id) {
            let tracked earlier = parked.tracked_borrow(id);
            actor.unique(&earlier.0);
        }
        let ghost prior = *parked;
        let tracked published = self.publish(id, slot, head, actor, &idle);
        parked.tracked_insert(id, (published, idle));
        assert forall|index: nat| #[trigger] parked.dom().contains(index) && index != id
            implies parked[index] == prior[index] by {
            assert(prior.dom().contains(index));
        }
        assert(parked.remove(id) =~= prior);
    }

    proof fn take_available(
        tracked &self, head: InstanceId, tracked parked: &mut HeadActors,
    ) -> (tracked actor: (SlotActor, RawActorRight))
        requires available_actors(*self, head, *old(parked)), !old(parked).dom().is_empty(),
        ensures
            available_actors(*self, head, *final(parked)),
            old(parked).dom().contains(actor.0.key()),
            actor == old(parked)[actor.0.key()],
            *final(parked) == old(parked).remove(actor.0.key()),
            final(parked).dom().len() + 1 == old(parked).dom().len(),
            actor.0.instance_id() == self.id(), actor.0.value() == ActorPhase::Available(head),
            actor.1.instance_id() == self.id(), actor.1.key() == actor.0.key(), actor.1.value().is_none(),
    {
        let id = parked.dom().choose();
        let ghost prior = *parked;
        let tracked pair = parked.tracked_remove(id);
        assert forall|other: nat| #[trigger] parked.dom().contains(other)
            implies parked[other] == prior[other] by {
            assert(prior.dom().contains(other));
        }
        pair
    }

    pub(in crate::pool::banked_lifo) proof fn grant_actor(
        tracked &self, head: InstanceId, pending: InstanceId, member: MemberId,
        tracked parked: &mut HeadActors,
    ) -> (tracked result: (SlotActor, RawActorRight))
        requires available_actors(*self, head, *old(parked)), !old(parked).dom().is_empty(),
        ensures
            available_actors(*self, head, *final(parked)),
            old(parked).dom().contains(result.0.key()),
            *final(parked) == old(parked).remove(result.0.key()),
            final(parked).dom().len() + 1 == old(parked).dom().len(),
            result.0.instance_id() == self.id(),
            result.0.value() == ActorPhase::Admitted(pending, member),
            result.1 == old(parked)[result.0.key()].1,
            result.1.instance_id() == self.id(),
            result.1.key() == result.0.key(), result.1.value().is_none(),
    {
        let tracked (actor, idle) = self.take_available(head, parked);
        let tracked granted = self.grant_pop(actor.key(), head, pending, member, actor);
        (granted, idle)
    }

    pub(in crate::pool::banked_lifo) proof fn return_available_actor(
        tracked &self, head: InstanceId, slot: u32, tracked parked: &mut HeadActors,
    ) -> (tracked result: (SlotActor, RawActorRight))
        requires
            available_actors(*self, head, *old(parked)), !old(parked).dom().is_empty(),
            slot < self.capacity(),
        ensures
            available_actors(*self, head, *final(parked)),
            old(parked).dom().contains(result.0.key()),
            *final(parked) == old(parked).remove(result.0.key()),
            final(parked).dom().len() + 1 == old(parked).dom().len(),
            result.0.instance_id() == self.id(),
            result.0.value() == ActorPhase::Returning(slot),
            result.1 == old(parked)[result.0.key()].1,
            result.1.instance_id() == self.id(),
            result.1.key() == result.0.key(), result.1.value().is_none(),
    {
        let tracked (actor, idle) = self.take_available(head, parked);
        let tracked returning = self.remove_ready(actor.key(), head, slot, actor);
        (returning, idle)
    }

    pub(in crate::pool::banked_lifo) proof fn grant_drain(
        tracked &self, head: InstanceId, pending: InstanceId, tracked mut parked: HeadActors,
    ) -> (tracked drained: HeadActors)
        requires available_actors(*self, head, parked),
        ensures
            actors_held_in(*self, ActorPhase::Admitted(pending, MemberId::Drain), drained),
            drained.dom() == parked.dom(),
            forall|id: nat| #[trigger] parked.dom().contains(id) ==> drained[id].1 == parked[id].1,
        decreases parked.dom().len(),
    {
        if parked.dom().is_empty() {
            return Map::tracked_empty();
        }
        let ghost initial = parked;
        let tracked pair = self.grant_actor(head, pending, MemberId::Drain, &mut parked);
        let id = pair.0.key();
        let tracked mut drained = self.grant_drain(head, pending, parked);
        assert(!drained.dom().contains(id));
        drained.tracked_insert(id, pair);
        assert(drained.dom() =~= initial.dom());
        drained
    }

    pub(in crate::pool) closed spec fn matches(self, actor: SlotActor, phase: ActorPhase) -> bool {
        actor.instance_id() == self.id() && actor.value() == phase
    }

    pub(in crate::pool) proof fn expose(tracked &self, tracked actor: &SlotActor)
        requires actor.instance_id() == self.id(),
        ensures actor.key() < self.capacity(), actor.value().in_range(self.capacity()),
    {
        self.actor_in_range(actor.key(), actor.value(), actor);
    }
}

} // verus!
