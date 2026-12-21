// verus: proven
//! Affine actor permits for bounded pool operations.

use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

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

impl slot_actors::Instance {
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
