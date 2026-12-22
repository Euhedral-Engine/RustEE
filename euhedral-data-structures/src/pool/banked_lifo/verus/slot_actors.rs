// verus: proven
//! Affine actor permits for bounded pool operations.

use euhedral_weak_memory::invariant::ObjectiveInvariant;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::backings::MemberId;
use super::{ActorPermitMap, UniqueKeyValueToken};

euhedral_weak_memory::objective_tokens!(slot_actors {
    Instance,
    actors,
    raw_rights,
    parked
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
            #[sharding(variable)]
            pub parked: Map<nat, InstanceId>,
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

        #[invariant]
        pub fn parked_actors(&self) -> bool {
            &&& self.parked.dom().subset_of(self.actors.dom())
            &&& forall|id: nat| #[trigger] self.actors.dom().contains(id) ==> {
                match self.actors[id] {
                    ActorPhase::Available(head) => self.parked.get(id) == Some(head),
                    _ => self.parked.get(id).is_none(),
                }
            }
        }

        init! {
            new(capacity: u32) {
                init capacity = capacity;
                init parked = Map::empty();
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
                update parked = pre.parked.insert(actor, head);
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
                update parked = pre.parked.remove(actor);
                add actors += [actor => ActorPhase::Admitted(pending, member)];
            }
        }

        transition! {
            grant_batch(head: InstanceId, pending: InstanceId, ids: Set<nat>) {
                remove actors -= (Map::new(ids, |_id: nat| ActorPhase::Available(head)));
                update parked = pre.parked.remove_keys(ids);
                add actors += (Map::new(ids, |_id: nat| ActorPhase::Admitted(pending, MemberId::Drain)));
            }
        }

        transition! {
            remove_ready(actor: nat, head: InstanceId, slot: u32) {
                require(slot < pre.capacity);
                remove actors -= [actor => ActorPhase::Available(head)];
                update parked = pre.parked.remove(actor);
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
            available_at(actor: nat, head: InstanceId) {
                have actors >= [actor => ActorPhase::Available(head)];
                assert(pre.parked.get(actor) == Some(head));
            }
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

        #[inductive(grant_batch)]
        fn grant_batch_inductive(pre: Self, post: Self, head: InstanceId, pending: InstanceId, ids: Set<nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert forall|id: nat| #[trigger] post.actors.dom().contains(id) implies {
                if ids.contains(id) {
                    post.actors[id] == ActorPhase::Admitted(pending, MemberId::Drain)
                        && post.parked.get(id).is_none()
                } else {
                    post.actors[id] == pre.actors[id] && post.parked.get(id) == pre.parked.get(id)
                }
            } by {}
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

pub(in crate::pool::banked_lifo) type ParkedActors = slot_actors::parked;

pub(in crate::pool::banked_lifo) type RosterState = (SlotActorCatalog, ParkedActors);
pub(in crate::pool::banked_lifo) type RosterInvariant = ObjectiveInvariant<(InstanceId, u32), RosterState, RosterPred>;

pub(in crate::pool::banked_lifo) struct RosterPred;

impl InvariantPredicate<(InstanceId, u32), RosterState> for RosterPred {
    open spec fn inv(key: (InstanceId, u32), state: RosterState) -> bool {
        state.0.id() == key.0 && state.0.capacity() == key.1 && state.1.instance_id() == key.0
    }
}

impl RosterPred {
    pub(in crate::pool::banked_lifo) proof fn initialize(
        tracked catalog: SlotActorCatalog, tracked parked: ParkedActors, namespace: int,
    ) -> (tracked roster: RosterInvariant)
        requires parked.instance_id() == catalog.id(),
        ensures roster.constant() == (catalog.id(), catalog.capacity()), roster.namespace() == namespace,
    {
        let key = (catalog.id(), catalog.capacity());
        ObjectiveInvariant::new(key, (catalog, parked), namespace)
    }
}

pub(in crate::pool::banked_lifo) open spec fn members_of(
    census: Map<nat, InstanceId>, head: InstanceId,
) -> Set<nat> {
    census.dom().filter(|id: nat| census[id] == head)
}

pub(in crate::pool::banked_lifo) open spec fn roster_matches(
    catalog: SlotActorCatalog, head: InstanceId, roster: HeadActors, census: ParkedActors,
) -> bool {
    &&& census.instance_id() == catalog.id()
    &&& roster.dom() == members_of(census.value(), head)
    &&& available_actors(catalog, head, roster)
}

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

proof fn split_roster(tracked mut roster: HeadActors) -> (tracked maps: (Map<nat, SlotActor>, Map<nat, RawActorRight>))
    ensures
        maps.0.dom() == roster.dom(), maps.1.dom() == roster.dom(),
        forall|id: nat| #[trigger] roster.dom().contains(id) ==>
            maps.0[id] == roster[id].0 && maps.1[id] == roster[id].1,
    decreases roster.dom().len(),
{
    if roster.dom().is_empty() {
        return (Map::tracked_empty(), Map::tracked_empty());
    }
    let ghost before = roster;
    let id = roster.dom().choose();
    let tracked (actor, right) = roster.tracked_remove(id);
    let tracked (mut actors, mut rights) = split_roster(roster);
    actors.tracked_insert(id, actor);
    rights.tracked_insert(id, right);
    assert(actors.dom() =~= before.dom());
    assert(rights.dom() =~= before.dom());
    (actors, rights)
}

proof fn combine_roster(tracked mut actors: Map<nat, SlotActor>, tracked mut rights: Map<nat, RawActorRight>)
    -> (tracked roster: HeadActors)
    requires actors.dom() == rights.dom(),
    ensures
        roster.dom() == actors.dom(),
        forall|id: nat| #[trigger] roster.dom().contains(id) ==> roster[id] == (actors[id], rights[id]),
    decreases actors.dom().len(),
{
    if actors.dom().is_empty() {
        return Map::tracked_empty();
    }
    let ghost before = actors;
    let id = actors.dom().choose();
    let tracked actor = actors.tracked_remove(id);
    let tracked right = rights.tracked_remove(id);
    let tracked mut roster = combine_roster(actors, rights);
    roster.tracked_insert(id, (actor, right));
    assert(roster.dom() =~= before.dom());
    roster
}

impl slot_actors::Instance {
    pub(in crate::pool::banked_lifo) proof fn park_initial_actors(
        tracked &self, head: InstanceId, tracked mut actors: Map<nat, SlotActor>,
        tracked mut rights: Map<nat, RawActorRight>, tracked census: &mut ParkedActors,
    ) -> (tracked parked: HeadActors)
        requires
            old(census).instance_id() == self.id(),
            members_of(old(census).value(), head).is_empty(),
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
            roster_matches(*self, head, parked, *final(census)),
            parked.dom() == actors.dom(),
            forall|id: nat| !actors.dom().contains(id)
                ==> #[trigger] final(census).value().get(id) == old(census).value().get(id),
            forall|id: nat| #[trigger] actors.dom().contains(id) ==> parked[id].1 == rights[id],
        decreases actors.dom().len(),
    {
        if actors.dom().is_empty() {
            return Map::tracked_empty();
        }
        let id = actors.dom().choose();
        let ghost initial = (actors, rights);
        let ghost initial_census = census.value();
        let tracked actor = actors.tracked_remove(id);
        let tracked idle = rights.tracked_remove(id);
        assert forall|other: nat| #[trigger] actors.dom().contains(other) implies {
            &&& initial.0.dom().contains(other)
            &&& actors[other] == initial.0[other]
            &&& rights[other] == initial.1[other]
        } by {}
        let tracked mut parked = self.park_initial_actors(head, actors, rights, census);
        let ghost before_park = census.value();
        let tracked reserved = self.reserve(id, id as u32, actor);
        self.park_actor(head, id as u32, reserved, idle, &mut parked, census);
        assert(parked.dom() =~= initial.0.dom());
        assert forall|other: nat| !initial.0.dom().contains(other)
            implies #[trigger] census.value().get(other) == initial_census.get(other) by {
            assert(other != id && !actors.dom().contains(other));
            assert(before_park.get(other) == initial_census.get(other));
        }
        parked
    }

    pub(in crate::pool::banked_lifo) proof fn park_actor(
        tracked &self, head: InstanceId, slot: u32, tracked mut actor: SlotActor,
        tracked idle: RawActorRight, tracked parked: &mut HeadActors, tracked census: &mut ParkedActors,
    )
        requires
            roster_matches(*self, head, *old(parked), *old(census)),
            actor.instance_id() == self.id(), actor.value() == ActorPhase::Reserved(slot),
            idle.instance_id() == self.id(), idle.key() == actor.key(), idle.value().is_none(),
        ensures
            roster_matches(*self, head, *final(parked), *final(census)),
            final(census).value() == old(census).value().insert(actor.key(), head),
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
        let tracked published = self.publish(id, slot, head, actor, &idle, census);
        parked.tracked_insert(id, (published, idle));
        assert forall|index: nat| #[trigger] parked.dom().contains(index) && index != id
            implies parked[index] == prior[index] by {
            assert(prior.dom().contains(index));
        }
        assert(parked.remove(id) =~= prior);
        assert(parked.dom() =~= members_of(census.value(), head));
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
        tracked parked: &mut HeadActors, tracked census: &mut ParkedActors,
    ) -> (tracked result: (SlotActor, RawActorRight))
        requires roster_matches(*self, head, *old(parked), *old(census)), !old(parked).dom().is_empty(),
        ensures
            roster_matches(*self, head, *final(parked), *final(census)),
            final(census).value() == old(census).value().remove(result.0.key()),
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
        let tracked granted = self.grant_pop(actor.key(), head, pending, member, actor, census);
        assert(parked.dom() =~= members_of(census.value(), head));
        (granted, idle)
    }

    pub(in crate::pool::banked_lifo) proof fn return_available_actor(
        tracked &self, head: InstanceId, slot: u32, tracked parked: &mut HeadActors, tracked census: &mut ParkedActors,
    ) -> (tracked result: (SlotActor, RawActorRight))
        requires
            roster_matches(*self, head, *old(parked), *old(census)), !old(parked).dom().is_empty(),
            slot < self.capacity(),
        ensures
            roster_matches(*self, head, *final(parked), *final(census)),
            final(census).value() == old(census).value().remove(result.0.key()),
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
        let tracked returning = self.remove_ready(actor.key(), head, slot, actor, census);
        assert(parked.dom() =~= members_of(census.value(), head));
        (returning, idle)
    }

    pub(in crate::pool::banked_lifo) proof fn grant_drain(
        tracked &self, head: InstanceId, pending: InstanceId, tracked parked: HeadActors, tracked census: &mut ParkedActors,
    ) -> (tracked drained: HeadActors)
        requires roster_matches(*self, head, parked, *old(census)),
        ensures
            actors_held_in(*self, ActorPhase::Admitted(pending, MemberId::Drain), drained),
            drained.dom() == parked.dom(),
            final(census).instance_id() == self.id(),
            final(census).value() == old(census).value().remove_keys(parked.dom()),
            forall|id: nat| #[trigger] parked.dom().contains(id) ==> drained[id].1 == parked[id].1,
    {
        let ids = parked.dom();
        let tracked (actors, rights) = split_roster(parked);
        assert forall|id: nat| #[trigger] actors.dom().contains(id) implies {
            &&& actors[id].key() == id && actors[id].instance_id() == self.id()
            &&& actors[id].value() == ActorPhase::Available(head)
        } by { assert(parked.dom().contains(id)); }
        let tracked actors = ActorPermitMap::from_map(self.id(), actors);
        assert(actors.map() =~= Map::new(ids, |_id: nat| ActorPhase::Available(head)));
        let tracked granted = self.grant_batch(head, pending, ids, actors, census);
        let tracked drained = combine_roster(granted.into_map(), rights);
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
