// verus: proven
//! Head roster ownership transitions backed by the slot actor catalog.

use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::backings::{MemberId, MemberKey};
use super::slot_actors::{
    ActorPhase, EnrolledActors, HeadActors, HeadRoster, HeadRosterValue, ParkedActors,
    RawActorRight, SlotActor, SlotActorCatalog, members_of, slot_actors,
};
use super::{ActorPermitMap, UniqueKeyValueToken};

verus! {

pub(in crate::pool::banked_lifo) type HeadActorState = (SlotActorCatalog, HeadActors, HeadRoster);

pub(in crate::pool) type RosterState = (SlotActorCatalog, ParkedActors);
pub(in crate::pool) type RosterInvariant = ObjectiveInvariant<(InstanceId, u32), RosterState, RosterPred>;

pub(in crate::pool) struct RosterPred;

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

pub(in crate::pool::banked_lifo) open spec fn registered_roster(
    catalog: SlotActorCatalog, head: nat, selector: InstanceId, roster: HeadActors, right: HeadRoster,
) -> bool {
    &&& right.instance_id() == catalog.id() && right.key() == head
    &&& right.value() == HeadRosterValue::bound(selector, roster.dom())
    &&& available_actors(catalog, head, roster)
}

pub(in crate::pool::banked_lifo) open spec fn roster_matches(
    catalog: SlotActorCatalog, head: nat, roster: HeadActors, census: ParkedActors,
) -> bool {
    &&& census.instance_id() == catalog.id()
    &&& roster.dom() == members_of(census.value(), head)
    &&& available_actors(catalog, head, roster)
}

pub(in crate::pool::banked_lifo) open spec fn actors_held_in(
    catalog: SlotActorCatalog, phase: ActorPhase, actors: HeadActors,
) -> bool {
    actors_accounted(catalog.id(), catalog.capacity(), phase, actors)
}

pub(in crate::pool::banked_lifo) open spec fn actors_accounted(
    catalog: InstanceId, capacity: u32, phase: ActorPhase, actors: HeadActors,
) -> bool {
    forall|id: nat| #[trigger] actors.dom().contains(id) ==> {
        let (actor, raw) = actors[id];
        &&& id < capacity
        &&& actor.key() == id && actor.instance_id() == catalog && actor.value() == phase
        &&& raw.key() == id && raw.instance_id() == catalog && raw.value().is_none()
    }
}

pub(in crate::pool::banked_lifo) open spec fn available_actors(
    catalog: SlotActorCatalog, head: nat, parked: HeadActors,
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
    pub(in crate::pool::banked_lifo) proof fn project_roster(
        tracked &self, head: nat, selector: InstanceId, roster: HeadActors,
        tracked ticket: &HeadRoster, tracked census: &ParkedActors,
    )
        requires registered_roster(*self, head, selector, roster, *ticket), census.instance_id() == self.id(),
        ensures roster_matches(*self, head, roster, *census),
    {
        self.roster_at(head, ticket.value(), census, ticket);
    }

    pub(in crate::pool::banked_lifo) proof fn park_initial_actors(
        tracked &self, head: nat, selector: InstanceId, tracked mut actors: Map<nat, SlotActor>,
        tracked mut rights: Map<nat, RawActorRight>, tracked ticket: HeadRoster, tracked census: &mut ParkedActors,
    ) -> (tracked parked: (HeadActors, HeadRoster))
        requires
            old(census).instance_id() == self.id(),
            ticket.instance_id() == self.id() && ticket.key() == head,
            ticket.value() == HeadRosterValue::bound(selector, Set::empty()),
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
            roster_matches(*self, head, parked.0, *final(census)),
            registered_roster(*self, head, selector, parked.0, parked.1),
            parked.0.dom() == actors.dom(),
            forall|id: nat| !actors.dom().contains(id)
                ==> #[trigger] final(census).value().get(id) == old(census).value().get(id),
            forall|id: nat| #[trigger] actors.dom().contains(id) ==> parked.0[id].1 == rights[id],
        decreases actors.dom().len(),
    {
        if actors.dom().is_empty() {
            let tracked parked = Map::tracked_empty();
            self.project_roster(head, selector, parked, &ticket, census);
            return (parked, ticket);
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
        let tracked (mut parked, ticket) = self.park_initial_actors(head, selector, actors, rights, ticket, census);
        let ghost before_park = census.value();
        let tracked reserved = self.reserve(id, id as u32, actor);
        let tracked ticket = self.park_actor(head, selector, id as u32, reserved, idle, &mut parked, ticket, census);
        assert(parked.dom() =~= initial.0.dom());
        assert forall|other: nat| !initial.0.dom().contains(other)
            implies #[trigger] census.value().get(other) == initial_census.get(other) by {
            assert(other != id && !actors.dom().contains(other));
            assert(before_park.get(other) == initial_census.get(other));
        }
        (parked, ticket)
    }

    pub(in crate::pool::banked_lifo) proof fn park_actor(
        tracked &self, head: nat, selector: InstanceId, slot: u32, tracked mut actor: SlotActor,
        tracked idle: RawActorRight, tracked parked: &mut HeadActors, tracked ticket: HeadRoster, tracked census: &mut ParkedActors,
    ) -> (tracked next: HeadRoster)
        requires
            registered_roster(*self, head, selector, *old(parked), ticket), old(census).instance_id() == self.id(),
            actor.instance_id() == self.id(), actor.value() == ActorPhase::Reserved(slot),
            idle.instance_id() == self.id(), idle.key() == actor.key(), idle.value().is_none(),
        ensures
            roster_matches(*self, head, *final(parked), *final(census)),
            registered_roster(*self, head, selector, *final(parked), next),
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
        let tracked (Tracked(published), Tracked(next)) = self.publish(id, slot, head, selector, parked.dom(), actor, &idle, census, ticket);
        parked.tracked_insert(id, (published, idle));
        assert forall|index: nat| #[trigger] parked.dom().contains(index) && index != id
            implies parked[index] == prior[index] by {
            assert(prior.dom().contains(index));
        }
        assert(parked.remove(id) =~= prior);
        self.project_roster(head, selector, *parked, &next, census);
        next
    }

    proof fn take_available(
        tracked &self, head: nat, tracked parked: &mut HeadActors,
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
        tracked &self, head: nat, selector: InstanceId, member: MemberKey,
        tracked parked: &mut HeadActors, tracked ticket: HeadRoster, tracked census: &mut ParkedActors,
        tracked enrolled: &mut EnrolledActors,
    ) -> (tracked result: (SlotActor, RawActorRight, HeadRoster, slot_actors::direct_rights))
        requires
            registered_roster(*self, head, selector, *old(parked), ticket), !old(parked).dom().is_empty(),
            old(census).instance_id() == self.id(), old(enrolled).instance_id() == self.id(),
            matches!(member.member, MemberId::Pop(_)),
        ensures
            roster_matches(*self, head, *final(parked), *final(census)),
            registered_roster(*self, head, selector, *final(parked), result.2),
            final(census).value() == old(census).value().remove(result.0.key()),
            old(parked).dom().contains(result.0.key()), result.0.key() < self.capacity(),
            *final(parked) == old(parked).remove(result.0.key()),
            final(parked).dom().len() + 1 == old(parked).dom().len(),
            result.0.instance_id() == self.id(),
            result.0.value() == ActorPhase::for_member(member),
            final(enrolled).instance_id() == self.id(),
            final(enrolled).value() == old(enrolled).value().insert(result.0.key(), member),
            !old(enrolled).value().dom().contains(result.0.key()),
            result.3.instance_id() == self.id() && result.3.element() == result.0.key(),
            result.1 == old(parked)[result.0.key()].1,
            result.1.instance_id() == self.id(),
            result.1.key() == result.0.key(), result.1.value().is_none(),
    {
        let ghost prior = *parked;
        let ghost members = parked.dom();
        let tracked (actor, idle) = self.take_available(head, parked);
        assert(prior.dom().contains(actor.key()));
        assert(actor.key() < self.capacity());
        self.available_unenrolled(actor.key(), head, &actor, enrolled);
        let tracked (Tracked(granted), Tracked(direct), Tracked(next)) = self.grant_pop(actor.key(), head, selector, members, member, actor, census, enrolled, ticket);
        self.project_roster(head, selector, *parked, &next, census);
        (granted, idle, next, direct)
    }

    pub(in crate::pool::banked_lifo) proof fn return_available_actor(
        tracked &self, head: nat, selector: InstanceId, slot: u32, tracked parked: &mut HeadActors, tracked ticket: HeadRoster, tracked census: &mut ParkedActors,
    ) -> (tracked result: (SlotActor, RawActorRight, HeadRoster))
        requires
            registered_roster(*self, head, selector, *old(parked), ticket), !old(parked).dom().is_empty(),
            old(census).instance_id() == self.id(),
            slot < self.capacity(),
        ensures
            roster_matches(*self, head, *final(parked), *final(census)),
            registered_roster(*self, head, selector, *final(parked), result.2),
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
        let ghost members = parked.dom();
        let tracked (actor, idle) = self.take_available(head, parked);
        let tracked (Tracked(returning), Tracked(next)) = self.remove_ready(actor.key(), head, selector, members, slot, actor, census, ticket);
        self.project_roster(head, selector, *parked, &next, census);
        (returning, idle, next)
    }

    pub(in crate::pool::banked_lifo) proof fn grant_drain(
        tracked &self, head: nat, selector: InstanceId, member: MemberKey, tracked parked: HeadActors,
        tracked ticket: HeadRoster, tracked census: &mut ParkedActors, tracked enrolled: &mut EnrolledActors,
    ) -> (tracked drained: (HeadActors, HeadRoster))
        requires
            registered_roster(*self, head, selector, parked, ticket), old(census).instance_id() == self.id(),
            old(enrolled).instance_id() == self.id(), member.member == MemberId::Drain,
        ensures
            actors_held_in(*self, ActorPhase::for_member(member), drained.0),
            final(enrolled).instance_id() == self.id(),
            final(enrolled).value() == old(enrolled).value().union_prefer_right(Map::new(parked.dom(), |_id: nat| member)),
            parked.dom().disjoint(old(enrolled).value().dom()),
            drained.0.dom() == parked.dom(),
            drained.1.instance_id() == self.id() && drained.1.key() == head,
            drained.1.value() == HeadRosterValue::bound(selector, Set::empty()),
            final(census).instance_id() == self.id(),
            final(census).value() == old(census).value().remove_keys(parked.dom()),
            forall|id: nat| #[trigger] parked.dom().contains(id) ==> drained.0[id].1 == parked[id].1,
    {
        let ids = parked.dom();
        let tracked (actors, rights) = split_roster(parked);
        assert forall|id: nat| #[trigger] actors.dom().contains(id) implies {
            &&& actors[id].key() == id && actors[id].instance_id() == self.id()
            &&& actors[id].value() == ActorPhase::Available(head)
        } by { assert(parked.dom().contains(id)); }
        let tracked actors = ActorPermitMap::from_map(self.id(), actors);
        assert(actors.map() =~= Map::new(ids, |_id: nat| ActorPhase::Available(head)));
        self.batch_unenrolled(head, ids, &actors, enrolled);
        let tracked (Tracked(granted), Tracked(next)) = self.grant_drain_batch(head, selector, ids, member, actors, census, enrolled, ticket);
        let tracked drained = combine_roster(granted.into_map(), rights);
        (drained, next)
    }

    pub(in crate::pool::banked_lifo) proof fn withdraw_batch(
        tracked &self, head: nat, selector: InstanceId, phase: ActorPhase, tracked parked: HeadActors, tracked ticket: HeadRoster, tracked census: &mut ParkedActors,
    ) -> (tracked drained: (HeadActors, HeadRoster))
        requires
            registered_roster(*self, head, selector, parked, ticket), old(census).instance_id() == self.id(),
            match phase {
                ActorPhase::Detached(ordinal, history, _) => ordinal == head && history == selector,
                _ => false,
            },
        ensures
            actors_held_in(*self, phase, drained.0),
            drained.0.dom() == parked.dom(),
            drained.1.instance_id() == self.id() && drained.1.key() == head,
            drained.1.value() == HeadRosterValue::bound(selector, Set::empty()),
            final(census).instance_id() == self.id(),
            final(census).value() == old(census).value().remove_keys(parked.dom()),
            forall|id: nat| #[trigger] parked.dom().contains(id) ==> drained.0[id].1 == parked[id].1,
    {
        let ids = parked.dom();
        let tracked (actors, rights) = split_roster(parked);
        assert forall|id: nat| #[trigger] actors.dom().contains(id) implies {
            &&& actors[id].key() == id && actors[id].instance_id() == self.id()
            &&& actors[id].value() == ActorPhase::Available(head)
        } by { assert(parked.dom().contains(id)); }
        let tracked actors = ActorPermitMap::from_map(self.id(), actors);
        assert(actors.map() =~= Map::new(ids, |_id: nat| ActorPhase::Available(head)));
        let tracked (Tracked(granted), Tracked(next)) = self.grant_batch(head, selector, ids, phase, actors, census, ticket);
        let tracked drained = combine_roster(granted.into_map(), rights);
        (drained, next)
    }

}

} // verus!
