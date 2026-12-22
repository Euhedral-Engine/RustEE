use super::trusted::backings::MemberId;
use super::trusted::slot_actors::{actors_held_in, members_of, roster_matches};
use super::trusted::{ActorPhase, SlotActorCatalog};
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;

verus! {

proof fn full_roster_returns_the_original_rights(capacity: u32, head: InstanceId, pending: InstanceId)
    requires capacity >= 2,
{
    let tracked (Tracked(catalog), Tracked(actors), Tracked(rights), Tracked(mut census)) = SlotActorCatalog::new(capacity);
    let tracked actors = actors.into_map();
    let tracked rights = rights.into_map();
    let ghost original = rights;
    let tracked mut parked = catalog.park_initial_actors(head, actors, rights, &mut census);
    range_set_properties(0nat, capacity as nat);
    assert(roster_matches(catalog, head, parked, census));
    assert(parked.dom().len() == capacity);

    let tracked (pop, raw) = catalog.grant_actor(head, pending, MemberId::Pop(0), &mut parked, &mut census);
    assert(pop.value() == ActorPhase::Admitted(pending, MemberId::Pop(0)));
    assert(raw == original[pop.key()]);
    let tracked (returned, idle) = catalog.return_available_actor(head, 0, &mut parked, &mut census);
    assert(returned.value() == ActorPhase::Returning(0));
    assert(idle == original[returned.key()] && returned.key() != pop.key());

    let tracked drained = catalog.grant_drain(head, pending, parked, &mut census);
    assert(actors_held_in(catalog, ActorPhase::Admitted(pending, MemberId::Drain), drained));
    assert(drained.dom().len() + 2 == capacity);
    assert(members_of(census.value(), head).is_empty());
    assert(!drained.dom().contains(pop.key()) && !drained.dom().contains(returned.key()));
    assert forall|id: nat| #[trigger] drained.dom().contains(id) implies drained[id].1 == original[id] by {}
}

proof fn park_in_distinct_heads(first: InstanceId, second: InstanceId)
    requires first != second,
{
    let tracked (Tracked(catalog), Tracked(mut actors), Tracked(mut rights), Tracked(mut census)) =
        SlotActorCatalog::new(2);
    let tracked first_actor = catalog.reserve(0, 0, actors.remove(0));
    let tracked second_actor = catalog.reserve(1, 1, actors.remove(1));
    let tracked mut first_roster = Map::tracked_empty();
    let tracked mut second_roster = Map::tracked_empty();
    assert(members_of(census.value(), first).is_empty());
    catalog.park_actor(first, 0, first_actor, rights.remove(0), &mut first_roster, &mut census);
    assert(members_of(census.value(), second).is_empty());
    catalog.park_actor(second, 1, second_actor, rights.remove(1), &mut second_roster, &mut census);
    let ghost before = census.value();
    assert(members_of(before, first) == first_roster.dom());
    let tracked (actor, _) = catalog.return_available_actor(second, 1, &mut second_roster, &mut census);
    assert(actor.key() == 1);
    assert(census.value() == before.remove(1));
    assert(before[1] == second);
    assert(members_of(census.value(), first) =~= members_of(before, first));
    assert(roster_matches(catalog, first, first_roster, census));
    assert(members_of(census.value(), second).is_empty());
}

} // verus!
