use super::trusted::backings::MemberId;
use super::trusted::slot_actors::{actors_held_in, members_of, registered_roster, roster_matches};
use super::trusted::{ActorPhase, SlotActorCatalog};
use vstd::prelude::*;
use vstd::set_lib::range_set_properties;
use vstd::tokens::InstanceId;

verus! {

proof fn full_roster_returns_the_original_rights(capacity: u32, selector: InstanceId, pending: InstanceId)
    requires capacity >= 2,
{
    let tracked (Tracked(catalog), Tracked(actors), Tracked(rights), Tracked(mut census), Tracked(mut heads)) =
        SlotActorCatalog::new(capacity, 1);
    let tracked ticket = catalog.bind_head(0, selector, heads.remove(0));
    let tracked actors = actors.into_map();
    let tracked rights = rights.into_map();
    let ghost original = rights;
    let tracked (mut parked, ticket) = catalog.park_initial_actors(0, selector, actors, rights, ticket, &mut census);
    range_set_properties(0nat, capacity as nat);
    assert(roster_matches(catalog, 0, parked, census));
    assert(parked.dom().len() == capacity);

    let tracked (pop, raw, ticket) = catalog.grant_actor(0, selector, pending, MemberId::Pop(0), &mut parked, ticket, &mut census);
    assert(pop.value() == ActorPhase::Admitted(pending, MemberId::Pop(0)));
    assert(raw == original[pop.key()]);
    let tracked (returned, idle, ticket) = catalog.return_available_actor(0, selector, 0, &mut parked, ticket, &mut census);
    assert(returned.value() == ActorPhase::Returning(0));
    assert(idle == original[returned.key()] && returned.key() != pop.key());

    let tracked (drained, ticket) = catalog.grant_drain(0, selector, pending, parked, ticket, &mut census);
    assert(actors_held_in(catalog, ActorPhase::Admitted(pending, MemberId::Drain), drained));
    assert(drained.dom().len() + 2 == capacity);
    assert(members_of(census.value(), 0).is_empty());
    assert(!drained.dom().contains(pop.key()) && !drained.dom().contains(returned.key()));
    assert forall|id: nat| #[trigger] drained.dom().contains(id) implies drained[id].1 == original[id] by {}
    let tracked now_empty = Map::tracked_empty();
    assert(registered_roster(catalog, 0, selector, now_empty, ticket));
}

proof fn park_in_distinct_heads(first: InstanceId, second: InstanceId) {
    let tracked (Tracked(catalog), Tracked(mut actors), Tracked(mut rights), Tracked(mut census), Tracked(mut heads)) =
        SlotActorCatalog::new(2, 2);
    let tracked first_key = catalog.bind_head(0, first, heads.remove(0));
    let tracked second_key = catalog.bind_head(1, second, heads.remove(1));
    let tracked first_actor = catalog.reserve(0, 0, actors.remove(0));
    let tracked second_actor = catalog.reserve(1, 1, actors.remove(1));
    let tracked mut first_roster = Map::tracked_empty();
    let tracked mut second_roster = Map::tracked_empty();
    let tracked first_key = catalog.park_actor(0, first, 0, first_actor, rights.remove(0), &mut first_roster, first_key, &mut census);
    let tracked second_key = catalog.park_actor(1, second, 1, second_actor, rights.remove(1), &mut second_roster, second_key, &mut census);
    let ghost before = census.value();
    assert(members_of(before, 0) == first_roster.dom());
    let tracked (actor, _, second_key) = catalog.return_available_actor(1, second, 1, &mut second_roster, second_key, &mut census);
    assert(actor.key() == 1);
    assert(census.value() == before.remove(1));
    catalog.project_roster(0, first, first_roster, &first_key, &census);
    assert(roster_matches(catalog, 0, first_roster, census));
    catalog.project_roster(1, second, second_roster, &second_key, &census);
    assert(members_of(census.value(), 1).is_empty());
}

} // verus!
