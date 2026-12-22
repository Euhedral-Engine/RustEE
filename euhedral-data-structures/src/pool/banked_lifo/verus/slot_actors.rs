// verus: proven
//! Affine actor permits for bounded pool operations.

use euhedral_weak_memory::invariant::ObjectiveInvariant;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::backings::MemberId;
use super::{ActorPermitMap, HeadPermitMap, SlotActorPermits, UniqueKeyValueToken};

euhedral_weak_memory::objective_tokens!(slot_actors {
    Instance,
    actors,
    raw_rights,
    parked,
    heads
});

verus! {

pub ghost enum ActorPhase {
    Outside(u32),
    Reserved(u32),
    Available(nat),
    Admitted(InstanceId, MemberId),
    Detached(nat, InstanceId, nat),
    Returning(u32),
}

pub ghost struct HeadRosterValue {
    pub selector: Option<InstanceId>,
    pub members: Set<nat>,
}

impl HeadRosterValue {
    pub open spec fn unbound() -> Self {
        Self { selector: None, members: Set::empty() }
    }

    pub open spec fn bound(selector: InstanceId, members: Set<nat>) -> Self {
        Self { selector: Some(selector), members }
    }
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
            Self::Available(_) | Self::Admitted(_, _) | Self::Detached(_, _, _) => true,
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
            pub parked: Map<nat, nat>,
            #[sharding(constant)]
            pub head_count: nat,
            #[sharding(map)]
            pub heads: Map<nat, HeadRosterValue>,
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

        #[invariant]
        pub fn head_rosters(&self) -> bool {
            &&& self.heads.dom() == Set::<nat>::range(0, self.head_count)
            &&& self.parked.values().subset_of(self.heads.dom())
            &&& forall|head: nat| #[trigger] self.heads.dom().contains(head) ==> {
                &&& self.heads[head].members == members_of(self.parked, head)
                &&& self.heads[head].selector.is_none() ==> self.heads[head].members.is_empty()
            }
        }

        init! {
            new(capacity: u32, head_count: nat) {
                init head_count = head_count;
                init heads = Map::new(Set::<nat>::range(0, head_count), |_head: nat| HeadRosterValue::unbound());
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
            bind_head(head: nat, selector: InstanceId) {
                remove heads -= [head => HeadRosterValue::unbound()];
                add heads += [head => HeadRosterValue::bound(selector, Set::empty())];
            }
        }

        transition! {
            publish(actor: nat, slot: u32, head: nat, selector: InstanceId, members: Set<nat>) {
                remove heads -= [head => HeadRosterValue::bound(selector, members)];
                add heads += [head => HeadRosterValue::bound(selector, members.insert(actor))];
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
            grant_pop(actor: nat, head: nat, selector: InstanceId, members: Set<nat>, pending: InstanceId, member: MemberId) {
                remove heads -= [head => HeadRosterValue::bound(selector, members)];
                add heads += [head => HeadRosterValue::bound(selector, members.remove(actor))];
                remove actors -= [actor => ActorPhase::Available(head)];
                update parked = pre.parked.remove(actor);
                add actors += [actor => ActorPhase::Admitted(pending, member)];
            }
        }

        transition! {
            grant_batch(head: nat, selector: InstanceId, ids: Set<nat>, phase: ActorPhase) {
                require(match phase {
                    ActorPhase::Admitted(_, MemberId::Drain) => true,
                    ActorPhase::Detached(detached, history, _) => detached == head && history == selector,
                    _ => false,
                });
                remove heads -= [head => HeadRosterValue::bound(selector, ids)];
                add heads += [head => HeadRosterValue::bound(selector, Set::empty())];
                remove actors -= (Map::new(ids, |_id: nat| ActorPhase::Available(head)));
                update parked = pre.parked.remove_keys(ids);
                add actors += (Map::new(ids, |_id: nat| phase));
            }
        }

        transition! {
            remove_ready(actor: nat, head: nat, selector: InstanceId, members: Set<nat>, slot: u32) {
                remove heads -= [head => HeadRosterValue::bound(selector, members)];
                add heads += [head => HeadRosterValue::bound(selector, members.remove(actor))];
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
            take_detached(actor: nat, head: nat, selector: InstanceId, revision: nat, slot: u32) {
                require(slot < pre.capacity);
                have raw_rights >= [actor => None];
                remove actors -= [actor => ActorPhase::Detached(head, selector, revision)];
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
            roster_at(head: nat, value: HeadRosterValue) {
                have heads >= [head => value];
                assert(value.members == members_of(pre.parked, head));
            }
        }

        property! {
            available_at(actor: nat, head: nat) {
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
        fn new_inductive(post: Self, capacity: u32, head_count: nat) {
            assert(post.parked.values().is_empty());
            assert forall|head: nat| #[trigger] post.heads.dom().contains(head) implies {
                &&& post.heads[head] == HeadRosterValue::unbound()
                &&& members_of(post.parked, head).is_empty()
            } by { assert(members_of(post.parked, head) =~= Set::<nat>::empty()); }
        }

        #[inductive(reserve)]
        fn reserve_inductive(pre: Self, post: Self, actor: nat, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(bind_head)]
        fn bind_head_inductive(pre: Self, post: Self, head: nat, selector: InstanceId) {
            assert(post.heads.dom() =~= pre.heads.dom());
        }

        #[inductive(publish)]
        fn publish_inductive(pre: Self, post: Self, actor: nat, slot: u32, head: nat, selector: InstanceId, members: Set<nat>) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(!pre.parked.dom().contains(actor));
            let removed = Set::<nat>::empty();
            assert(pre.parked.remove_keys(removed) =~= pre.parked);
            assert(pre.heads[head].members.difference(removed) =~= pre.heads[head].members);
            assert(pre.heads[head].members == members);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, members.insert(actor))));
            certify_roster_change(pre, post, head, selector, removed, Some(actor));
        }

        #[inductive(cancel)]
        fn cancel_inductive(pre: Self, post: Self, actor: nat, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(grant_pop)]
        fn grant_pop_inductive(pre: Self, post: Self, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, pending: InstanceId, member: MemberId) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(pre.parked[actor] == head);
            let removed = set![actor];
            assert(post.parked =~= pre.parked.remove_keys(removed));
            assert(pre.heads[head].members.difference(removed) =~= pre.heads[head].members.remove(actor));
            assert(pre.heads[head].members == members);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, members.remove(actor))));
            certify_roster_change(pre, post, head, selector, removed, None);
        }

        #[inductive(grant_batch)]
        fn grant_batch_inductive(pre: Self, post: Self, head: nat, selector: InstanceId, ids: Set<nat>, phase: ActorPhase) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert forall|id: nat| #[trigger] post.actors.dom().contains(id) implies {
                if ids.contains(id) {
                    post.actors[id] == phase
                        && post.parked.get(id).is_none()
                } else {
                    post.actors[id] == pre.actors[id] && post.parked.get(id) == pre.parked.get(id)
                }
            } by {}
            assert(pre.heads[head].members == ids);
            assert(pre.heads[head].members.difference(ids) =~= Set::<nat>::empty());
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, Set::empty())));
            certify_roster_change(pre, post, head, selector, ids, None);
        }

        #[inductive(remove_ready)]
        fn remove_ready_inductive(pre: Self, post: Self, actor: nat, head: nat, selector: InstanceId, members: Set<nat>, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
            assert(post.heads.dom() =~= pre.heads.dom());
            assert(pre.parked[actor] == head);
            let removed = set![actor];
            assert(post.parked =~= pre.parked.remove_keys(removed));
            assert(pre.heads[head].members.difference(removed) =~= pre.heads[head].members.remove(actor));
            assert(pre.heads[head].members == members);
            assert(post.heads =~= pre.heads.insert(head, HeadRosterValue::bound(selector, members.remove(actor))));
            certify_roster_change(pre, post, head, selector, removed, None);
        }

        #[inductive(checkout)]
        fn checkout_inductive(pre: Self, post: Self, actor: nat, pending: InstanceId, member: MemberId, slot: u32) {
            assert(post.actors.dom() =~= pre.actors.dom());
        }

        #[inductive(take_detached)]
        fn take_detached_inductive(pre: Self, post: Self, actor: nat, head: nat, selector: InstanceId, revision: nat, slot: u32) {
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
pub(in crate::pool::banked_lifo) type HeadRoster = slot_actors::heads;

pub(in crate::pool::banked_lifo) open spec fn fresh_permits(catalog: SlotActorCatalog, permits: SlotActorPermits) -> bool {
    let domain = Set::<nat>::range(0, catalog.capacity() as nat);
    &&& permits.0.instance_id() == catalog.id() && permits.1.instance_id() == catalog.id()
    &&& permits.0.dom() == domain && permits.1.dom() == domain
    &&& forall|id: nat| #[trigger] permits.0.dom().contains(id) ==> permits.0.map()[id] == ActorPhase::Outside(id as u32)
    &&& forall|id: nat| #[trigger] permits.1.dom().contains(id) ==> permits.1.map()[id].is_none()
}

pub(in crate::pool::banked_lifo) type HeadActorState = (SlotActorCatalog, HeadActors, HeadRoster);

pub(in crate::pool) tracked struct InitialHeadActors {
    tracked state: HeadActorState,
}

impl InitialHeadActors {
    pub(in crate::pool::banked_lifo) closed spec fn capacity(self) -> u32 { self.state.0.capacity() }

    pub(in crate::pool) closed spec fn bound(self, catalog: InstanceId, ordinal: nat, selector: InstanceId, size: nat) -> bool {
        &&& self.state.0.id() == catalog
        &&& registered_roster(self.state.0, ordinal, selector, self.state.1, self.state.2)
        &&& self.state.1.dom().len() == size
    }

    pub(in crate::pool) closed spec fn members(self) -> Set<nat> { self.state.1.dom() }

    pub(in crate::pool) closed spec fn available_actor(self, id: nat) -> (SlotActor, RawActorRight) { self.state.1[id] }

    pub(in crate::pool) proof fn project_available(
        tracked &self, catalog: InstanceId, ordinal: nat, selector: InstanceId, size: nat, actor: nat,
    )
        requires self.bound(catalog, ordinal, selector, size), self.members().contains(actor),
        ensures
            self.available_actor(actor).0.instance_id() == catalog,
            self.available_actor(actor).0.key() == actor,
            self.available_actor(actor).0.value() == ActorPhase::Available(ordinal),
            self.available_actor(actor).1.instance_id() == catalog,
            self.available_actor(actor).1.key() == actor,
            self.available_actor(actor).1.value().is_none(),
    {}

    pub(in crate::pool::banked_lifo) proof fn new(
        tracked catalog: &SlotActorCatalog, ordinal: nat, selector: InstanceId,
        tracked actors: HeadActors, tracked ticket: HeadRoster,
    ) -> (tracked initial: Self)
        requires registered_roster(*catalog, ordinal, selector, actors, ticket),
        ensures initial.bound(catalog.id(), ordinal, selector, actors.dom().len()), initial.capacity() == catalog.capacity(), initial.members() == actors.dom(),
    {
        Self { state: (catalog.clone(), actors, ticket) }
    }

    pub(in crate::pool::banked_lifo) proof fn into_state(tracked self, catalog: InstanceId, ordinal: nat, selector: InstanceId, size: nat)
        -> (tracked state: HeadActorState)
        requires self.bound(catalog, ordinal, selector, size),
        ensures
            state.0.id() == catalog, state.0.capacity() == self.capacity(),
            registered_roster(state.0, ordinal, selector, state.1, state.2),
            state.1.dom().len() == size,
    {
        self.state
        requires self.bound(catalog, ordinal, selector, size), self.members().contains(actor),
    }
}

pub(in crate::pool) tracked struct RosterStartup {
    tracked heads: HeadPermitMap,
    tracked census: ParkedActors,
}

impl RosterStartup {
    pub(in crate::pool) closed spec fn catalog(self) -> InstanceId { self.heads.instance_id() }

    pub(in crate::pool) closed spec fn pending(self) -> Set<nat> { self.heads.dom() }

    pub(in crate::pool::banked_lifo) closed spec fn parked(self) -> Map<nat, nat> { self.census.value() }

    pub(in crate::pool) closed spec fn unbound(self) -> bool {
        &&& self.census.instance_id() == self.catalog()
        &&& forall|ordinal: nat| #[trigger] self.pending().contains(ordinal) ==>
            self.heads.map()[ordinal] == HeadRosterValue::unbound()
    }

    pub(in crate::pool::banked_lifo) proof fn new(
        tracked heads: HeadPermitMap, tracked census: ParkedActors, catalog: SlotActorCatalog,
    ) -> (tracked startup: Self)
        requires
            heads.instance_id() == catalog.id(), census.instance_id() == catalog.id(),
            heads.map() == Map::new(Set::<nat>::range(0, catalog.head_count()), |_ordinal: nat| HeadRosterValue::unbound()),
            census.value() == Map::<nat, nat>::empty(),
        ensures
            startup.unbound(), startup.catalog() == catalog.id(),
            startup.pending() == Set::<nat>::range(0, catalog.head_count()),
            startup.parked().is_empty(),
    {
        Self { heads, census }
    }

    pub(in crate::pool::banked_lifo) proof fn bind(
        tracked &mut self, tracked catalog: &SlotActorCatalog, ordinal: nat, selector: InstanceId,
    ) -> (tracked right: HeadRoster)
        requires old(self).unbound(), old(self).catalog() == catalog.id(), old(self).pending().contains(ordinal),
        ensures
            final(self).unbound(), final(self).catalog() == old(self).catalog(),
            final(self).pending() == old(self).pending().remove(ordinal), final(self).parked() == old(self).parked(),
            right.instance_id() == catalog.id() && right.key() == ordinal,
            right.value() == HeadRosterValue::bound(selector, Set::empty()),
    {
        let tracked right = self.heads.remove(ordinal);
        catalog.bind_head(ordinal, selector, right)
    }

    pub(in crate::pool::banked_lifo) proof fn install(
        tracked &mut self, tracked catalog: &SlotActorCatalog, ordinal: nat, selector: InstanceId,
        tracked permits: Option<SlotActorPermits>,
    ) -> (tracked parked: (HeadActors, HeadRoster))
        requires
            old(self).unbound(), old(self).catalog() == catalog.id(), old(self).pending().contains(ordinal),
            permits.is_some() ==> fresh_permits(*catalog, permits.unwrap()),
        ensures
            final(self).unbound(), final(self).catalog() == catalog.id(),
            final(self).pending() == old(self).pending().remove(ordinal),
            registered_roster(*catalog, ordinal, selector, parked.0, parked.1),
            parked.0.dom() == if permits.is_some() { Set::<nat>::range(0, catalog.capacity() as nat) }
                else { Set::<nat>::empty() },
    {
        let tracked ticket = self.bind(catalog, ordinal, selector);
        if permits.is_some() {
            let tracked (actors, rights) = permits.tracked_unwrap();
            catalog.park_initial_actors(ordinal, selector, actors.into_map(), rights.into_map(), ticket, &mut self.census)
        } else {
            (Map::tracked_empty(), ticket)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn finalize(
        tracked self, tracked catalog: SlotActorCatalog, namespace: int,
    ) -> (tracked roster: RosterInvariant)
        requires self.unbound(), self.catalog() == catalog.id(), self.pending().is_empty(),
        ensures roster.constant() == (catalog.id(), catalog.capacity()), roster.namespace() == namespace,
    {
        RosterPred::initialize(catalog, self.census, namespace)
    }
}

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

pub open spec fn members_of(
    census: Map<nat, nat>, head: nat,
) -> Set<nat> {
    census.dom().filter(|id: nat| census[id] == head)
}

proof fn certify_roster_change(
    pre: slot_actors::State, post: slot_actors::State, head: nat, selector: InstanceId,
    removed: Set<nat>, inserted: Option<nat>,
)
    requires
        pre.head_rosters(), post.head_count == pre.head_count, pre.heads.dom().contains(head),
        removed.subset_of(pre.heads[head].members),
        inserted.is_some() ==> !pre.parked.dom().contains(inserted.unwrap()),
        post.parked == if inserted.is_some() { pre.parked.remove_keys(removed).insert(inserted.unwrap(), head) }
            else { pre.parked.remove_keys(removed) },
        post.heads == pre.heads.insert(head, HeadRosterValue::bound(selector,
            if inserted.is_some() { pre.heads[head].members.difference(removed).insert(inserted.unwrap()) }
            else { pre.heads[head].members.difference(removed) })),
    ensures post.head_rosters(),
{
    assert(post.heads.dom() =~= pre.heads.dom());
    assert(post.parked.values().subset_of(post.heads.dom())) by {
        assert forall|h: nat| #[trigger] post.parked.values().contains(h)
            implies post.heads.dom().contains(h) by {
            let id = choose|id: nat| post.parked.dom().contains(id) && #[trigger] post.parked[id] == h;
            if inserted == Some(id) {
                assert(h == head);
            } else {
                assert(pre.parked.dom().contains(id) && pre.parked[id] == h);
                assert(pre.parked.values().contains(h));
            }
        }
    }
    assert forall|h: nat| #[trigger] post.heads.dom().contains(h) implies {
        &&& post.heads[h].members == members_of(post.parked, h)
        &&& post.heads[h].selector.is_none() ==> post.heads[h].members.is_empty()
    } by {
        let before = members_of(pre.parked, h);
        let after = members_of(post.parked, h);
        if h == head {
            let remaining = before.difference(removed);
            if inserted.is_some() {
                assert(after =~= remaining.insert(inserted.unwrap()));
            } else {
                assert(after =~= remaining);
            }
        } else {
            assert(after =~= before) by {
                assert forall|id: nat| #[trigger] removed.contains(id) implies !before.contains(id) by {
                    assert(pre.heads[head].members.contains(id));
                    assert(members_of(pre.parked, head).contains(id));
                }
            }
        }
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
        tracked &self, head: nat, selector: InstanceId, pending: InstanceId, member: MemberId,
        tracked parked: &mut HeadActors, tracked ticket: HeadRoster, tracked census: &mut ParkedActors,
    ) -> (tracked result: (SlotActor, RawActorRight, HeadRoster))
        requires
            registered_roster(*self, head, selector, *old(parked), ticket), !old(parked).dom().is_empty(),
            old(census).instance_id() == self.id(),
        ensures
            roster_matches(*self, head, *final(parked), *final(census)),
            registered_roster(*self, head, selector, *final(parked), result.2),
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
        let ghost members = parked.dom();
        let tracked (actor, idle) = self.take_available(head, parked);
        let tracked (Tracked(granted), Tracked(next)) = self.grant_pop(actor.key(), head, selector, members, pending, member, actor, census, ticket);
        self.project_roster(head, selector, *parked, &next, census);
        (granted, idle, next)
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
        tracked &self, head: nat, selector: InstanceId, pending: InstanceId, tracked parked: HeadActors, tracked ticket: HeadRoster, tracked census: &mut ParkedActors,
    ) -> (tracked drained: (HeadActors, HeadRoster))
        requires
            registered_roster(*self, head, selector, parked, ticket), old(census).instance_id() == self.id(),
        ensures
            actors_held_in(*self, ActorPhase::Admitted(pending, MemberId::Drain), drained.0),
            drained.0.dom() == parked.dom(),
            drained.1.instance_id() == self.id() && drained.1.key() == head,
            drained.1.value() == HeadRosterValue::bound(selector, Set::empty()),
            final(census).instance_id() == self.id(),
            final(census).value() == old(census).value().remove_keys(parked.dom()),
            forall|id: nat| #[trigger] parked.dom().contains(id) ==> drained.0[id].1 == parked[id].1,
    {
        self.withdraw_batch(head, selector, ActorPhase::Admitted(pending, MemberId::Drain), parked, ticket, census)
    }

    pub(in crate::pool::banked_lifo) proof fn withdraw_batch(
        tracked &self, head: nat, selector: InstanceId, phase: ActorPhase, tracked parked: HeadActors, tracked ticket: HeadRoster, tracked census: &mut ParkedActors,
    ) -> (tracked drained: (HeadActors, HeadRoster))
        requires
            registered_roster(*self, head, selector, parked, ticket), old(census).instance_id() == self.id(),
            match phase {
                ActorPhase::Admitted(_, MemberId::Drain) => true,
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

mod head_custody {
    use super::HeadActorState;
    use verus_state_machines_macros::tokenized_state_machine;
    use vstd::prelude::*;

    euhedral_weak_memory::objective_tokens!(head_actor_storage { Instance, state });

    tokenized_state_machine! {
        head_actor_storage {
            fields {
                #[sharding(variable)]
                pub state: Option<HeadActorState>,
                #[sharding(storage_option)]
                pub held: Option<HeadActorState>,
            }

            #[invariant]
            pub fn exact_roster(&self) -> bool { self.held == self.state }

            init! {
                initialize(roster: HeadActorState) {
                    init state = Some(roster);
                    init held = Some(roster);
                }
            }

            transition! {
                take(roster: HeadActorState) {
                    require(pre.state == Some(roster));
                    withdraw held -= Some(roster);
                    update state = None;
                }
            }

            transition! {
                put(roster: HeadActorState) {
                    require(pre.state.is_none());
                    deposit held += Some(roster);
                    update state = Some(roster);
                }
            }

            #[inductive(initialize)]
            fn initialize_inductive(post: Self, roster: HeadActorState) {}

            #[inductive(take)]
            fn take_inductive(pre: Self, post: Self, roster: HeadActorState) {}

            #[inductive(put)]
            fn put_inductive(pre: Self, post: Self, roster: HeadActorState) {}
        }
    }
}

pub(in crate::pool::banked_lifo) use head_custody::head_actor_storage;
