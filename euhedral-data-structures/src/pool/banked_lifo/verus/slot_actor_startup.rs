// verus: proven
//! Initial actor custody and one-time selector registration.

use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::slot_actor_roster::{
    HeadActorState, RosterAccess, RosterInvariant, RosterPred, records_order, registered_roster,
};
use super::slot_actors::{
    ActorPhase, HeadActors, HeadRoster, HeadRosterValue, ParkedActors, RawActorRight, SlotActor,
    SlotActorCatalog, slot_actors,
};
use super::{HeadPermitMap, SlotActorPermits};

verus! {

pub(in crate::pool::banked_lifo) open spec fn fresh_permits(catalog: SlotActorCatalog, permits: SlotActorPermits) -> bool {
    let domain = Set::<nat>::range(0, catalog.capacity() as nat);
    &&& permits.0.instance_id() == catalog.id() && permits.1.instance_id() == catalog.id()
    &&& permits.0.dom() == domain && permits.1.dom() == domain
    &&& forall|id: nat| #[trigger] permits.0.dom().contains(id) ==> permits.0.map()[id] == ActorPhase::Outside(id as u32)
    &&& forall|id: nat| #[trigger] permits.1.dom().contains(id) ==> permits.1.map()[id].is_none()
}

pub(in crate::pool) tracked struct InitialHeadActors {
    tracked state: HeadActorState,
    tracked closure: slot_actors::closures,
}

impl InitialHeadActors {
    pub(in crate::pool::banked_lifo) closed spec fn capacity(self) -> u32 { self.state.0.capacity() }

    pub(in crate::pool) closed spec fn bound(self, catalog: InstanceId, ordinal: nat, selector: InstanceId, size: nat) -> bool {
        &&& self.state.0.id() == catalog
        &&& self.closure.instance_id() == catalog
        &&& self.closure.key() == ordinal
        &&& self.closure.value().is_none()
        &&& registered_roster(self.state.0, ordinal, selector, self.state.1, self.state.2)
        &&& self.state.1.dom().len() == size
        &&& records_order(self.state, ordinal, self.order())
    }

    pub(in crate::pool) closed spec fn order(self) -> Seq<u32> { self.state.3.value() }

    pub(in crate::pool) closed spec fn members(self) -> Set<nat> { self.state.1.dom() }

    pub(in crate::pool) closed spec fn available_actor(self, id: nat) -> (SlotActor, RawActorRight) { self.state.1[id] }

    pub(in crate::pool) proof fn project_available(
        &self, catalog: InstanceId, ordinal: nat, selector: InstanceId, size: nat, actor: nat,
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
        tracked actors: HeadActors, tracked ticket: HeadRoster, tracked order: slot_actors::orders,
        tracked closure: slot_actors::closures,
    ) -> (tracked initial: Self)
        requires registered_roster(*catalog, ordinal, selector, actors, ticket),
            order.instance_id() == catalog.id(), order.key() == ordinal,
            closure.instance_id() == catalog.id(), closure.key() == ordinal, closure.value().is_none(),
        ensures initial.order() == order.value(),
            initial.bound(catalog.id(), ordinal, selector, actors.dom().len()), initial.capacity() == catalog.capacity(), initial.members() == actors.dom(),
    {
        Self { state: (catalog.clone(), actors, ticket, order), closure }
    }

    pub(in crate::pool::banked_lifo) proof fn into_state(tracked self, catalog: InstanceId, ordinal: nat, selector: InstanceId, size: nat)
        -> (tracked result: (HeadActorState, slot_actors::closures))
        requires self.bound(catalog, ordinal, selector, size),
        ensures
            result.1.instance_id() == catalog, result.1.key() == ordinal, result.1.value().is_none(),
            result.0.0.id() == catalog, result.0.0.capacity() == self.capacity(),
            registered_roster(result.0.0, ordinal, selector, result.0.1, result.0.2),
            result.0.1.dom().len() == size, records_order(result.0, ordinal, self.order()),
    {
        (self.state, self.closure)
    }
}

pub(in crate::pool) tracked struct RosterStartup {
    tracked heads: HeadPermitMap,
    tracked orders: Map<nat, slot_actors::orders>,
    tracked census: ParkedActors,
    tracked access: RosterAccess,
}

impl RosterStartup {
    pub(in crate::pool) closed spec fn catalog(self) -> InstanceId { self.heads.instance_id() }

    pub(in crate::pool) closed spec fn pending(self) -> Set<nat> { self.heads.dom() }

    pub(in crate::pool::banked_lifo) closed spec fn parked(self) -> Map<nat, nat> { self.census.value() }

    pub(in crate::pool) closed spec fn access_state(self) -> RosterAccess { self.access }

    pub(in crate::pool) closed spec fn unbound(self) -> bool {
        &&& self.census.instance_id() == self.catalog()
        &&& self.orders.dom() == self.pending()
        &&& self.access.valid() && self.access.private() && self.access.id() == self.catalog()
        &&& forall|ordinal: nat| #[trigger] self.pending().contains(ordinal) ==> {
            &&& self.heads.map()[ordinal] == HeadRosterValue::unbound()
            &&& self.orders[ordinal].instance_id() == self.catalog()
            &&& self.orders[ordinal].key() == ordinal && self.orders[ordinal].value().len() == 0
            &&& self.access.counts().dom().contains(ordinal)
            &&& self.access.count(ordinal) == 0
        }
    }

    pub(in crate::pool::banked_lifo) proof fn new(
        tracked heads: HeadPermitMap, tracked census: ParkedActors,
        tracked private_count: Option<slot_actors::private_count>, tracked catalog: SlotActorCatalog,
        tracked orders: Map<nat, slot_actors::orders>,
        tracked private_order: Option<slot_actors::private_order>,
    ) -> (tracked startup: Self)
        requires
            heads.instance_id() == catalog.id(), census.instance_id() == catalog.id(),
            orders.dom() == heads.dom(), private_order.is_some(),
            private_order.unwrap().instance_id() == catalog.id(),
            forall|ordinal: nat| #[trigger] orders.dom().contains(ordinal) ==> {
                &&& orders[ordinal].instance_id() == catalog.id()
                &&& orders[ordinal].key() == ordinal && orders[ordinal].value().len() == 0
            },
            heads.map() == Map::new(Set::<nat>::range(0, catalog.head_count()), |_ordinal: nat| HeadRosterValue::unbound()),
            census.value() == Map::<nat, nat>::empty(),
            private_count.is_some(),
            private_count.unwrap().instance_id() == catalog.id(),
            private_count.unwrap().value() == Map::new(Set::<nat>::range(0, catalog.head_count()), |_ordinal: nat| 0nat),
        ensures
            startup.unbound(), startup.catalog() == catalog.id(),
            startup.pending() == Set::<nat>::range(0, catalog.head_count()),
            startup.parked().is_empty(),
            startup.access_state().valid(), startup.access_state().private(),
            startup.access_state().id() == catalog.id(),
            startup.access_state().head_count() == catalog.head_count(),
            forall|ordinal: nat| ordinal < catalog.head_count() ==> #[trigger] startup.access_state().count(ordinal) == 0,
    {
        let tracked access = RosterAccess::start(catalog, private_count, private_order);
        Self { heads, census, access, orders }
    }

    pub(in crate::pool::banked_lifo) proof fn bind(
        tracked &mut self, tracked catalog: &SlotActorCatalog, ordinal: nat, selector: InstanceId, full: bool,
    ) -> (tracked result: (HeadRoster, slot_actors::orders, slot_actors::closures, slot_actors::seeds))
        requires old(self).unbound(), old(self).catalog() == catalog.id(), old(self).pending().contains(ordinal),
            full ==> ordinal == 0,
        ensures
            final(self).unbound(), final(self).catalog() == old(self).catalog(),
            final(self).pending() == old(self).pending().remove(ordinal), final(self).parked() == old(self).parked(),
            final(self).access_state() == old(self).access_state(),
            result.0.instance_id() == catalog.id() && result.0.key() == ordinal,
            result.1.instance_id() == catalog.id() && result.1.key() == ordinal,
            result.1.value().len() == 0,
            result.2.instance_id() == catalog.id(), result.2.key() == ordinal, result.2.value().is_none(),
            result.0.value() == HeadRosterValue::bound(0, selector, Set::empty()),
            result.3.instance_id() == catalog.id(), result.3.count() == if full { catalog.capacity() as nat } else { 0nat },
    {
        let tracked right = self.heads.remove(ordinal);
        let tracked (Tracked(head), Tracked(closure), Tracked(seeds)) = catalog.bind_head(ordinal, selector, full, right);
        (head, self.orders.tracked_remove(ordinal), closure, seeds)
    }

    pub(in crate::pool::banked_lifo) proof fn install(
        tracked &mut self, tracked catalog: &SlotActorCatalog, ordinal: nat, selector: InstanceId,
        tracked permits: Option<SlotActorPermits>, initial: Seq<u32>,
    ) -> (tracked parked: (HeadActors, HeadRoster, slot_actors::orders, slot_actors::closures))
        requires
            old(self).unbound(), old(self).catalog() == catalog.id(), old(self).pending().contains(ordinal),
            permits.is_some() ==> fresh_permits(*catalog, permits.unwrap()),
            permits.is_some() ==> ordinal == 0,
            initial.len() == if permits.is_some() { catalog.capacity() as nat } else { 0nat },
        ensures
            final(self).unbound(), final(self).catalog() == old(self).catalog(),
            final(self).pending() == old(self).pending().remove(ordinal),
            final(self).access_state().order(ordinal) == initial,
            old(self).access_state().advanced(final(self).access_state(), ordinal,
                if permits.is_some() { catalog.capacity() as int } else { 0int }),
            registered_roster(*catalog, ordinal, selector, parked.0, parked.1),
            parked.3.instance_id() == catalog.id(), parked.3.key() == ordinal, parked.3.value().is_none(),
            parked.2.instance_id() == catalog.id(), parked.2.key() == ordinal, parked.2.value() == initial,
            parked.0.dom() == if permits.is_some() { Set::<nat>::range(0, catalog.capacity() as nat) }
                else { Set::<nat>::empty() },
    {
        let tracked (ticket, order, closure, seeds) = self.bind(catalog, ordinal, selector, permits.is_some());
        let tracked recorded = self.access.record_order(ordinal, order, initial, 0);
        if initial.len() == 1 {
            assert(initial.drop_first() =~= order.value());
        }
        if permits.is_some() {
            let tracked (actors, rights) = permits.tracked_unwrap();
            vstd::set_lib::range_set_properties(0nat, catalog.capacity() as nat);
            let tracked res = catalog.park_initial_actors(seeds, ordinal, selector, actors.into_map(), rights.into_map(), ticket, &mut self.census, &mut self.access);
            vstd::set_lib::range_set_properties(0nat, catalog.capacity() as nat);
            (res.0, res.1, recorded, closure)
        } else {
            assert(self.access.counts().insert(ordinal, 0nat) =~= self.access.counts());
            (Map::tracked_empty(), ticket, recorded, closure)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn finalize(
        tracked self, tracked catalog: SlotActorCatalog, namespace: int,
    ) -> (tracked roster: (RosterInvariant, RosterAccess))
        requires self.unbound(), self.catalog() == catalog.id(), self.pending().is_empty(),
        ensures
            roster.0.constant() == (catalog.id(), catalog.capacity()), roster.0.namespace() == namespace,
            roster.1 == self.access_state(),
    {
        (RosterPred::initialize(catalog, self.census, namespace), self.access)
    }
}

} // verus!
