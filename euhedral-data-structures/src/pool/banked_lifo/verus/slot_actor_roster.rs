// verus: proven
//! Head roster ownership transitions backed by the slot actor catalog.

use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::invariant::InvariantPredicate;
use vstd::modes::tracked_swap;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::backings::{MemberId, MemberKey};
use super::slot_actors::{
    ActorPhase, Balance, EnrolledActors, HeadActors, HeadRoster, HeadRosterValue, OrderObservation,
    ParkedActors, RawActorRight, SlotActor, SlotActorCatalog, add, adjust, members_of, slot_actors,
};
use super::{ActorPermitMap, UniqueKeyValueToken};

verus! {

pub(in crate::pool::banked_lifo) type HeadActorState = (SlotActorCatalog, HeadActors, HeadRoster, slot_actors::orders);

pub(in crate::pool::banked_lifo) open spec fn records_order(
    actor: HeadActorState, head: nat, order: Seq<u32>,
) -> bool {
    &&& actor.3.instance_id() == actor.0.id() && actor.3.key() == head
    &&& actor.3.value() == order
}

pub(in crate::pool) type RosterState = (SlotActorCatalog, ParkedActors);
pub(in crate::pool) type RosterInvariant = ObjectiveInvariant<(InstanceId, u32), RosterState, RosterPred>;

pub(in crate::pool) tracked struct RosterAccess {
    tracked instance: SlotActorCatalog,
    tracked private: Option<slot_actors::private_count>,
    tracked orders: Option<slot_actors::private_order>,
    tracked shared: Option<slot_actors::shared_access>,
    tracked worker: Option<slot_actors::workers>,
    tracked seen: Option<slot_actors::last_seen>,
}

/// The last outstanding participant must return its own linear ledger to join.
pub(in crate::pool) tracked struct RosterGroup {
    tracked instance: SlotActorCatalog,
    tracked token: slot_actors::group,
    tracked joined: slot_actors::joined_order,
}

impl RosterGroup {
    pub(in crate::pool) closed spec fn id(self) -> InstanceId { self.instance.id() }

    pub(in crate::pool) closed spec fn head_count(self) -> nat { self.instance.head_count() }

    pub(in crate::pool) closed spec fn valid(self) -> bool {
        self.token.instance_id() == self.id() && self.joined.instance_id() == self.id()
    }

    pub(in crate::pool) closed spec fn observation(self) -> OrderObservation { self.joined.value() }

    pub(in crate::pool) closed spec fn active(self) -> nat { self.token.value().0 }

    pub(in crate::pool) closed spec fn balance(self) -> Balance<nat> { self.token.value().1 }

    pub(in crate::pool) proof fn start(tracked source: RosterAccess) -> (tracked group: Self)
        requires source.valid(), source.private(),
        ensures
            group.valid(), group.active() == 0, group.id() == source.id(),
            group.head_count() == source.head_count(),
            group.observation() == (OrderObservation { edits: 0, revision: 0, checked: 0, reserved_prefix: 0, orders: source.orders(), prior: source.orders(), author: 0 }),
            forall|head: nat| head < source.head_count() ==> #[trigger] group.balance()(head) == source.count(head),
    {
        let tracked RosterAccess { instance, private, orders, .. } = source;
        let tracked counts = private.tracked_unwrap();
        let tracked (Tracked(token), Tracked(joined)) = instance.start_scope(counts.value(), counts, orders.tracked_unwrap());
        Self { instance, token, joined }
    }

    pub(in crate::pool) proof fn fork(tracked self) -> (tracked pair: (Self, RosterAccess))
        requires self.valid(),
        ensures
            pair.0.valid(), pair.0.id() == self.id(), pair.0.head_count() == self.head_count(),
            pair.0.active() == self.active() + 1, pair.0.balance() == self.balance(),
            pair.1.valid(), pair.1.scoped(), !pair.1.private(),
            pair.1.id() == self.id(), pair.1.head_count() == self.head_count(),
            pair.1.participant() == self.active(),
            pair.0.observation() == self.observation(),
            pair.1.observation() == self.observation().fork(),
            forall|head: nat| #[trigger] pair.1.changes()(head) == 0,
    {
        let tracked Self { instance, token, joined } = self;
        let tracked (Tracked(token), Tracked(worker), Tracked(seen)) =
            instance.fork_scope(token.value().0, token.value().1, joined.value(), token, &joined);
        let tracked participant = RosterAccess {
            instance: instance.clone(), private: None, orders: None, shared: None, worker: Some(worker), seen: Some(seen),
        };
        (Self { instance, token, joined }, participant)
    }

    pub(in crate::pool) proof fn join(tracked self, tracked participant: RosterAccess) -> (tracked next: Self)
        requires
            self.valid(), participant.valid(), participant.scoped(),
            participant.id() == self.id(), participant.participant() + 1 == self.active(),
        ensures
            next.valid(), next.id() == self.id(), next.head_count() == self.head_count(),
            next.active() + 1 == self.active(),
            next.balance() == add(self.balance(), participant.changes()),
            next.observation() == self.observation().join(participant.observation()),
            self.observation().compatible(participant.observation()),
    {
        let tracked Self { instance, token, joined } = self;
        let tracked worker = participant.worker.tracked_unwrap();
        let tracked seen = participant.seen.tracked_unwrap();
        let tracked (Tracked(token), Tracked(joined)) = instance.join_scope(
            worker.key(), token.value().1, worker.value(), joined.value(), seen.value(), token, worker, seen, joined,
        );
        Self { instance, token, joined }
    }

    pub(in crate::pool) proof fn finish(tracked self) -> (tracked access: RosterAccess)
        requires self.valid(), self.active() == 0,
        ensures
            access.valid(), access.private(), access.id() == self.id(),
            access.head_count() == self.head_count(),
            self.observation().revision == self.observation().edits,
            self.observation().checked == self.observation().revision,
            access.orders() == self.observation().orders,
            forall|head: nat| head < self.head_count() ==>
                #[trigger] access.count(head) == self.balance()(head) as nat,
    {
        let tracked Self { instance, token, joined } = self;
        let tracked (Tracked(counts), _, Tracked(orders)) = instance.finish_scope(token.value().1, joined.value(), token, joined);
        RosterAccess::start(instance, Some(counts), Some(orders))
    }
}

impl RosterAccess {
    pub(in crate::pool) closed spec fn has_worker(self) -> bool { self.worker.is_some() }

    pub(in crate::pool) open spec fn scoped(self) -> bool { !self.private() && self.has_worker() }

    pub(in crate::pool) closed spec fn participant(self) -> nat { self.worker.unwrap().key() }

    pub(in crate::pool) closed spec fn observation(self) -> OrderObservation { self.seen.unwrap().value() }

    /// Transfer knowledge of a completed operation without transferring its
    /// change count or restricting either participant's right to proceed.
    pub(in crate::pool) proof fn follow(tracked &mut self, tracked other: &Self)
        requires
            old(self).valid(), old(self).scoped(), other.valid(), other.scoped(),
            old(self).id() == other.id(), old(self).participant() != other.participant(),
            old(self).observation().revision <= other.observation().revision,
        ensures
            old(self).same_mode(*final(self)), old(self).changes() == final(self).changes(),
            final(self).observation() == old(self).observation().after(other.observation()),
    {
        let tracked mut taken = None;
        tracked_swap(&mut taken, &mut self.seen);
        let tracked seen = taken.tracked_unwrap();
        let tracked newer = other.seen.tracked_borrow();
        self.seen = Some(self.instance.follow_order(
            seen.key(), seen.value(), newer.key(), newer.value(), seen, newer,
        ));
    }

    pub(in crate::pool) closed spec fn changes(self) -> Balance<nat> { self.worker.unwrap().value() }

    pub(in crate::pool) closed spec fn private(self) -> bool { self.private.is_some() }

    pub(in crate::pool) closed spec fn id(self) -> InstanceId { self.instance.id() }

    pub(in crate::pool) closed spec fn head_count(self) -> nat { self.instance.head_count() }

    pub(in crate::pool) closed spec fn valid(self) -> bool {
        &&& self.seen.is_some() == self.worker.is_some()
        &&& self.seen.is_some() ==> {
            &&& self.seen.unwrap().instance_id() == self.id()
            &&& self.seen.unwrap().key() == self.participant()
        }
        &&& self.orders.is_some() == self.private.is_some()
        &&& self.orders.is_some() ==> self.orders.unwrap().instance_id() == self.id()
        &&& self.private.is_some() == (self.shared.is_none() && self.worker.is_none())
        &&& self.worker.is_some() ==> self.shared.is_none() && self.worker.unwrap().instance_id() == self.id()
        &&& self.private.is_some() ==> {
            let token = self.private.unwrap();
            &&& token.instance_id() == self.id()
            &&& token.value().dom() == Set::<nat>::range(0, self.head_count())
        }
        &&& self.shared.is_some() ==> self.shared.unwrap().instance_id() == self.id()
    }

    pub(in crate::pool) proof fn sample_worker(
        tracked &self, head: nat, tracked done: &slot_actors::invocations,
        tracked pending: &slot_actors::invocations, tracked catalog: &SlotActorCatalog,
    ) -> (tracked sample: slot_actors::observations)
        requires
            self.valid(), self.scoped(), self.id() == catalog.id(),
            done.instance_id() == self.id(), pending.instance_id() == self.id(),
            done.value().result.is_some(), pending.value().result.is_none(),
        ensures
            sample.instance_id() == self.id(),
            sample.element().0.get(done.key()) == Some(done.value()),
            sample.element().0.get(pending.key()) == Some(pending.value()),
            ({
                let counts = sample.totals(*catalog);
                &&& counts.bounded() && counts.unfinished > 0 && counts.returned > 0
                &&& counts.published >= self.changes()(head)
            }),
    {
        done.with_pending(catalog, pending, head, self.worker.tracked_borrow())
    }

    pub(in crate::pool) proof fn occupied(
        tracked &self, head: nat,
    ) -> (counts: super::slot_actors::TransferCounts)
        requires self.valid(), self.private(), head < self.head_count(),
        ensures counts.bounded(), counts.withdrawn + self.count(head) <= counts.published,
    {
        self.instance.occupied(head, self.private.tracked_borrow())
    }

    pub(in crate::pool) closed spec fn counts(self) -> Map<nat, nat> {
        self.private.unwrap().value()
    }

    pub(in crate::pool) open spec fn count(self, head: nat) -> nat
        recommends self.private(), head < self.head_count(),
    {
        self.counts()[head]
    }

    pub(in crate::pool) closed spec fn orders(self) -> Map<nat, Seq<u32>> {
        self.orders.unwrap().value()
    }

    pub(in crate::pool) open spec fn order(self, head: nat) -> Seq<u32> {
        self.orders()[head]
    }

    pub(in crate::pool::banked_lifo) proof fn observe_order(
        tracked &self, head: nat, tracked stored: &slot_actors::orders,
    )
        requires self.valid(), self.private(), stored.instance_id() == self.id(), stored.key() == head,
        ensures self.orders().dom().contains(head), self.order(head) == stored.value(),
    {
        self.instance.order_agrees(head, self.orders(), stored.value(), stored, self.orders.tracked_borrow());
    }

    pub(in crate::pool) open spec fn after_empty(self, next: Self, head: nat) -> bool {
        &&& self.same_mode(next)
        &&& !self.scoped() ==> next == self
        &&& self.private() ==> self.count(head) == 0
        &&& self.scoped() ==> {
            &&& self.changes() == next.changes()
            &&& self.observation().observed_empty(next.observation(), head)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn sample_empty(
        tracked &mut self, head: nat, tracked stored: &slot_actors::orders,
    )
        requires
            old(self).valid(), old(self).scoped(),
            stored.instance_id() == old(self).id(), stored.key() == head, stored.value().len() == 0,
        ensures old(self).after_empty(*final(self), head),
    {
        let tracked mut taken = None;
        tracked_swap(&mut taken, &mut self.seen);
        let tracked seen = taken.tracked_unwrap();
        let tracked (_, _, Tracked(next), _) = self.instance.sample_empty(
            head, stored.value(), seen.key(), seen.value(), stored, seen,
        );
        self.seen = Some(next);
    }

    pub(in crate::pool::banked_lifo) proof fn inspect_order(
        tracked &mut self, head: nat, tracked stored: &slot_actors::orders,
    )
        requires
            old(self).valid(), old(self).scoped(),
            stored.instance_id() == old(self).id(), stored.key() == head,
        ensures
            old(self).same_mode(*final(self)), old(self).changes() == final(self).changes(),
            ({
                let checked = final(self).observation().checked;
                let seen = old(self).observation();
                &&& seen.revision <= checked
                &&& final(self).observation() == (OrderObservation { checked, ..seen })
                &&& seen.revision == checked ==> seen.orders[head] == stored.value()
            }),
    {
        let tracked mut taken = None;
        tracked_swap(&mut taken, &mut self.seen);
        let tracked seen = taken.tracked_unwrap();
        let tracked (_, _, Tracked(next), _) = self.instance.inspect_order(
            head, stored.value(), seen.key(), seen.value(), stored, seen,
        );
        self.seen = Some(next);
    }

    pub(in crate::pool::banked_lifo) proof fn record_order(
        tracked &mut self, head: nat, tracked stored: slot_actors::orders, order: Seq<u32>, reserved_prefix: nat,
    ) -> (tracked next: slot_actors::orders)
        requires
            old(self).valid(), stored.instance_id() == old(self).id(), stored.key() == head,
        ensures
            next.key() == head, next.instance_id() == old(self).id(), next.value() == order,
            old(self).same_mode(*final(self)),
            old(self).scoped() ==> old(self).changes() == final(self).changes(),
            old(self).scoped() ==> {
                let prior = old(self).observation();
                let observed = final(self).observation();
                &&& prior.edits + 1 == observed.edits
                &&& prior.revision < observed.revision
                &&& prior.checked < observed.revision == observed.checked
                &&& observed.author == old(self).participant()
                &&& observed.prior.dom().contains(head)
                &&& observed.prior[head] == stored.value()
                &&& observed.reserved_prefix == reserved_prefix
                &&& observed.orders == observed.prior.insert(head, order)
                &&& prior.revision + 1 == observed.revision ==> observed.prior == prior.orders
            },
            old(self).private() ==> {
                &&& old(self).orders().dom().contains(head)
                &&& old(self).order(head) == stored.value()
                &&& final(self).orders() == old(self).orders().insert(head, order)
                &&& final(self).counts() == old(self).counts()
            },
    {
        if self.private.is_some() {
            let tracked mut taken = None;
            tracked_swap(&mut taken, &mut self.orders);
            let tracked known = taken.tracked_unwrap();
            let tracked (Tracked(next), Tracked(orders)) = self.instance.edit_order_private(
                head, stored.value(), order, known.value(), stored, known,
            );
            self.orders = Some(orders);
            next
        } else if self.worker.is_some() {
            let tracked worker = self.worker.tracked_borrow();
            let tracked mut taken = None;
            tracked_swap(&mut taken, &mut self.seen);
            let tracked seen = taken.tracked_unwrap();
            let tracked (_, _, Tracked(next), _, Tracked(seen), _) = self.instance.edit_order_scoped(
                head, stored.value(), order, reserved_prefix, worker.key(), worker.value(), seen.value(), worker, stored, seen,
            );
            self.seen = Some(seen);
            next
        } else {
            self.instance.edit_order_shared(head, stored.value(), order, self.shared.tracked_borrow(), stored)
        }
    }

    pub(in crate::pool) open spec fn installed(self, next: Self, head: nat, slot: u32) -> bool {
        self.scoped() ==> self.observation().installed(next.observation(), head, slot, self.participant())
    }

    pub(in crate::pool) open spec fn advanced(self, next: Self, head: nat, change: int) -> bool {
        &&& self.counted(next, head, change)
        &&& self.scoped() && change < 0 ==>
            self.observation().withdrawn(next.observation(), head, (-change) as nat, self.participant())
        &&& self.private() ==> {
            let prior = self.order(head);
            let updated = next.order(head);
            &&& self.orders().dom().contains(head)
            &&& next.orders() == self.orders().insert(head, updated)
            &&& prior.len() == self.count(head) && prior.len() + change == updated.len()
            &&& change == 1 ==> updated.drop_first() == prior
            &&& change == -1 ==> updated == prior.drop_first()
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn accounted(self, next: Self, head: nat, change: int) -> bool {
        &&& self.counted(next, head, change)
        &&& self.private() ==> self.orders() == next.orders()
        &&& self.scoped() ==> self.observation() == next.observation()
    }

    pub(in crate::pool) open spec fn counted(self, next: Self, head: nat, change: int) -> bool {
        &&& self.same_mode(next)
        &&& self.private() ==> {
            &&& self.counts().dom().contains(head)
            &&& self.count(head) + change >= 0
            &&& next.counts() == self.counts().insert(head, (self.count(head) + change) as nat)
        }
        &&& self.scoped() ==> next.changes() == adjust(self.changes(), head, change)
    }

    pub(in crate::pool) open spec fn same_mode(self, next: Self) -> bool {
        &&& next.valid() && next.id() == self.id() && next.head_count() == self.head_count()
        &&& next.private() == self.private()
        &&& next.scoped() == self.scoped()
        &&& self.scoped() ==> next.participant() == self.participant()
    }

    pub(in crate::pool) proof fn start(
        tracked instance: SlotActorCatalog, tracked private: Option<slot_actors::private_count>,
        tracked orders: Option<slot_actors::private_order>,
    ) -> (tracked access: Self)
        requires
            private.is_some(), orders.is_some(), orders.unwrap().instance_id() == instance.id(),
            private.unwrap().instance_id() == instance.id(),
            private.unwrap().value().dom() == Set::<nat>::range(0, instance.head_count()),
        ensures
            access.valid(), access.private(), access.id() == instance.id(),
            access.head_count() == instance.head_count(),
            access.counts() == private.unwrap().value(),
            access.orders() == orders.unwrap().value(),
    {
        Self { instance, private, orders, shared: None, worker: None, seen: None }
    }

    pub(in crate::pool) proof fn share(tracked self) -> (tracked pair: (Self, Self))
        requires self.valid(), !self.scoped(),
        ensures
            pair.0.valid(), pair.1.valid(), !pair.0.private(), !pair.1.private(),
            !pair.0.scoped(), !pair.1.scoped(),
            pair.0.id() == self.id(), pair.1.id() == self.id(),
            pair.0.head_count() == self.head_count(), pair.1.head_count() == self.head_count(),
    {
        let tracked Self { instance, private, shared, orders, .. } = self;
        let tracked right = if private.is_some() {
            let tracked known = private.tracked_unwrap();
            instance.share_access(known.value(), known, orders.tracked_unwrap())
        } else {
            shared.tracked_unwrap()
        };
        let tracked peer = Self { instance: instance.clone(), private: None, orders: None, shared: Some(right.clone()), worker: None, seen: None };
        (Self { instance, private: None, orders: None, shared: Some(right), worker: None, seen: None }, peer)
    }

    pub(in crate::pool) proof fn clone_shared(tracked &self) -> (tracked peer: Self)
        requires self.valid(), !self.private(), !self.scoped(),
        ensures peer == *self,
    {
        let tracked right = self.shared.tracked_borrow().clone();
        Self { instance: self.instance.clone(), private: None, orders: None, shared: Some(right), worker: None, seen: None }
    }

    pub(in crate::pool) proof fn take_out(tracked &mut self) -> (tracked out: Self)
        requires old(self).valid(),
        ensures out == *old(self), final(self).id() == old(self).id(),
            final(self).head_count() == old(self).head_count(),
    {
        let tracked mut private = None;
        let tracked mut orders = None;
        let tracked mut shared = None;
        let tracked mut worker = None;
        tracked_swap(&mut private, &mut self.private);
        tracked_swap(&mut orders, &mut self.orders);
        tracked_swap(&mut shared, &mut self.shared);
        tracked_swap(&mut worker, &mut self.worker);
        let tracked mut seen = None;
        tracked_swap(&mut seen, &mut self.seen);
        Self { instance: self.instance.clone(), private, orders, shared, worker, seen }
    }

    pub(in crate::pool) proof fn put_back(tracked &mut self, tracked value: Self)
        requires value.valid(), value.id() == old(self).id(),
            value.head_count() == old(self).head_count(),
        ensures *final(self) == value,
    {
        let tracked Self { mut instance, mut private, mut orders, mut shared, mut worker, mut seen } = value;
        tracked_swap(&mut self.seen, &mut seen);
        tracked_swap(&mut self.instance, &mut instance);
        tracked_swap(&mut self.private, &mut private);
        tracked_swap(&mut self.orders, &mut orders);
        tracked_swap(&mut self.shared, &mut shared);
        tracked_swap(&mut self.worker, &mut worker);
    }

    pub(in crate::pool::banked_lifo) proof fn observe_count(
        tracked &self, head: nat, tracked ticket: &HeadRoster,
    )
        requires
            self.valid(), self.private(),
            ticket.instance_id() == self.id(), ticket.key() == head,
        ensures head < self.head_count(), self.count(head) == ticket.value().members.len(),
    {
        let tracked token = self.private.tracked_borrow();
        self.instance.observe_head_count(head, ticket.value(), token.value(), ticket, token);
    }

    pub(in crate::pool::banked_lifo) proof fn observe_empty(
        tracked &self, head: nat, tracked ticket: &HeadRoster,
    )
        requires
            self.valid(), self.private(),
            ticket.instance_id() == self.id(), ticket.key() == head,
            ticket.value().members.is_empty(),
        ensures
            head < self.head_count(),
            self.count(head) == 0,
    {
        let tracked token = self.private.tracked_borrow();
        self.instance.observe_head_count(head, ticket.value(), token.value(), ticket, token);
    }
}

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
    &&& right.value() == HeadRosterValue::bound(right.value().transfers, selector, roster.dom())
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
        tracked &self, tracked mut seeds: slot_actors::seeds,
        head: nat, selector: InstanceId, tracked mut actors: Map<nat, SlotActor>,
        tracked mut rights: Map<nat, RawActorRight>, tracked ticket: HeadRoster, tracked census: &mut ParkedActors,
        tracked access: &mut RosterAccess,
    ) -> (tracked parked: (HeadActors, HeadRoster))
        requires
            seeds.instance_id() == self.id(), seeds.count() == actors.dom().len(),
            old(census).instance_id() == self.id(),
            old(access).valid(), old(access).private(), old(access).id() == self.id(),
            ticket.instance_id() == self.id() && ticket.key() == head,
            ticket.value() == HeadRosterValue::bound(0, selector, Set::empty()),
            old(access).private() ==> old(access).counts().dom().contains(head) && old(access).count(head) == 0,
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
            old(access).accounted(*final(access), head, actors.dom().len() as int),
            parked.0.dom() == actors.dom(),
            forall|id: nat| !actors.dom().contains(id)
                ==> #[trigger] final(census).value().get(id) == old(census).value().get(id),
            forall|id: nat| #[trigger] actors.dom().contains(id) ==> parked.0[id].1 == rights[id],
        decreases actors.dom().len(),
    {
        if actors.dom().is_empty() {
            let tracked parked = Map::tracked_empty();
            self.project_roster(head, selector, parked, &ticket, census);
            if access.private() {
                assert(access.counts().insert(head, 0nat) =~= access.counts());
            }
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
        let tracked (mut parked, ticket) = self.park_initial_actors(seeds.split(actors.dom().len()), head, selector, actors, rights, ticket, census, access);
        let ghost before_park = census.value();
        let tracked reserved = self.reserve(id, id as u32, actor, seeds);
        let tracked ticket = self.park_actor(head, selector, id as u32, reserved, idle, &mut parked, ticket, census, access);
        assert(parked.dom() =~= initial.0.dom());
        if access.private() {
            assert(access.counts() =~= old(access).counts().insert(head, initial.0.dom().len()));
        }
        assert forall|other: nat| !initial.0.dom().contains(other)
            implies #[trigger] census.value().get(other) == initial_census.get(other) by {
            assert(other != id && !actors.dom().contains(other));
            assert(before_park.get(other) == initial_census.get(other));
        }
        (parked, ticket)
    }

    pub(in crate::pool::banked_lifo) proof fn park_actor(
        tracked &self, head: nat, selector: InstanceId, slot: u32, tracked mut actor: SlotActor,
        tracked idle: RawActorRight, tracked parked: &mut HeadActors, tracked ticket: HeadRoster,
        tracked census: &mut ParkedActors, tracked access: &mut RosterAccess,
    ) -> (tracked next: HeadRoster)
        requires
            registered_roster(*self, head, selector, *old(parked), ticket), old(census).instance_id() == self.id(),
            old(access).valid(), old(access).id() == self.id(),
            actor.instance_id() == self.id(), actor.value() == ActorPhase::Reserved(slot),
            idle.instance_id() == self.id(), idle.key() == actor.key(), idle.value().is_none(),
        ensures
            roster_matches(*self, head, *final(parked), *final(census)),
            registered_roster(*self, head, selector, *final(parked), next),
            next.value().transfers == ticket.value().transfers + 1,
            old(access).accounted(*final(access), head, 1int),
            old(access).private() ==> old(access).count(head) == old(parked).dom().len(),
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
        let tracked (published, next) = if access.private.is_some() {
            let tracked mut taken = None;
            tracked_swap(&mut taken, &mut access.private);
            let tracked counts = taken.tracked_unwrap();
            let tracked (Tracked(published), Tracked(next), Tracked(updated)) =
                self.publish_private(ticket.value().transfers, id, slot, head, selector, parked.dom(), counts.value(), actor, &idle, census, ticket, counts);
            assert(updated.value().dom() =~= counts.value().dom());
            access.private = Some(updated);
            (published, next)
        } else if access.worker.is_some() {
            let tracked mut taken = None;
            tracked_swap(&mut taken, &mut access.worker);
            let tracked worker = taken.tracked_unwrap();
            let tracked (Tracked(published), Tracked(next), Tracked(updated)) =
                self.publish_scoped(ticket.value().transfers, id, slot, head, selector, parked.dom(), worker.key(), worker.value(), actor, &idle, census, ticket, worker);
            access.worker = Some(updated);
            (published, next)
        } else {
            let tracked (Tracked(published), Tracked(next)) =
                self.publish_shared(ticket.value().transfers, id, slot, head, selector, parked.dom(), actor, &idle, census, ticket, access.shared.tracked_borrow());
            (published, next)
        };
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
        tracked enrolled: &mut EnrolledActors, tracked access: &mut RosterAccess,
    ) -> (tracked result: (SlotActor, RawActorRight, HeadRoster, slot_actors::direct_rights))
        requires
            registered_roster(*self, head, selector, *old(parked), ticket), !old(parked).dom().is_empty(),
            old(census).instance_id() == self.id(), old(enrolled).instance_id() == self.id(),
            old(access).valid(), old(access).id() == self.id(),
            matches!(member.member, MemberId::Pop(_)),
        ensures
            roster_matches(*self, head, *final(parked), *final(census)),
            registered_roster(*self, head, selector, *final(parked), result.2),
            result.2.value().transfers == ticket.value().transfers + 1,
            old(access).private() ==> old(access).count(head) == old(parked).dom().len() && old(access).count(head) > 0,
            old(access).accounted(*final(access), head, -1int),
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
        let tracked (granted, direct, next) = if access.private.is_some() {
            let tracked mut taken = None;
            tracked_swap(&mut taken, &mut access.private);
            let tracked counts = taken.tracked_unwrap();
            let tracked (Tracked(granted), Tracked(direct), Tracked(next), Tracked(updated)) =
                self.grant_pop_private(ticket.value().transfers, actor.key(), head, selector, members, member, counts.value(), actor, census, enrolled, ticket, counts);
            assert(updated.value().dom() =~= counts.value().dom());
            access.private = Some(updated);
            (granted, direct, next)
        } else if access.worker.is_some() {
            let tracked mut taken = None;
            tracked_swap(&mut taken, &mut access.worker);
            let tracked worker = taken.tracked_unwrap();
            let tracked (Tracked(granted), Tracked(direct), Tracked(next), Tracked(updated)) =
                self.grant_pop_scoped(ticket.value().transfers, actor.key(), head, selector, members, member, worker.key(), worker.value(), actor, census, enrolled, ticket, worker);
            access.worker = Some(updated);
            (granted, direct, next)
        } else {
            let tracked (Tracked(granted), Tracked(direct), Tracked(next)) =
                self.grant_pop_shared(ticket.value().transfers, actor.key(), head, selector, members, member, actor, census, enrolled, ticket, access.shared.tracked_borrow());
            (granted, direct, next)
        };
        self.project_roster(head, selector, *parked, &next, census);
        (granted, idle, next, direct)
    }

    pub(in crate::pool::banked_lifo) proof fn return_available_actor(
        tracked &self, head: nat, selector: InstanceId, slot: u32, tracked parked: &mut HeadActors,
        tracked ticket: HeadRoster, tracked census: &mut ParkedActors, tracked access: &mut RosterAccess,
    ) -> (tracked result: (SlotActor, RawActorRight, HeadRoster))
        requires
            registered_roster(*self, head, selector, *old(parked), ticket), !old(parked).dom().is_empty(),
            old(census).instance_id() == self.id(),
            old(access).valid(), old(access).id() == self.id(),
            slot < self.capacity(),
        ensures
            roster_matches(*self, head, *final(parked), *final(census)),
            registered_roster(*self, head, selector, *final(parked), result.2),
            result.2.value().transfers == ticket.value().transfers + 1,
            old(access).private() ==> old(access).count(head) == old(parked).dom().len() && old(access).count(head) > 0,
            old(access).accounted(*final(access), head, -1int),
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
        let tracked (returning, next) = if access.private.is_some() {
            let tracked mut taken = None;
            tracked_swap(&mut taken, &mut access.private);
            let tracked counts = taken.tracked_unwrap();
            let tracked (Tracked(returning), Tracked(next), Tracked(updated)) =
                self.remove_ready_private(ticket.value().transfers, actor.key(), head, selector, members, slot, counts.value(), actor, census, ticket, counts);
            assert(updated.value().dom() =~= counts.value().dom());
            access.private = Some(updated);
            (returning, next)
        } else if access.worker.is_some() {
            let tracked mut taken = None;
            tracked_swap(&mut taken, &mut access.worker);
            let tracked worker = taken.tracked_unwrap();
            let tracked (Tracked(returning), Tracked(next), Tracked(updated)) =
                self.remove_ready_scoped(ticket.value().transfers, actor.key(), head, selector, members, slot, worker.key(), worker.value(), actor, census, ticket, worker);
            access.worker = Some(updated);
            (returning, next)
        } else {
            let tracked (Tracked(returning), Tracked(next)) =
                self.remove_ready_shared(ticket.value().transfers, actor.key(), head, selector, members, slot, actor, census, ticket, access.shared.tracked_borrow());
            (returning, next)
        };
        self.project_roster(head, selector, *parked, &next, census);
        (returning, idle, next)
    }

    pub(in crate::pool::banked_lifo) proof fn grant_drain(
        tracked &self, head: nat, selector: InstanceId, member: MemberKey, tracked parked: HeadActors,
        tracked ticket: HeadRoster, tracked census: &mut ParkedActors, tracked enrolled: &mut EnrolledActors,
        tracked access: &mut RosterAccess,
    ) -> (tracked drained: (HeadActors, HeadRoster))
        requires
            registered_roster(*self, head, selector, parked, ticket), old(census).instance_id() == self.id(),
            old(enrolled).instance_id() == self.id(), member.member == MemberId::Drain,
            old(access).valid(), old(access).id() == self.id(),
        ensures
            actors_held_in(*self, ActorPhase::for_member(member), drained.0),
            old(access).private() ==> old(access).count(head) == parked.dom().len(),
            old(access).accounted(*final(access), head, -(parked.dom().len() as int)),
            final(enrolled).instance_id() == self.id(),
            final(enrolled).value() == old(enrolled).value().union_prefer_right(Map::new(parked.dom(), |_id: nat| member)),
            parked.dom().disjoint(old(enrolled).value().dom()),
            drained.0.dom() == parked.dom(),
            drained.1.instance_id() == self.id() && drained.1.key() == head,
            drained.1.value() == HeadRosterValue::bound(ticket.value().transfers + parked.dom().len(), selector, Set::empty()),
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
        let tracked (granted, next) = if access.private.is_some() {
            let tracked mut taken = None;
            tracked_swap(&mut taken, &mut access.private);
            let tracked counts = taken.tracked_unwrap();
            let tracked (Tracked(granted), Tracked(next), Tracked(updated)) =
                self.grant_drain_batch_private(ticket.value().transfers, head, selector, ids, member, counts.value(), actors, census, enrolled, ticket, counts);
            assert(updated.value().dom() =~= counts.value().dom());
            access.private = Some(updated);
            (granted, next)
        } else if access.worker.is_some() {
            let tracked mut taken = None;
            tracked_swap(&mut taken, &mut access.worker);
            let tracked worker = taken.tracked_unwrap();
            let tracked (Tracked(granted), Tracked(next), Tracked(updated)) =
                self.grant_drain_batch_scoped(ticket.value().transfers, head, selector, ids, member, worker.key(), worker.value(), actors, census, enrolled, ticket, worker);
            access.worker = Some(updated);
            (granted, next)
        } else {
            let tracked (Tracked(granted), Tracked(next)) =
                self.grant_drain_batch_shared(ticket.value().transfers, head, selector, ids, member, actors, census, enrolled, ticket, access.shared.tracked_borrow());
            (granted, next)
        };
        let tracked drained = combine_roster(granted.into_map(), rights);
        (drained, next)
    }

    pub(in crate::pool::banked_lifo) proof fn withdraw_batch(
        tracked &self, head: nat, selector: InstanceId, phase: ActorPhase, tracked parked: HeadActors,
        tracked ticket: HeadRoster, tracked census: &mut ParkedActors, tracked access: &mut RosterAccess,
    ) -> (tracked drained: (HeadActors, HeadRoster))
        requires
            registered_roster(*self, head, selector, parked, ticket), old(census).instance_id() == self.id(),
            old(access).valid(), old(access).id() == self.id(),
            match phase {
                ActorPhase::Detached(ordinal, history, _) => ordinal == head && history == selector,
                _ => false,
            },
        ensures
            actors_held_in(*self, phase, drained.0),
            old(access).private() ==> old(access).count(head) == parked.dom().len(),
            old(access).accounted(*final(access), head, -(parked.dom().len() as int)),
            drained.0.dom() == parked.dom(),
            drained.1.instance_id() == self.id() && drained.1.key() == head,
            drained.1.value() == HeadRosterValue::bound(ticket.value().transfers + parked.dom().len(), selector, Set::empty()),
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
        let tracked (granted, next) = if access.private.is_some() {
            let tracked mut taken = None;
            tracked_swap(&mut taken, &mut access.private);
            let tracked counts = taken.tracked_unwrap();
            let tracked (Tracked(granted), Tracked(next), Tracked(updated)) =
                self.grant_batch_private(ticket.value().transfers, head, selector, ids, phase, counts.value(), actors, census, ticket, counts);
            assert(updated.value().dom() =~= counts.value().dom());
            access.private = Some(updated);
            (granted, next)
        } else if access.worker.is_some() {
            let tracked mut taken = None;
            tracked_swap(&mut taken, &mut access.worker);
            let tracked worker = taken.tracked_unwrap();
            let tracked (Tracked(granted), Tracked(next), Tracked(updated)) =
                self.grant_batch_scoped(ticket.value().transfers, head, selector, ids, phase, worker.key(), worker.value(), actors, census, ticket, worker);
            access.worker = Some(updated);
            (granted, next)
        } else {
            let tracked (Tracked(granted), Tracked(next)) =
                self.grant_batch_shared(ticket.value().transfers, head, selector, ids, phase, actors, census, ticket, access.shared.tracked_borrow());
            (granted, next)
        };
        let tracked drained = combine_roster(granted.into_map(), rights);
        (drained, next)
    }

}

} // verus!
