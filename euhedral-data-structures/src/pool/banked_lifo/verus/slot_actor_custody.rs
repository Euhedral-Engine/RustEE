// verus: proven
//! The head owns either the available actors or the unique right to
//! recover them from the backing ledger. The roster and order remain
//! readable while the actors cover a physical record.

use super::super::encoding::Encoding;
use super::UniqueKeyValueToken;
use super::backings::{
    BackingKey, BackingPred, BackingState, FrontAllocation, SelectedRoot, backings,
};
use super::refs_model::RecordPublication;
use super::slot_actor_roster::{HeadActorState, registered_roster};
use super::slot_actors::{ActorPhase, SlotActor};
use super::slot_actors::{HeadActors, HeadRoster, SlotActorCatalog, slot_actors};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history, store_insert_history};
use euhedral_weak_memory::thread_view::ThreadView;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

euhedral_weak_memory::objective_tokens!(head_actor_storage { Instance, state });

verus! {

/// Local custody holds the actors. A pledge instead holds the unique
/// ticket needed to reclaim them from the selected allocation.
pub tracked struct AvailableActors {
    pub tracked local: Result<HeadActors, backings::keepers>,
}

impl AvailableActors {
    pub open spec fn actors(self) -> HeadActors {
        match self.local {
            Ok(actors) => actors,
            Err(ticket) => ticket.value().pledge.0,
        }
    }

    pub open spec fn lease(self) -> Option<backings::keepers> {
        match self.local {
            Ok(_) => None,
            Err(ticket) => Some(ticket),
        }
    }
}

pub type StoredRoster = (SlotActorCatalog, AvailableActors, HeadRoster, slot_actors::orders, slot_actors::closures);

pub open spec fn layout(roster: StoredRoster) -> HeadActorState {
    (roster.0, roster.1.actors(), roster.2, roster.3)
}

} // verus!

tokenized_state_machine! {
    head_actor_storage {
        fields {
            #[sharding(variable)]
            pub state: Option<StoredRoster>,
            #[sharding(storage_option)]
            pub held: Option<StoredRoster>,
        }

        #[invariant]
        pub fn exact_roster(&self) -> bool { self.held == self.state }

        init! {
            start(roster: StoredRoster) {
                init state = Some(roster);
                init held = Some(roster);
            }
        }

        transition! {
            withdraw_roster(roster: StoredRoster) {
                require(pre.state == Some(roster));
                withdraw held -= Some(roster);
                update state = None;
            }
        }

        transition! {
            deposit_roster(roster: StoredRoster) {
                require(pre.state.is_none());
                deposit held += Some(roster);
                update state = Some(roster);
            }
        }

        property! {
            inspect(roster: StoredRoster) {
                require(pre.state == Some(roster));
                guard held >= Some(roster);
            }
        }

        #[inductive(start)]
        fn start_inductive(post: Self, roster: StoredRoster) {}

        #[inductive(withdraw_roster)]
        fn withdraw_roster_inductive(pre: Self, post: Self, roster: StoredRoster) {}

        #[inductive(deposit_roster)]
        fn deposit_roster_inductive(pre: Self, post: Self, roster: StoredRoster) {}
    }
}

verus! {

pub type RosterCustody = head_actor_storage::state;

impl head_actor_storage::state {
    /// A newly installed custodian covers the closing write itself.
    /// Subsequent observations can only extend the same interval.
    pub(in crate::pool::banked_lifo) proof fn start_closure(
        self, point: AtomicPointsTo<u64>, encoding: Encoding, next: (u32, usize),
        last: nat, view: ThreadView,
    )
        requires
            self.roster().is_some(),
            self.closure().value().is_some() ==> {
                let role = self.closure().value().unwrap();
                &&& role.clock == (last, view) && role.index == next.1 && next.0 == 0
            },
            point.hist().value(last) == encoding.word(next.0, next.1),
            point.get_timestamp(view).is_some(), last <= point.get_timestamp(view).unwrap(),
        ensures self.closing_at(point, encoding, last),
    {}

    pub(in crate::pool::banked_lifo) proof fn forward_closure(
        self, before: AtomicPointsTo<u64>, point: AtomicPointsTo<u64>, encoding: Encoding,
        old_last: nat, view: ThreadView,
    )
        requires
            self.roster().is_some(), self.closing_at(before, encoding, old_last),
            store_insert_history(before, point, before.hist().value(old_last), old_last + 1, view),
        ensures self.closing_at(point, encoding, old_last + 1),
    {
        broadcast use group_view_history;
        if self.closure().value().is_some() {
            let role = self.closure().value().unwrap();
            before.get_timestamp_loc(point, role.clock.1);
            let last = old_last + 1;
            assert forall|when: nat| role.clock.0 <= when <= last && #[trigger] point.hist().contains_timestamp(when)
                implies point.hist().value(when) == encoding.word(0, role.index) by {
                if when < last {
                    assert(before.hist().contains_timestamp(when));
                    assert(before.hist().value(when) == point.hist().value(when));
                }
            }
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn closing_at(
        self, point: AtomicPointsTo<u64>, encoding: Encoding, last: nat,
    ) -> bool {
        self.closure().value().is_some() ==> {
            let role = self.closure().value().unwrap();
            &&& role.clock.0 <= last
            &&& forall|when: nat| role.clock.0 <= when <= last && #[trigger] point.hist().contains_timestamp(when)
                ==> point.hist().value(when) == encoding.word(0, role.index)
            &&& point.hist().value(last) == encoding.word(0, role.index)
            &&& point.get_timestamp(role.clock.1).is_some()
            &&& role.clock.0 <= point.get_timestamp(role.clock.1).unwrap()
        }
    }
}

impl head_actor_storage::Instance {
    /// A strong comparison may fail on a stale word. The worker has
    /// already seen its closure, so the mismatching word cannot precede it.
    pub(in crate::pool::banked_lifo) proof fn missed_clear(
        tracked &self, tracked stored: &RosterCustody, tracked actor: SlotActor,
        point: AtomicPointsTo<u64>, encoding: Encoding, index: usize, last: nat, loaded: nat,
        entered: ThreadView, publication: Option<(InstanceId, nat)>,
    ) -> (tracked restored: SlotActor)
        requires
            stored.instance_id() == self.id(), stored.roster().is_some(),
            actor.instance_id() == stored.roster().unwrap().0.id(),
            stored.closure().instance_id() == actor.instance_id(),
            stored.closing_at(point, encoding, last),
            actor.clearable(stored.closure().key(), index, publication, entered),
            point.hist().is_max_timestamp(last), point.hist().contains_timestamp(loaded),
            point.hist().value(loaded) != encoding.word(0, index),
            point.get_timestamp(entered).is_some() ==> point.get_timestamp(entered).unwrap() <= loaded,
        ensures actor.after_clear(restored), restored.value().can_pay_debt(), !(restored.value() is Closing),
    {
        let tracked held = self.read(stored);
        if let ActorPhase::Closing(role) = actor.value() {
            if stored.closure().value() == Some(role) {
                assert(entered.contains(role.clock.1));
                point.get_timestamp_monotonic(entered, role.clock.1);
                assert(role.clock.0 <= loaded);
                assert(loaded <= last);
                assert(point.hist().value(loaded) == encoding.word(0, role.index));
                assert(false);
            }
        }
        actor.resume_after_clear(&held.0, &held.4)
    }
}


impl head_actor_storage::state {
    /// A record carries its current allocation and its parked actors,
    /// or its closing custodian until the selector leaves that record.
    pub(in crate::pool::banked_lifo) open spec fn covers(
        self, backing: InstanceId, head: nat, root: Option<(InstanceId, nat)>, publication: Option<RecordPublication>,
    ) -> bool {
        let lease = self.lease();
        let roster = self.roster().unwrap();
        &&& self.closure().instance_id() == roster.0.id() && self.closure().key() == head
        &&& lease.is_some() == root.is_some()
        &&& lease.is_none() ==> self.closure().value().is_none()
        &&& lease.is_some() ==> {
            let selected = lease.unwrap().value();
            let closer = selected.pledge.1;
            &&& lease.unwrap().instance_id() == backing && lease.unwrap().key() == head
            &&& selected.bound(roster.0.id(), head)
            &&& selected.pledge.0 == roster.1
            &&& selected.plan.allocation.publication == root.unwrap()
            &&& publication.is_some() && selected.plan.allocation.occupation == publication.unwrap().binding.occupation
            &&& selected.plan.owes == super::root_records::has_predecessor(publication.unwrap())
            &&& self.closure().value() == if closer.is_some() { Some(closer.unwrap().value()) } else { None }
        }
    }

    pub closed spec fn roster(self) -> Option<HeadActorState> {
        if self.value().is_some() { Some(layout(self.value().unwrap())) } else { None }
    }

    pub closed spec fn closure(self) -> slot_actors::closures
        recommends self.value().is_some(),
    {
        self.value().unwrap().4
    }

    pub closed spec fn lease(self) -> Option<backings::keepers> {
        if self.value().is_some() { self.value().unwrap().1.lease() } else { None }
    }
}

pub(in crate::pool::banked_lifo) type HeldActors = (head_actor_storage::Instance, RosterCustody);

impl head_actor_storage::Instance {
    pub(in crate::pool::banked_lifo) proof fn initialize(tracked roster: HeadActorState, tracked closure: slot_actors::closures)
        -> (tracked initialized: HeldActors)
        ensures
            initialized.0.id() == initialized.1.instance_id(),
            initialized.1.roster() == Some(roster), initialized.1.lease().is_none(), initialized.1.closure() == closure,
    {
        let tracked layout = (roster.0, AvailableActors { local: Ok(roster.1) }, roster.2, roster.3, closure);
        let tracked (Tracked(instance), Tracked(state)) = Self::start(layout, Some(layout));
        (instance, state)
    }

    pub(in crate::pool::banked_lifo) proof fn read<'a>(
        tracked &'a self, tracked stored: &'a RosterCustody,
    ) -> (tracked roster: &'a StoredRoster)
        requires stored.instance_id() == self.id(), stored.roster().is_some(),
        ensures stored.roster() == Some(layout(*roster)), stored.lease() == roster.1.lease(), stored.closure() == roster.4,
    {
        self.inspect(stored.value().unwrap(), stored)
    }

    pub(in crate::pool::banked_lifo) proof fn take(
        tracked &self, tracked stored: &mut RosterCustody,
    ) -> (tracked roster: (HeadActorState, slot_actors::closures))
        requires old(stored).instance_id() == self.id(), old(stored).roster().is_some(), old(stored).lease().is_none(),
        ensures
            final(stored).instance_id() == self.id(), final(stored).roster().is_none(),
            old(stored).roster() == Some(roster.0), old(stored).closure() == roster.1,
    {
        let tracked (catalog, holder, right, order, closure) =
            self.withdraw_roster(stored.value().unwrap(), stored);
        let tracked actors = holder.local.tracked_unwrap();
        ((catalog, actors, right, order), closure)
    }

    pub(in crate::pool::banked_lifo) proof fn put(
        tracked &self, tracked stored: &mut RosterCustody, tracked roster: HeadActorState, tracked closure: slot_actors::closures,
    )
        requires old(stored).instance_id() == self.id(), old(stored).roster().is_none(),
        ensures
            final(stored).instance_id() == self.id(), final(stored).roster() == Some(roster), final(stored).closure() == closure,
            final(stored).lease().is_none(),
    {
        let tracked layout = (roster.0, AvailableActors { local: Ok(roster.1) }, roster.2, roster.3, closure);
        self.deposit_roster(layout, stored, layout);
    }

    /// A local roster cannot coexist with an entry for the same head.
    /// Only the contradictory branch would need to withdraw any actors.
    pub(in crate::pool::banked_lifo) proof fn current_root(
        tracked &self, tracked stored: &mut RosterCustody, tracked backing: &BackingState,
        head: nat, selector: InstanceId, root: Option<(InstanceId, nat)>, publication: Option<RecordPublication>,
    )
        requires
            old(stored).instance_id() == self.id(), old(stored).roster().is_some(),
            old(stored).covers(backing.0.id(), head, root, publication),
            backing.1.1.1.1.0.instance_id() == backing.0.id(),
            backing.0.catalog() == old(stored).roster().unwrap().0.id(),
            ({
                let held = old(stored).roster().unwrap();
                registered_roster(held.0, head, selector, held.1, held.2)
            }),
        ensures
            *final(stored) == *old(stored),
            ({
                let active = backing.1.1.1.1.0.value().selected;
                &&& active.dom().contains(head) == root.is_some()
                &&& root.is_some() ==> {
                    let selected = active[head];
                    &&& selected.pledge.0 == old(stored).roster().unwrap().1
                    &&& selected.plan.allocation.publication == root.unwrap()
                    &&& publication.is_some()
                    &&& selected.plan.owes == super::root_records::has_predecessor(publication.unwrap())
                    &&& selected.plan.allocation.occupation == publication.unwrap().binding.occupation
                }
            }),
    {
        let tracked census = &backing.1.1.1.1.0;
        if stored.lease().is_some() {
            let tracked held = self.read(stored);
            let tracked ticket = match &held.1.local {
                Err(ticket) => ticket,
                _ => proof_from_false(),
            };
            backing.0.selected_at(head, ticket.value(), census, ticket);
        } else if census.value().selected.dom().contains(head) {
            let tracked ((catalog, mut actors, right, _), closure) = self.take(stored);
            let tracked other = backing.0.inspect_roster(head, census);
            if other.1.is_some() {
                let tracked guard = other.1.tracked_borrow();
                catalog.registered_closer(head, closure.value(), guard.value(), &closure, guard);
            } else {
                let id = other.0.dom().choose();
                let tracked claimed = &other.0.tracked_borrow(id).0;
                catalog.in_roster(id, head, right.value(), claimed, &right);
                let tracked (mut duplicate, _) = actors.tracked_remove(id);
                duplicate.unique(claimed);
            }
            assert(false);
        }
    }

    pub(in crate::pool::banked_lifo) proof fn recover(
        tracked &self, tracked stored: &mut RosterCustody, tracked backing: &mut BackingState,
        id: InstanceId,
    ) -> (tracked restored: (Option<FrontAllocation>, Option<slot_actors::custodians>))
        requires
            old(stored).instance_id() == self.id(), old(stored).roster().is_some(),
            old(stored).lease().is_some() ==> old(stored).lease().unwrap().instance_id() == id,
            BackingPred::mid_formed(*old(backing), id),
        ensures
            final(stored).instance_id() == self.id(), final(stored).roster() == old(stored).roster(),
            final(stored).closure() == old(stored).closure(),
            final(stored).lease().is_none(),
            BackingPred::moving_mid(*final(backing), id),
            BackingPred::carries(*final(backing), restored.0),
            BackingPred::well_formed(*old(backing), id) ==> BackingPred::moving_well(*final(backing), id),
            final(backing).0 == old(backing).0, final(backing).1.0 == old(backing).1.0,
            restored.0.is_some() == old(stored).lease().is_some(),
            restored.0.is_none() ==> restored.1.is_none(),
            restored.0.is_some() ==> {
                let selected = old(stored).lease().unwrap().value();
                let front = restored.0.unwrap();
                &&& front.instance_id() == id && front.key() == selected.serial && front.value() == selected.plan
                &&& restored.1 == selected.pledge.1
                &&& selected.bound(final(backing).0.catalog(), old(stored).lease().unwrap().key())
            },
    {
        if stored.lease().is_some() {
            BackingPred::project_rejected_census(*backing);
            let tracked (catalog, holder, right, order, closure) =
                self.withdraw_roster(stored.value().unwrap(), stored);
            let tracked ticket = holder.local.tracked_unwrap_err();
            let head = ticket.key();
            let selected = ticket.value();
            backing.0.selected_at(head, selected, &backing.1.1.1.1.0, &ticket);
            let tracked (Tracked(pledge), Tracked(front)) = backing.0.reclaim(head, selected, &mut backing.1.1.1.1.0, ticket);
            self.put(stored, (catalog, pledge.0, right, order), closure);
            BackingPred::seal_rejected_census(*backing);
            (Some(front), pledge.1)
        } else {
            (None, None)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn bind_current(
        tracked &self, tracked stored: &mut RosterCustody, tracked backing: &mut BackingState,
        key: BackingKey, head: nat, selector: InstanceId, root: Option<(InstanceId, nat)>, publication: Option<RecordPublication>,
        tracked front: Option<FrontAllocation>, tracked custodian: Option<slot_actors::custodians>,
    )
        requires
            old(stored).instance_id() == self.id(), old(stored).roster().is_some(),
            old(stored).lease().is_none(), BackingPred::moving_inv(key, *old(backing)),
            BackingPred::carries(*old(backing), front),
            ({
                let roster = old(stored).roster().unwrap();
                &&& registered_roster(roster.0, head, selector, roster.1, roster.2)
                &&& roster.0.id() == key.2
            }),
            old(stored).closure().instance_id() == key.2 && old(stored).closure().key() == head,
            old(stored).closure().value() == if custodian.is_some() { Some(custodian.unwrap().value()) } else { None },
            front.is_some() == root.is_some(), front.is_none() ==> custodian.is_none(),
            front.is_some() ==> {
                let active = front.unwrap();
                &&& active.instance_id() == key.1 && active.value().allocation.publication == root.unwrap()
                &&& publication.is_some() && active.value().allocation.occupation == publication.unwrap().binding.occupation
                &&& active.value().owes == super::root_records::has_predecessor(publication.unwrap())
                &&& (SelectedRoot { serial: active.key(), plan: active.value(),
                    pledge: (old(stored).roster().unwrap().1, custodian) }).bound(key.2, head)
            },
        ensures
            final(stored).instance_id() == self.id(), final(stored).roster() == old(stored).roster(),
            final(stored).closure() == old(stored).closure(),
            final(stored).covers(key.1, head, root, publication), BackingPred::inv(key, *final(backing)),
            final(backing).0 == old(backing).0, final(backing).1.0 == old(backing).1.0,
    {
        if front.is_some() {
            BackingPred::project_rejected_census(*backing);
            let tracked ((catalog, actors, right, order), closure) = self.take(stored);
            let tracked ticket = backing.0.pledge_roster(&mut backing.1.1.1.1.0,
                &catalog, actors, &right, selector, front.tracked_unwrap(), custodian, &closure);
            let tracked layout = (catalog, AvailableActors { local: Err(ticket) }, right, order, closure);
            self.deposit_roster(layout, stored, layout);
            BackingPred::seal_rejected_census(*backing);
        }
    }
}

} // verus!
