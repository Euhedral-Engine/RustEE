// verus: proven
//! Actor ownership for a successful cohort availability change.

use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

use super::super::encoding::Encoding;
use super::active_chain::{RootChain, RootEffect};
use super::backings::{MemberId, MemberKey};
use super::root_records::CohortAction;
use super::slot_actor_custody::HeldActors;
use super::slot_actors::{ClosingRole, SlotActorCatalog, slot_actors};
use super::slot_actors::{
    DirectRight, EnrolledActors, HeadActorState, HeadActors, RosterAccess, RosterInvariant,
    RosterState, actors_accounted, records_order, registered_roster,
};
use super::tagged_actors::{SlotActors, reserved};
use super::{ActorPhase, RawActorRight, SlotActor};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::tokens::InstanceId;

verus! {

pub(in crate::pool::banked_lifo) tracked struct CohortActorEdit<'a> {
    pub tracked authority: Option<&'a RosterInvariant>,
    pub tracked actor: Option<SlotActor>,
    pub tracked idle: Option<RawActorRight>,
    pub tracked access: Option<RosterAccess>,
}

impl CohortActorEdit<'_> {
    pub(in crate::pool::banked_lifo) open spec fn namespaces(self) -> ISet<int> {
        if self.authority.is_some() { iset![self.authority.unwrap().namespace()] } else { iset![] }
    }

    pub(in crate::pool::banked_lifo) open spec fn with_actor(self, actor: Option<SlotActor>) -> Self {
        Self { authority: self.authority, actor, idle: self.idle, access: self.access }
    }

    pub(in crate::pool::banked_lifo) open spec fn accepts(
        self, action: CohortAction, catalog: InstanceId, capacity: u32, slot: u32, raw: Option<nat>,
        head_ns: int, backing_ns: int,
    ) -> bool {
        &&& self.authority.is_some() == matches!(action, CohortAction::Push | CohortAction::Admit | CohortAction::Drain)
        &&& self.access.is_some() == matches!(action, CohortAction::Push | CohortAction::Admit | CohortAction::Drain)
        &&& self.access.is_some() ==> self.access.unwrap().valid() && self.access.unwrap().id() == catalog
        &&& self.authority.is_some() ==> {
            let authority = self.authority.unwrap();
            &&& authority.constant() == (catalog, capacity)
            &&& authority.namespace() != head_ns && authority.namespace() != backing_ns
        }
        &&& self.actor.is_some() == (action == CohortAction::Push)
        &&& self.idle.is_some() == (action == CohortAction::Push && raw.is_none())
        &&& self.actor.is_some() ==> {
            let actor = self.actor.unwrap();
            &&& actor.instance_id() == catalog && actor.value() == ActorPhase::Reserved(slot)
            &&& raw.is_some() ==> raw.unwrap() == actor.key()
            &&& self.idle.is_some() ==> reserved(catalog, slot, (actor, self.idle.unwrap()))
        }
    }

    pub(in crate::pool::banked_lifo) proof fn unchanged() -> (tracked edit: Self)
        ensures edit.authority.is_none() && edit.actor.is_none() && edit.idle.is_none() && edit.access.is_none(),
    {
        Self { authority: None, actor: None, idle: None, access: None }
    }
}

pub(in crate::pool::banked_lifo) tracked struct CohortActorEffect {
    pub tracked member: Option<SlotActors>,
    pub tracked direct: Option<DirectRight>,
    pub tracked drain: Option<HeadActors>,
    pub tracked actor: Option<SlotActor>,
    pub tracked idle: Option<RawActorRight>,
    pub tracked access: Option<RosterAccess>,
    /// The enrolled-actor map before and after the move.
    pub ghost enrolled: Option<(Map<nat, MemberKey>, Map<nat, MemberKey>)>,
}

impl CohortActorEffect {
    pub(in crate::pool::banked_lifo) proof fn unchanged(tracked edit: CohortActorEdit<'_>) -> (tracked effect: Self)
        ensures effect.direct.is_none() && effect.member.is_none() && effect.drain.is_none() && effect.actor == edit.actor && effect.idle == edit.idle
            && effect.access == edit.access && effect.enrolled.is_none(),
    {
        Self { member: None, direct: None, drain: None, actor: edit.actor, idle: edit.idle, access: edit.access, enrolled: None }
    }

    /// The CAS forwards one effect. Open its push installation together
    /// with the other actor changes at the comparison's caller.
    pub(in crate::pool::banked_lifo) closed spec fn for_transition(
        self, action: CohortAction, catalog: InstanceId, capacity: u32, ordinal: nat, root: RootEffect, available: nat,
        prior_access: Option<RosterAccess>, slot: u32,
    ) -> bool {
        &&& self.describes(action, catalog, capacity, ordinal, root, available, prior_access)
        &&& action == CohortAction::Push ==> prior_access.unwrap().installed(self.access.unwrap(), ordinal, slot)
    }

    pub(in crate::pool::banked_lifo) proof fn project_transition(
        self, action: CohortAction, catalog: InstanceId, capacity: u32, ordinal: nat, root: RootEffect, available: nat,
        prior_access: Option<RosterAccess>, slot: u32,
    )
        requires self.for_transition(action, catalog, capacity, ordinal, root, available, prior_access, slot),
        ensures
            self.describes(action, catalog, capacity, ordinal, root, available, prior_access),
            action == CohortAction::Push ==> prior_access.unwrap().installed(self.access.unwrap(), ordinal, slot),
    {}

    pub(in crate::pool::banked_lifo) open spec fn describes(
        self, action: CohortAction, catalog: InstanceId, capacity: u32, ordinal: nat, root: RootEffect, available: nat,
        prior_access: Option<RosterAccess>,
    ) -> bool {
        &&& self.actor.is_none() && self.idle.is_none()
        &&& self.access.is_some() == prior_access.is_some()
        &&& self.direct.is_some() == self.member.is_some()
        &&& self.member.is_some() == (action == CohortAction::Admit)
        &&& self.drain.is_some() == (action == CohortAction::Drain)
        &&& match action {
            CohortAction::Push => {
                let prior = prior_access.unwrap();
                &&& prior.advanced(self.access.unwrap(), ordinal, 1int)
                &&& prior.private() ==> prior.count(ordinal) == available
            },
            CohortAction::Admit => {
                let prior = prior_access.unwrap();
                &&& prior.private() ==> prior.count(ordinal) == available && prior.count(ordinal) > 0
                &&& prior.advanced(self.access.unwrap(), ordinal, -1int)
            },
            CohortAction::Drain => {
                let prior = prior_access.unwrap();
                &&& prior.private() ==> prior.count(ordinal) == available
                &&& prior.private() ==> prior.order(ordinal) == root.drain.unwrap().0.order()
                &&& prior.scoped() ==> self.access.unwrap().observation().prior[ordinal] == root.drain.unwrap().0.order()
                &&& prior.advanced(self.access.unwrap(), ordinal, -(available as int))
            },
            _ => self.access == prior_access,
        }
        &&& (self.member.is_none() && self.drain.is_none()) ==> {
            self.enrolled.is_none() || self.enrolled.unwrap().0 == self.enrolled.unwrap().1
        }
        &&& self.member.is_some() ==> {
            let (actor, idle) = self.member.unwrap();
            &&& self.direct.unwrap().instance_id() == catalog && self.direct.unwrap().element() == actor.key()
            &&& actor.key() < capacity
            &&& actor.instance_id() == catalog && actor.value() == ActorPhase::for_member(root.pop.unwrap().1.key())
            &&& idle.instance_id() == catalog && idle.key() == actor.key() && idle.value().is_none()
            &&& self.enrolled.is_some() && self.enrolled.unwrap().1
                == self.enrolled.unwrap().0.insert(actor.key(), root.pop.unwrap().1.key())
            &&& !self.enrolled.unwrap().0.dom().contains(actor.key())
        }
        &&& self.drain.is_some() ==> {
            let actors = self.drain.unwrap();
            &&& self.enrolled.is_some() && self.enrolled.unwrap().1 == self.enrolled.unwrap().0.union_prefer_right(
                Map::new(actors.dom(), |_id: nat| root.drain.unwrap().1.key()))
            &&& actors.dom().len() == available
            &&& actors.dom().disjoint(self.enrolled.unwrap().0.dom())
            &&& actors_accounted(catalog, capacity, ActorPhase::for_member(root.drain.unwrap().1.key()), actors)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn appointed_as(
        ordinal: nat, actor: nat, member: MemberKey, root: Option<((InstanceId, nat), usize, (nat, ThreadView))>,
    ) -> ActorPhase {
        match root {
            Some((publication, index, clock)) => ActorPhase::Closing(ClosingRole {
                clock, head: ordinal, actor, publication, index, member,
            }),
            None => ActorPhase::for_member(member),
        }
    }

    /// A drain keeps one actor in charge until a successful clear. All
    /// remaining actors retain their ordinary enrolled rights.
    pub(in crate::pool::banked_lifo) open spec fn drain_grant(
        catalog: InstanceId, capacity: u32, ordinal: nat, member: MemberKey, actors: HeadActors,
        root: Option<((InstanceId, nat), usize, (nat, ThreadView))>,
    ) -> bool {
        forall|id: nat| #[trigger] actors.dom().contains(id) ==> {
            let (actor, raw) = actors[id];
            let selected = if id == actors.dom().choose() { root } else { None };
            &&& id < capacity
            &&& actor.key() == id && actor.instance_id() == catalog
            &&& actor.value() == Self::appointed_as(ordinal, id, member, selected)
            &&& raw.key() == id && raw.instance_id() == catalog && raw.value().is_none()
        }
    }

    pub(in crate::pool::banked_lifo) closed spec fn for_appointment(
        self, action: CohortAction, catalog: InstanceId, capacity: u32, ordinal: nat, root: RootEffect,
        available: nat, prior_access: Option<RosterAccess>, slot: u32, closing: Option<((InstanceId, nat), usize, (nat, ThreadView))>,
    ) -> bool {
        &&& self.describes_grant(action, catalog, capacity, ordinal, root, available, prior_access, closing)
        &&& action == CohortAction::Push ==> prior_access.unwrap().installed(self.access.unwrap(), ordinal, slot)
    }

    pub(in crate::pool::banked_lifo) proof fn project_appointment(
        self, action: CohortAction, catalog: InstanceId, capacity: u32, ordinal: nat, root: RootEffect,
        available: nat, prior_access: Option<RosterAccess>, slot: u32, closing: Option<((InstanceId, nat), usize, (nat, ThreadView))>,
    )
        requires self.for_appointment(action, catalog, capacity, ordinal, root, available, prior_access, slot, closing),
        ensures
            self.describes_grant(action, catalog, capacity, ordinal, root, available, prior_access, closing),
            closing.is_none() ==> self.for_transition(action, catalog, capacity, ordinal, root, available, prior_access, slot),
    {}

    pub(in crate::pool::banked_lifo) proof fn ordinary(
        self, action: CohortAction, catalog: InstanceId, capacity: u32, ordinal: nat, root: RootEffect,
        available: nat, prior_access: Option<RosterAccess>, slot: u32,
    )
        requires self.for_transition(action, catalog, capacity, ordinal, root, available, prior_access, slot),
        ensures self.for_appointment(action, catalog, capacity, ordinal, root, available, prior_access, slot, None),
    {}

    proof fn appoint_actor(
        tracked catalog: &SlotActorCatalog, tracked actor: SlotActor, tracked closure: slot_actors::closures,
        member: MemberKey, publication: (InstanceId, nat), index: usize, clock: (nat, ThreadView),
    ) -> (tracked changed: (SlotActor, slot_actors::closures, slot_actors::custodians))
        requires
            actor.instance_id() == catalog.id(), actor.value() == ActorPhase::for_member(member),
            closure.instance_id() == catalog.id(), closure.value().is_none(),
        ensures
            changed.0.instance_id() == catalog.id(), changed.0.key() == actor.key(),
            changed.0.value() == Self::appointed_as(closure.key(), actor.key(), member, Some((publication, index, clock))),
            changed.1.instance_id() == catalog.id(), changed.1.key() == closure.key(),
            changed.1.value() == Some(changed.2.value()),
            changed.2.instance_id() == catalog.id(), changed.2.key() == closure.key(),
            changed.2.value() == (ClosingRole { clock, head: closure.key(), actor: actor.key(), publication, index, member }),
    {
        let role = ClosingRole { clock, head: closure.key(), actor: actor.key(), publication, index, member };
        let tracked (Tracked(next), Tracked(mark), Tracked(custody)) = catalog.appoint(role, actor, closure);
        (next, mark, custody)
    }

    pub(in crate::pool::banked_lifo) proof fn appoint(
        tracked self, tracked catalog: &SlotActorCatalog, tracked closure: slot_actors::closures,
        action: CohortAction, root: RootEffect, available: nat, prior_access: Option<RosterAccess>, slot: u32,
        publication: (InstanceId, nat), index: usize, clock: (nat, ThreadView),
    ) -> (tracked changed: (Self, slot_actors::closures, slot_actors::custodians))
        requires
            matches!(action, CohortAction::Admit | CohortAction::Drain), available > 0,
            closure.instance_id() == catalog.id(), closure.value().is_none(),
            self.for_transition(action, catalog.id(), catalog.capacity(), closure.key(), root, available, prior_access, slot),
        ensures
            changed.0.for_appointment(action, catalog.id(), catalog.capacity(), closure.key(), root,
                available, prior_access, slot, Some((publication, index, clock))),
            changed.1.instance_id() == catalog.id(), changed.1.key() == closure.key(),
            changed.1.value() == Some(changed.2.value()),
            changed.2.instance_id() == catalog.id(), changed.2.key() == closure.key(),
            changed.2.value().head == closure.key(), changed.2.value().publication == publication,
            changed.2.value().index == index, changed.2.value().clock == clock,
            changed.2.value().member == if action == CohortAction::Admit {
                root.pop.unwrap().1.key()
            } else { root.drain.unwrap().1.key() },
    {
        let tracked mut granted = self;
        if action == CohortAction::Admit {
            let key = root.pop.unwrap().1.key();
            let tracked (actor, idle) = granted.member.tracked_unwrap();
            let tracked (promoted, mark, custody) =
                Self::appoint_actor(catalog, actor, closure, key, publication, index, clock);
            granted.member = Some((promoted, idle));
            (granted, mark, custody)
        } else {
            let key = root.drain.unwrap().1.key();
            let tracked mut slots = granted.drain.tracked_unwrap();
            let ghost original = slots;
            let id = slots.dom().choose();
            assert(slots.dom().contains(id));
            let tracked (actor, idle) = slots.tracked_remove(id);
            let tracked (promoted, mark, custody) =
                Self::appoint_actor(catalog, actor, closure, key, publication, index, clock);
            slots.tracked_insert(id, (promoted, idle));
            assert(slots.dom() =~= original.dom());
            assert(Self::drain_grant(catalog.id(), catalog.capacity(), closure.key(), key, slots, Some((publication, index, clock)))) by {
                assert forall|which: nat| #[trigger] slots.dom().contains(which) implies {
                    let item = slots[which].0;
                    &&& item.key() == which && item.instance_id() == catalog.id() && which < catalog.capacity()
                    &&& item.value() == Self::appointed_as(closure.key(), which, key,
                        if which == id { Some((publication, index, clock)) } else { None })
                    &&& slots[which].1 == original[which].1
                } by {
                    assert(original.dom().contains(which));
                    if which != id { assert(slots[which] == original[which]); }
                }
            }
            granted.drain = Some(slots);
            (granted, mark, custody)
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn describes_grant(
        self, action: CohortAction, catalog: InstanceId, capacity: u32, ordinal: nat, root: RootEffect, available: nat,
        prior_access: Option<RosterAccess>, closing: Option<((InstanceId, nat), usize, (nat, ThreadView))>,
    ) -> bool {
        &&& self.actor.is_none() && self.idle.is_none()
        &&& self.access.is_some() == prior_access.is_some()
        &&& self.direct.is_some() == self.member.is_some()
        &&& self.member.is_some() == (action == CohortAction::Admit)
        &&& self.drain.is_some() == (action == CohortAction::Drain)
        &&& match action {
            CohortAction::Push => {
                let prior = prior_access.unwrap();
                &&& prior.advanced(self.access.unwrap(), ordinal, 1int)
                &&& prior.private() ==> prior.count(ordinal) == available
            },
            CohortAction::Admit => {
                let prior = prior_access.unwrap();
                &&& prior.private() ==> prior.count(ordinal) == available && prior.count(ordinal) > 0
                &&& prior.advanced(self.access.unwrap(), ordinal, -1int)
            },
            CohortAction::Drain => {
                let prior = prior_access.unwrap();
                &&& prior.private() ==> prior.count(ordinal) == available
                &&& prior.private() ==> prior.order(ordinal) == root.drain.unwrap().0.order()
                &&& prior.scoped() ==> self.access.unwrap().observation().prior[ordinal] == root.drain.unwrap().0.order()
                &&& prior.advanced(self.access.unwrap(), ordinal, -(available as int))
            },
            _ => self.access == prior_access,
        }
        &&& (self.member.is_none() && self.drain.is_none()) ==> {
            self.enrolled.is_none() || self.enrolled.unwrap().0 == self.enrolled.unwrap().1
        }
        &&& self.member.is_some() ==> {
            let (actor, idle) = self.member.unwrap();
            &&& self.direct.unwrap().instance_id() == catalog && self.direct.unwrap().element() == actor.key()
            &&& actor.key() < capacity
            &&& actor.instance_id() == catalog && actor.value() == Self::appointed_as(ordinal, actor.key(), root.pop.unwrap().1.key(), closing)
            &&& idle.instance_id() == catalog && idle.key() == actor.key() && idle.value().is_none()
            &&& self.enrolled.is_some() && self.enrolled.unwrap().1
                == self.enrolled.unwrap().0.insert(actor.key(), root.pop.unwrap().1.key())
            &&& !self.enrolled.unwrap().0.dom().contains(actor.key())
        }
        &&& self.drain.is_some() ==> {
            let actors = self.drain.unwrap();
            &&& self.enrolled.is_some() && self.enrolled.unwrap().1 == self.enrolled.unwrap().0.union_prefer_right(
                Map::new(actors.dom(), |_id: nat| root.drain.unwrap().1.key()))
            &&& actors.dom().len() == available
            &&& actors.dom().disjoint(self.enrolled.unwrap().0.dom())
            &&& Self::drain_grant(catalog, capacity, ordinal, root.drain.unwrap().1.key(), actors, closing)
        }
    }
}

pub(in crate::pool::banked_lifo) proof fn move_cohort_actors(
    action: CohortAction, registration: (InstanceId, nat, InstanceId), selector: InstanceId,
    encoding: Encoding, previous: (u32, usize), next: (u32, usize),
    slot: u32, raw: Option<nat>, head_ns: int, backing_ns: int, root: RootEffect,
    prior_chain: RootChain, updated: RootChain,
    tracked actors: HeldActors,
    tracked edit: CohortActorEdit<'_>, tracked returned: Option<RawActorRight>,
    tracked credit: OpenInvariantCredit, tracked enrolled: &mut EnrolledActors,
) -> (tracked moved: (HeldActors, CohortActorEffect))
    requires
        action.allows(encoding, previous, next),
        prior_chain.applied(action, updated),
        action == CohortAction::Push ==> updated.tip().0 == slot,
        action == CohortAction::Drain ==> root.drain.unwrap().0.order() == prior_chain.available_order(),
        prior_chain.available_order().len() == previous.0,
        updated.available_order().len() == next.0,
        matches!(action, CohortAction::Admit | CohortAction::Drain) ==> old(enrolled).instance_id() == registration.0,
        edit.accepts(action, registration.0, encoding.capacity(), slot, raw, head_ns, backing_ns),
        actors.0.id() == registration.2 && actors.1.instance_id() == registration.2,
        actors.1.roster().is_some(), actors.1.lease().is_none(),
        ({
            let held = actors.1.roster().unwrap();
            &&& held.0.id() == registration.0 && held.0.capacity() == encoding.capacity()
            &&& registered_roster(held.0, registration.1, selector, held.1, held.2)
            &&& records_order(held, registration.1, prior_chain.available_order())
            &&& held.1.dom().len() == previous.0
        }),
        action == CohortAction::Admit ==> root.pop.is_some()
            && root.pop.unwrap().1.key().pending == root.pop.unwrap().0.instance()
            && root.pop.unwrap().1.key().member == MemberId::Pop(root.pop.unwrap().0.id()),
        action == CohortAction::Drain ==> root.drain.is_some()
            && root.drain.unwrap().1.key().pending == root.drain.unwrap().0.instance()
            && root.drain.unwrap().1.key().member == MemberId::Drain,
        returned.is_some() == raw.is_some(),
        returned.is_some() ==> {
            let right = returned.unwrap();
            &&& right.instance_id() == registration.0 && right.key() == raw.unwrap()
            &&& right.value().is_none()
        },
    ensures
        moved.0.0 == actors.0 && moved.0.1.instance_id() == registration.2,
        moved.0.1.roster().is_some(), moved.0.1.lease().is_none(),
        moved.0.1.closure() == actors.1.closure(),
        ({
            let before = actors.1.roster().unwrap().2.value().transfers;
            let after = moved.0.1.roster().unwrap().2.value().transfers;
            if matches!(action, CohortAction::Remove | CohortAction::Clear) { before == after }
            else { before < after }
        }),
        ({
            let held = moved.0.1.roster().unwrap();
            &&& held.0.id() == registration.0 && held.0.capacity() == encoding.capacity()
            &&& registered_roster(held.0, registration.1, selector, held.1, held.2)
            &&& records_order(held, registration.1, updated.available_order())
            &&& held.1.dom().len() == next.0
        }),
        moved.1.for_transition(action, registration.0, encoding.capacity(), registration.1, root, previous.0 as nat, edit.access, slot),
        action == CohortAction::Push && edit.access.unwrap().scoped() ==>
            moved.1.access.unwrap().observation().reserved_prefix == prior_chain.order().len() - prior_chain.available_order().len(),
        final(enrolled).instance_id() == old(enrolled).instance_id(),
        moved.1.enrolled.is_some() ==> moved.1.enrolled == Some((old(enrolled).value(), final(enrolled).value())),
        moved.1.enrolled.is_none() ==> final(enrolled).value() == old(enrolled).value(),
    opens_invariants edit.namespaces()
{
    reveal(RootChain::applied);
    if edit.authority.is_some() {
        let tracked authority = edit.authority.tracked_unwrap();
        let tracked access = edit.access.tracked_unwrap();
        let tracked incoming = if action == CohortAction::Push {
            let tracked actor = edit.actor.tracked_unwrap();
            let tracked idle = if returned.is_some() { returned.tracked_unwrap() }
                else { edit.idle.tracked_unwrap() };
            Some((actor, idle))
        } else { None };
        let tracked (storage, mut roster) = actors;
        let tracked (held, closure) = storage.take(&mut roster);
        let tracked applied;
        open_atomic_invariant_in_proof!(credit => authority.inner() => ledger => {
            applied = apply_cohort_actors(action, registration.1, selector, slot, root, prior_chain.available_order(), updated.available_order(),
                (prior_chain.order().len() - prior_chain.available_order().len()) as nat, held, &mut ledger, incoming, enrolled, access);
        });
        let tracked (now, effects) = applied;
        storage.put(&mut roster, now, closure);
        ((storage, roster), effects)
    } else {
        (actors, CohortActorEffect::unchanged(edit))
    }
}

pub(in crate::pool::banked_lifo) proof fn apply_cohort_actors(
    action: CohortAction, ordinal: nat, selector: InstanceId, published_slot: u32, root: RootEffect,
    prior: Seq<u32>, order: Seq<u32>, reserved_prefix: nat,
    tracked actors: HeadActorState, tracked ledger: &mut RosterState, tracked incoming: Option<SlotActors>,
    tracked enrolled: &mut EnrolledActors, tracked access: RosterAccess,
) -> (tracked applied: (HeadActorState, CohortActorEffect))
    requires
        matches!(action, CohortAction::Push | CohortAction::Admit | CohortAction::Drain),
        matches!(action, CohortAction::Admit | CohortAction::Drain) ==> old(enrolled).instance_id() == actors.0.id(),
        old(ledger).0.id() == actors.0.id() && old(ledger).1.instance_id() == actors.0.id(),
        access.valid() && access.id() == actors.0.id(),
        registered_roster(actors.0, ordinal, selector, actors.1, actors.2),
        action == CohortAction::Drain ==> root.drain.unwrap().0.order() == prior,
        records_order(actors, ordinal, prior), prior.len() == actors.1.dom().len(),
        match action {
            CohortAction::Push => order.len() == prior.len() + 1 && order.drop_first() == prior
                && !prior.contains(published_slot)
                && ((order[0] == published_slot) == (reserved_prefix == 0)),
            CohortAction::Admit => prior.len() > 0 && order == prior.drop_first(),
            CohortAction::Drain => order.len() == 0,
            _ => false,
        },
        incoming.is_some() == (action == CohortAction::Push),
        incoming.is_some() ==> reserved(actors.0.id(), published_slot, incoming.unwrap()),
        action == CohortAction::Admit ==> root.pop.is_some() && !actors.1.dom().is_empty()
            && root.pop.unwrap().1.key().pending == root.pop.unwrap().0.instance()
            && root.pop.unwrap().1.key().member == MemberId::Pop(root.pop.unwrap().0.id()),
        action == CohortAction::Drain ==> root.drain.is_some() && !actors.1.dom().is_empty()
            && root.drain.unwrap().1.key().pending == root.drain.unwrap().0.instance()
            && root.drain.unwrap().1.key().member == MemberId::Drain,
    ensures
        final(ledger).0 == old(ledger).0 && final(ledger).1.instance_id() == old(ledger).1.instance_id(),
        applied.0.0 == actors.0, records_order(applied.0, ordinal, order), final(enrolled).instance_id() == old(enrolled).instance_id(),
        applied.0.2.value().transfers > actors.2.value().transfers,
        applied.1.enrolled == Some((old(enrolled).value(), final(enrolled).value())),
        registered_roster(applied.0.0, ordinal, selector, applied.0.1, applied.0.2),
        action == CohortAction::Push ==> access.installed(applied.1.access.unwrap(), ordinal, published_slot),
        access.scoped() ==> applied.1.access.unwrap().observation().reserved_prefix == reserved_prefix,
        applied.1.describes(action, actors.0.id(), actors.0.capacity(), ordinal, root, actors.1.dom().len(), Some(access)),
        match action {
            CohortAction::Push => applied.0.1.dom().len() == actors.1.dom().len() + 1,
            CohortAction::Admit => applied.0.1.dom().len() + 1 == actors.1.dom().len(),
            CohortAction::Drain => applied.0.1.dom().is_empty(),
            _ => false,
        },
{
    let tracked (catalog, mut parked, ticket, ordered) = actors;
    let tracked mut access = access;
    let tracked recorded = access.record_order(ordinal, ordered, order, reserved_prefix);
    if action == CohortAction::Drain && prior.len() == 1 {
        assert(prior.drop_first() =~= order);
    }
    match action {
        CohortAction::Push => {
            let tracked (actor, idle) = incoming.tracked_unwrap();
            let tracked right = catalog.park_actor(ordinal, selector, published_slot, actor, idle, &mut parked, ticket, &mut ledger.1, &mut access);
            ((catalog, parked, right, recorded), CohortActorEffect { member: None, direct: None, drain: None, actor: None, idle: None, access: Some(access),
                enrolled: Some((enrolled.value(), enrolled.value())) })
        },
        CohortAction::Admit => {
            let member = root.pop.unwrap().1.key();
            let ghost before = enrolled.value();
            let tracked (actor, idle, right, direct) = catalog.grant_actor(ordinal, selector, member, &mut parked, ticket, &mut ledger.1, enrolled, &mut access);
            ((catalog, parked, right, recorded), CohortActorEffect { member: Some((actor, idle)), direct: Some(direct), drain: None, actor: None, idle: None, access: Some(access),
                enrolled: Some((before, enrolled.value())) })
        },
        CohortAction::Drain => {
            let member = root.drain.unwrap().1.key();
            let ghost before = enrolled.value();
            let tracked (batch, right) = catalog.grant_drain(ordinal, selector, member, parked, ticket, &mut ledger.1, enrolled, &mut access);
            ((catalog, Map::tracked_empty(), right, recorded), CohortActorEffect { member: None, direct: None, drain: Some(batch), actor: None, idle: None, access: Some(access),
                enrolled: Some((before, enrolled.value())) })
        },
        _ => proof_from_false(),
    }
}

} // verus!
