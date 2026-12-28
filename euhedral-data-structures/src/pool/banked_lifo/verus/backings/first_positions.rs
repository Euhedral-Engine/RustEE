// verus: proven
//! Shared actor custody for proposals and checked-out predecessor payments.

use vstd::prelude::*;

use super::super::UniqueKeyValueToken;
use super::super::debt_calls::DebtKey;
use super::super::id_model::OccupationId;
use super::super::refs_model::{EscrowRight, ReferenceUnits};
use super::super::slot_actors::SlotActor;
use super::{BackingKey, BackingLedger, BackingPred, BackingState, backings};
use crate::pool::banked_lifo::custody::RootRetirement;
use vstd::invariant::InvariantPredicate;
use vstd::tokens::InstanceId;

verus! {

pub ghost enum FirstPositionKind {
    Proposal,
    Payment(DebtKey),
    Retiring(nat, (InstanceId, nat)),
}

pub ghost struct FirstPosition {
    pub occupation: OccupationId,
    pub kind: FirstPositionKind,
    pub actor: SlotActor,
}

impl FirstPosition {
    pub open spec fn permits(self) -> bool {
        match self.kind {
            FirstPositionKind::Proposal => self.actor.value().can_sponsor_record(),
            FirstPositionKind::Payment(key) => self.actor.value().may_pay(key),
            FirstPositionKind::Retiring(_, _) => self.actor.value().can_pay_debt() && !(self.actor.value() is Closing),
        }
    }
}

pub(in crate::pool::banked_lifo) type FirstPositionTicket = backings::first_tickets;

impl backings::Instance {
    pub(in crate::pool::banked_lifo) proof fn reserve_first_position(
        tracked &self, tracked state: &mut backings::state,
        occupation: OccupationId, kind: FirstPositionKind, tracked mut actor: SlotActor,
    ) -> (tracked ticket: FirstPositionTicket)
        requires
            old(state).instance_id() == self.id(), actor.instance_id() == self.catalog(),
            (FirstPosition { occupation, kind, actor }).permits(),
        ensures
            ticket.instance_id() == self.id(), ticket.key() == actor.key(),
            ticket.value() == (FirstPosition { occupation, kind, actor }),
            final(state).instance_id() == self.id(),
            final(state).value() == (BackingLedger {
                first_positions: old(state).value().first_positions.insert(actor.key(), ticket.value()),
                ..old(state).value()
            }),
    {
        let id = actor.key();
        if state.value().first_positions.dom().contains(id) {
            let tracked prior = self.borrow_first_actor(id, state);
            actor.unique(prior);
            assert(false);
        }
        let position = FirstPosition { occupation, kind, actor };
        self.lodge_first(id, position, state, actor)
    }

    pub(in crate::pool::banked_lifo) proof fn return_first_position(
        tracked &self, tracked state: &mut backings::state, tracked ticket: FirstPositionTicket,
    ) -> (tracked actor: SlotActor)
        requires old(state).instance_id() == self.id(), ticket.instance_id() == self.id(),
            !(ticket.value().kind is Retiring),
        ensures
            actor == ticket.value().actor, actor.instance_id() == self.catalog(), actor.key() == ticket.key(),
            actor.value().can_pay_debt(),
            ticket.value().kind == FirstPositionKind::Proposal ==> actor.value().can_sponsor_record(),
            final(state).instance_id() == self.id(),
            final(state).value() == (BackingLedger {
                first_positions: old(state).value().first_positions.remove(ticket.key()),
                ..old(state).value()
            }),
    {
        self.check_first_ticket(ticket.key(), ticket.value(), state, &ticket);
        self.collect_first(ticket.key(), ticket.value(), state, ticket)
    }
}


/// A winner replacing or clearing a record must keep the actor's first
/// position until the old structural units have been released. The inline
/// head has no physical record and needs no position.
pub(in crate::pool::banked_lifo) tracked struct RetiringRoot {
    tracked ticket: Option<FirstPositionTicket>,
    tracked escrow: Option<EscrowRight>,
    tracked idle: Option<SlotActor>,
}

impl RetiringRoot {
    pub(in crate::pool::banked_lifo) closed spec fn actor(self) -> SlotActor {
        if self.ticket.is_some() { self.ticket.unwrap().value().actor } else { self.idle.unwrap() }
    }

    pub(in crate::pool::banked_lifo) closed spec fn protects(
        self, backing: InstanceId, root: Option<ReferenceUnits>, amount: nat,
    ) -> bool {
        &&& self.ticket.is_some() == root.is_some()
        &&& self.escrow.is_some() == root.is_some()
        &&& root.is_some() ==> {
            &&& self.escrow.unwrap().instance_id() == root.unwrap().publication.instance_id()
            &&& self.escrow.unwrap().key() == root.unwrap().birth
        }
        &&& self.idle.is_some() == root.is_none()
        &&& self.ticket.is_some() ==> {
            let held = self.ticket.unwrap();
            let units = root.unwrap();
            &&& held.instance_id() == backing && held.key() == self.actor().key()
            &&& held.value().occupation == units.publication.value().binding.occupation
            &&& held.value().kind == FirstPositionKind::Retiring(amount, (units.publication.instance_id(), units.birth))
        }
    }

    pub(in crate::pool::banked_lifo) proof fn joined(
        self, backing: InstanceId, before: ReferenceUnits, after: ReferenceUnits, amount: nat,
    )
        requires
            self.protects(backing, Some(before), amount),
            before.publication == after.publication, before.birth == after.birth,
        ensures self.protects(backing, Some(after), amount),
    {}

    pub(in crate::pool::banked_lifo) proof fn idle(tracked actor: SlotActor) -> (tracked hold: Self)
        ensures hold.actor() == actor,
            forall|backing: InstanceId, amount: nat| #[trigger] hold.protects(backing, None, amount),
    {
        Self { ticket: None, idle: Some(actor), escrow: None }
    }

    pub(in crate::pool::banked_lifo) proof fn reserve(
        tracked backing: &mut BackingState, tracked actor: SlotActor, root: Option<ReferenceUnits>,
        amount: nat, key: BackingKey, tracked escrow: Option<EscrowRight>, tracked ending: Option<super::FrontAllocation>,
    ) -> (tracked hold: Self)
        requires BackingPred::moving_inv(key, *old(backing)), actor.instance_id() == key.2, actor.value().can_pay_debt(),
            !(actor.value() is Closing),
            escrow.is_some() == root.is_some(), ending.is_some() == root.is_some(),
            ending.is_some() ==> {
                let plan = ending.unwrap().value();
                &&& ending.unwrap().instance_id() == key.1
                &&& plan.allocation.publication == (root.unwrap().publication.instance_id(), root.unwrap().birth)
                &&& plan.allocation.occupation == root.unwrap().publication.value().binding.occupation
                &&& plan.allocation.available + 1 == amount
                &&& old(backing).1.1.1.1.0.value().confirmed(plan)
            },
            root.is_some() ==> {
                &&& escrow.unwrap().instance_id() == root.unwrap().publication.instance_id()
                &&& escrow.unwrap().key() == root.unwrap().birth
            },
        ensures
            final(backing).1.1.1.1.0.value().moving == if ending.is_some() {
                old(backing).1.1.1.1.0.value().moving.remove(ending.unwrap().key())
            } else { old(backing).1.1.1.1.0.value().moving },
            hold.actor() == actor, hold.protects(key.1, root, amount),
            BackingPred::moving_inv(key, *final(backing)), final(backing).0 == old(backing).0,
    {
        if root.is_some() {
            BackingPred::project_rejected_census(*backing);
            let occupation = root.unwrap().publication.value().binding.occupation;
            let publication = (root.unwrap().publication.instance_id(), root.unwrap().birth);
            let tracked right = backing.0.reserve_first_position(
                &mut backing.1.0, occupation, FirstPositionKind::Retiring(amount, publication), actor,
            );
            let tracked front = ending.tracked_unwrap();
            backing.0.withdraw_root(front.key(), front.value(), right.key(), right.value(),
                &mut backing.1.1.1.1.0, front, &right);
            BackingPred::seal_rejected_census(*backing);
            Self { ticket: Some(right), idle: None, escrow }
        } else {
            Self::idle(actor)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn into_idle(tracked self, backing: InstanceId, amount: nat)
        -> (tracked actor: SlotActor)
        requires self.protects(backing, None, amount),
        ensures actor == self.actor(),
    {
        self.idle.tracked_unwrap()
    }


    pub(in crate::pool::banked_lifo) proof fn settle(
        tracked self, tracked backing: &mut BackingState, tracked receipt: RootRetirement,
        root: ReferenceUnits, amount: nat,
    ) -> (tracked actor: SlotActor)
        requires
            BackingPred::well_formed(*old(backing), old(backing).0.id()),
            self.protects(old(backing).0.id(), Some(root), amount),
            receipt.publication() == (root.publication.instance_id(), root.birth),
            receipt.returned_at().is_none() ==> old(backing).1.1.1.1.0.value().covered(receipt.principal()),
            receipt.matches_position(FirstPosition {
                actor: self.actor(), occupation: root.publication.value().binding.occupation,
                kind: FirstPositionKind::Retiring(amount, (root.publication.instance_id(), root.birth)),
            }),
        ensures
            BackingPred::well_formed(*final(backing), old(backing).0.id()),
            final(backing).0 == old(backing).0, actor == self.actor(),
    {
        BackingPred::project_rejected_census(*backing);
        let tracked ticket = self.ticket.tracked_unwrap();
        receipt.project_position(ticket.value());
        let tracked pair = (receipt, self.escrow.tracked_unwrap());
        let tracked restored = backing.0.collect_retirement(ticket.key(), ticket.value(), pair,
            &mut backing.1.0, &mut backing.1.1.1.1.0, ticket, pair);
        BackingPred::seal_rejected_census(*backing);
        restored
    }
}

} // verus!
