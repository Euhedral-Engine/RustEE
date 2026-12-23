// verus: proven
//! Shared actor custody for proposals and checked-out predecessor payments.

use vstd::prelude::*;

use super::super::UniqueKeyValueToken;
use super::super::debt_calls::DebtKey;
use super::super::id_model::OccupationId;
use super::super::slot_actors::SlotActor;
use super::{BackingLedger, backings};

verus! {

pub ghost enum FirstPositionKind {
    Proposal,
    Payment(DebtKey),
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
            FirstPositionKind::Payment(_) => self.actor.value().can_pay_debt(),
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
        ensures
            actor == ticket.value().actor, actor.instance_id() == self.catalog(), actor.key() == ticket.key(),
            final(state).instance_id() == self.id(),
            final(state).value() == (BackingLedger {
                first_positions: old(state).value().first_positions.remove(ticket.key()),
                ..old(state).value()
            }),
    {
        self.collect_first(ticket.key(), ticket.value(), state, ticket)
    }
}

} // verus!
