// verus: proven
//! Ownership of the actual references moved from the swap to the decrement.

use crate::pool::banked_lifo::references::ReferenceCount;
use crate::pool::banked_lifo::trusted::backings::{
    BackingLedger, BackingPred, BackingState, FirstPosition, FirstPositionKind, MemberKey, UnitRow,
};
use crate::pool::banked_lifo::trusted::debt_calls::{
    DebtCommitted, DebtCustody, DebtKey, DebtPayment, DebtState, PayingDebt, paid_matches,
};
use crate::pool::banked_lifo::trusted::refs_model::{RecordDecrement, ReferenceUnits, ref_model};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use crate::pool::banked_lifo::trusted::SlotActor;

verus! {

/// The helper holds the original references and the obligation to release them as one unit.
pub(in crate::pool::banked_lifo) tracked struct PredecessorPayment {
    tracked units: ReferenceUnits,
    tracked obligation: DebtPayment,
}

impl PredecessorPayment {
    pub closed spec fn snapshot(self) -> ReferenceUnits { self.units }

    pub closed spec fn instance_id(self) -> InstanceId { self.obligation.instance_id() }

    pub closed spec fn key(self) -> DebtKey { self.obligation.key() }

    pub closed spec fn actor(self) -> Option<SlotActor> { self.obligation.value().actor }

    pub closed spec fn owns_original(self) -> bool { self.obligation.value().units == self.units }

    pub(in crate::pool::banked_lifo) proof fn borrow_units(tracked &self) -> (tracked units: &ReferenceUnits)
        ensures *units == self.snapshot(),
    {
        &self.units
    }

    pub(in crate::pool::banked_lifo::references::release) proof fn release_parts(tracked self)
        -> (tracked parts: (ReferenceUnits, DebtPayment))
        requires self.owns_original(),
        ensures
            parts.0 == self.snapshot() && parts.1.value().units == self.snapshot(),
            parts.1.value().actor == self.actor(),
            parts.1.instance_id() == self.instance_id(), parts.1.key() == self.key(),
    {
        (self.units, self.obligation)
    }
}

impl DebtCustody {
    pub(in crate::pool::banked_lifo) proof fn withdraw(
        tracked state: &mut DebtState, tracked backing: &mut BackingState, tracked commit: &DebtCommitted, tracked paid: ref_model::exchanges,
        tracked actor: Option<SlotActor>,
    ) -> (tracked taken: (Option<PredecessorPayment>, Option<SlotActor>, ref_model::unpaid))
        requires
            old(state).0.id() == old(state).1.0.instance_id() && old(state).0.id() == commit.instance_id(),
            !old(state).1.0.value().paid.dom().contains(commit.key()),
            paid_matches(commit.key(), commit.value(), paid),
            commit.value().units.is_some() ==> actor.is_some(),
            old(backing).0.id() == old(state).0.backing(), old(backing).1.0.instance_id() == old(backing).0.id(),
            BackingPred::catalog_matches(*old(backing)), BackingPred::accounts_rejected(*old(backing)),
            actor.is_some() ==> actor.unwrap().value().may_pay(commit.key()) && actor.unwrap().instance_id() == old(backing).0.catalog(),
        ensures
            final(state).0 == old(state).0, final(state).1.1 == old(state).1.1, final(state).1.0.instance_id() == old(state).1.0.instance_id(),
            final(state).1.0.value().paid.get(commit.key()) == Some(paid),
            BackingPred::catalog_matches(*final(backing)), BackingPred::accounts_rejected(*final(backing)),
            final(backing).0 == old(backing).0 && final(backing).1.1 == old(backing).1.1,
            final(backing).1.0.instance_id() == old(backing).1.0.instance_id(),
            final(backing).1.0.value() == (BackingLedger {
                first_positions: if actor.is_some() && commit.value().units.is_some() {
                    old(backing).1.0.value().first_positions.insert(actor.unwrap().key(), FirstPosition {
                        occupation: commit.value().units.unwrap().occupation(), kind: FirstPositionKind::Payment(commit.key()),
                        actor: actor.unwrap(),
                    })
                } else { old(backing).1.0.value().first_positions },
                ..old(backing).1.0.value()
            }),
            taken.2.instance_id() == commit.key().0, taken.2.element() == commit.key().1,
            taken.0.is_some() == commit.value().units.is_some(),
            taken.1 == if taken.0.is_some() { None } else { actor },
            taken.0.is_some() ==> {
                let payment = taken.0.unwrap();
                &&& payment.instance_id() == commit.instance_id() && payment.key() == commit.key()
                &&& payment.snapshot() == commit.value().units.unwrap() && payment.owns_original()
                &&& payment.actor() == actor && payment.actor().is_some()
                &&& payment.actor().unwrap().instance_id() == old(backing).0.catalog()
                &&& final(state).1.0.value().paying.get(payment.key()) == Some(PayingDebt { units: payment.snapshot(), actor })
            },
    {
        let tracked (actor, returned) = if commit.value().units.is_some() { (actor, None) } else { (None, actor) };
        let tracked mut rights = Map::tracked_empty();
        BackingPred::project_rejected_census(*backing);
        let ghost ticket;
        if actor.is_some() {
            let tracked mut sponsor = actor.tracked_unwrap();
            Self::exclude_owned_actor(state, backing, &mut sponsor, state.1.0.value().paying.dom());
            let occupation = commit.value().units.unwrap().occupation();
            let tracked loan = backing.0.reserve_first_position(&mut backing.1.0,
                occupation, FirstPositionKind::Payment(commit.key()), sponsor);
            ticket = Some(loan);
            rights.tracked_insert(commit.key(), loan);
        } else {
            ticket = None;
        }
        BackingPred::seal_rejected_census(*backing);

        let tracked (Tracked(mut payments), Tracked(predecessor)) =
            state.0.withdraw(commit.key(), commit.value(), paid, ticket, &mut state.1.0, commit, paid, rights);
        let tracked checkout = if commit.value().units.is_some() {
            let tracked obligation = payments.remove(commit.key());
            Some(PredecessorPayment { units: predecessor.0.tracked_unwrap(), obligation })
        } else {
            None
        };
        (checkout, returned, predecessor.1)
    }
}

/// Only the physical count release can certify a member's units. A winning
/// removal consumes both the member's units and the rest of the old root.
pub(in crate::pool::banked_lifo) tracked struct MemberDecrement {
    ghost key: MemberKey,
    ghost departing: bool,
    ghost unit: ReferenceUnits,
    ghost decrement: RecordDecrement,
}

impl MemberDecrement {
    pub closed spec fn decrement(self) -> RecordDecrement { self.decrement }

    pub closed spec fn covers(self, key: MemberKey, unit: ReferenceUnits, departing: bool) -> bool {
        self.key == key && self.unit == unit && self.departing == departing
    }

    pub(in crate::pool::banked_lifo::references::release) proof fn capture(
        tracked row: &UnitRow, held: ReferenceUnits, decrement: RecordDecrement,
        count: &ReferenceCount, amount: u64, entered: ThreadView,
    ) -> (tracked issued: Self)
        requires
            row.included_in(held), held.acquired(count, entered, amount),
            decrement.witnessed(count, amount, entered),
            decrement.subject == ((held.publication.instance_id(), held.birth), held.publication.value()),
        ensures
            issued.covers(row.key(), row.unit().unwrap(), row.departing.is_some()),
            issued.decrement() == decrement,
    {
        Self { key: row.key(), departing: row.departing.is_some(), unit: row.unit().unwrap(), decrement }
    }
}

/// Affine evidence from the physical decrement of this checkout's references.
pub(in crate::pool::banked_lifo) tracked struct DebtCountRelease {
    tracked payment: DebtPayment,
    ghost entered: ThreadView,
    ghost amount: u64,
    ghost decrement: RecordDecrement,
}

impl DebtCountRelease {
    pub closed spec fn instance_id(self) -> InstanceId { self.payment.instance_id() }

    pub closed spec fn key(self) -> DebtKey { self.payment.key() }

    pub closed spec fn units(self) -> ReferenceUnits { self.payment.value().units }

    pub closed spec fn actor(self) -> Option<SlotActor> { self.payment.value().actor }

    pub closed spec fn entered(self) -> ThreadView { self.entered }

    pub closed spec fn amount(self) -> u64 { self.amount }

    pub closed spec fn decrement(self) -> RecordDecrement { self.decrement }

    pub(in crate::pool::banked_lifo::references::release) proof fn capture(
        tracked payment: DebtPayment, entered: ThreadView, amount: u64, decrement: RecordDecrement,
    ) -> (tracked counted: Self)
        ensures
            counted.instance_id() == payment.instance_id(), counted.key() == payment.key(),
            counted.units() == payment.value().units, counted.actor() == payment.value().actor, counted.entered() == entered,
            counted.amount() == amount, counted.decrement() == decrement,
    {
        Self { payment, entered, amount, decrement }
    }

    pub(in crate::pool::banked_lifo) proof fn into_payment(tracked self) -> (tracked payment: DebtPayment)
        ensures payment.instance_id() == self.instance_id(), payment.key() == self.key(), payment.value().units == self.units(), payment.value().actor == self.actor(),
    {
        self.payment
    }
}

} // verus!
