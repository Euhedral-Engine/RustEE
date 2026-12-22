// verus: proven
//! Ownership of the actual references moved from the swap to the decrement.

use crate::pool::banked_lifo::trusted::debt_calls::{
    DebtCommitted, DebtCustody, DebtKey, DebtPayment, DebtState, paid_matches,
};
use crate::pool::banked_lifo::trusted::refs_model::{RecordDecrement, ReferenceUnits, ref_model};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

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

    pub closed spec fn owns_original(self) -> bool { self.obligation.value() == self.units }

    pub(in crate::pool::banked_lifo) proof fn borrow_units(tracked &self) -> (tracked units: &ReferenceUnits)
        ensures *units == self.snapshot(),
    {
        &self.units
    }

    pub(in crate::pool::banked_lifo::references::release) proof fn release_parts(tracked self)
        -> (tracked parts: (ReferenceUnits, DebtPayment))
        requires self.owns_original(),
        ensures
            parts.0 == self.snapshot() && parts.1.value() == self.snapshot(),
            parts.1.instance_id() == self.instance_id(), parts.1.key() == self.key(),
    {
        (self.units, self.obligation)
    }
}

impl DebtCustody {
    pub(in crate::pool::banked_lifo) proof fn withdraw(
        tracked state: &mut DebtState, tracked commit: &DebtCommitted, tracked paid: ref_model::exchanges,
    ) -> (tracked checkout: Option<PredecessorPayment>)
        requires
            old(state).0.id() == old(state).1.instance_id() && old(state).0.id() == commit.instance_id(),
            !old(state).1.value().paid.dom().contains(commit.key()),
            paid_matches(commit.key(), commit.value(), paid),
        ensures
            final(state).0 == old(state).0, final(state).1.instance_id() == old(state).1.instance_id(),
            final(state).1.value().paid.get(commit.key()) == Some(paid),
            checkout.is_some() == commit.value().units.is_some(),
            checkout.is_some() ==> {
                let payment = checkout.unwrap();
                &&& payment.instance_id() == commit.instance_id() && payment.key() == commit.key()
                &&& payment.snapshot() == commit.value().units.unwrap() && payment.owns_original()
                &&& final(state).1.value().paying.get(payment.key()) == Some(payment.snapshot())
            },
    {
        let tracked (Tracked(mut payments), Tracked(predecessor)) =
            state.0.withdraw(commit.key(), commit.value(), paid, &mut state.1, commit, paid);
        if commit.value().units.is_some() {
            let tracked obligation = payments.remove(commit.key());
            Some(PredecessorPayment { units: predecessor.tracked_unwrap(), obligation })
        } else {
            None
        }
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

    pub closed spec fn units(self) -> ReferenceUnits { self.payment.value() }

    pub closed spec fn entered(self) -> ThreadView { self.entered }

    pub closed spec fn amount(self) -> u64 { self.amount }

    pub closed spec fn decrement(self) -> RecordDecrement { self.decrement }

    pub(in crate::pool::banked_lifo::references::release) proof fn capture(
        tracked payment: DebtPayment, entered: ThreadView, amount: u64, decrement: RecordDecrement,
    ) -> (tracked counted: Self)
        ensures
            counted.instance_id() == payment.instance_id(), counted.key() == payment.key(),
            counted.units() == payment.value(), counted.entered() == entered,
            counted.amount() == amount, counted.decrement() == decrement,
    {
        Self { payment, entered, amount, decrement }
    }

    pub(in crate::pool::banked_lifo) proof fn into_payment(tracked self) -> (tracked payment: DebtPayment)
        ensures payment.instance_id() == self.instance_id(), payment.key() == self.key(), payment.value() == self.units(),
    {
        self.payment
    }
}

} // verus!
