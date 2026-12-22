// verus: proven
//! Predecessor settlement evidence carried through cohort operations.

use super::super::BankedLifo;
use crate::pool::banked_lifo::trusted::debt_calls::{
    DebtCommitted, DebtCustody, DebtDischarged, DebtKey, DebtSettlement,
};
use crate::pool::banked_lifo::trusted::inventory::{Revision, bitmap_inventory};
use crate::pool::banked_lifo::trusted::refs_model::RecordPublication;
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

pub(in crate::pool::banked_lifo) tracked struct DebtSettlementReceipt {
    ghost trace: DebtSettlement,
    ghost finished: ThreadView,
    tracked discharged: Option<DebtDischarged>,
    tracked returned: Option<bitmap_inventory::samples>,
}

impl DebtSettlementReceipt {
    pub closed spec fn trace(self) -> DebtSettlement { self.trace }

    pub closed spec fn finished(self) -> ThreadView { self.finished }

    pub closed spec fn discharged(self) -> Option<DebtDischarged> { self.discharged }

    pub closed spec fn returned(self) -> Option<bitmap_inventory::samples> { self.returned }

    pub(in crate::pool::banked_lifo) open spec fn for_head(
        self, lifo: &BankedLifo, subject: Option<(DebtKey, RecordPublication)>,
        commit: Option<&DebtCommitted>, finished: ThreadView,
    ) -> bool {
        let trace = self.trace();
        &&& trace.subject == subject
        &&& trace.predecessor == if commit.is_some() { commit.unwrap().value().install.previous_origin } else { None }
        &&& finished.contains(self.finished())
        &&& self.discharged() == trace.discharged
        &&& self.discharged().is_some() == trace.decremented.is_some()
        &&& self.discharged().is_some() ==> {
            &&& commit.is_some()
            &&& self.discharged().unwrap().instance_id() == lifo.debt_id()
            &&& self.discharged().unwrap().key() == commit.unwrap().key()
        }
        &&& self.exact_return(lifo)
    }

    pub(in crate::pool::banked_lifo) open spec fn exact_return(self, lifo: &BankedLifo) -> bool {
        let trace = self.trace();
        &&& self.returned().is_some() == trace.returned.is_some()
        &&& self.returned().is_some() ==> {
            let (physical, entered) = trace.returned.unwrap();
            let sample = self.returned().unwrap();
            &&& self.discharged().is_some()
            &&& self.returned() == self.discharged().unwrap().value().bitmap_receipt()
            &&& trace.predecessor.is_some()
            &&& physical.occupation == trace.predecessor.unwrap().1.binding.occupation
            &&& lifo.free_records.released_at_revision(physical.occupation.index as usize, physical,
                sample, entered, self.finished())
            &&& !Revision::of(sample).has_occupation(physical.occupation)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn returned_sample(tracked &self)
        -> (tracked sample: Option<bitmap_inventory::samples>)
        ensures sample == self.returned(),
    {
        if self.returned.is_some() {
            Some(self.returned.tracked_borrow().clone())
        } else {
            None
        }
    }

    pub(in crate::pool::banked_lifo) proof fn capture(
        tracked lifo: &BankedLifo, trace: DebtSettlement,
        tracked discharged: Option<DebtDischarged>, finished: ThreadView,
        tracked credit: OpenInvariantCredit,
    ) -> (tracked receipt: Self)
        requires
            lifo.owns_debt_registry(),
            discharged == trace.discharged,
            trace.returned.is_some() ==> discharged.is_some(),
            discharged.is_some() ==> {
                let paid = discharged.unwrap();
                let units = paid.value().units();
                &&& paid.instance_id() == lifo.debt_id()
                &&& trace.decremented.is_some()
                &&& trace.predecessor == Some(((units.publication.instance_id(), units.birth), units.publication.value()))
                &&& paid.value().witnessed(lifo, paid.key(), units, trace.decremented.unwrap().0,
                    trace.decremented.unwrap().1, trace.returned, finished)
            },
        ensures
            receipt.trace() == trace,
            receipt.finished() == finished,
            receipt.discharged() == discharged,
            receipt.exact_return(lifo),
        opens_invariants [lifo.debt_namespace()]
    {
        let tracked returned;
        if discharged.is_some() {
            let tracked paid = discharged.tracked_borrow();
            let units = paid.value().units();
            let (entered, decrement) = trace.decremented.unwrap();
            paid.value().project_bitmap(lifo, paid.key(), units, entered, decrement, trace.returned, finished);
            let tracked debts = lifo.allocator_debts();
            open_atomic_invariant_in_proof!(credit => debts.inner() => state => {
                returned = DebtCustody::settled_bitmap(&state, paid);
            });
        } else {
            returned = None;
        }
        Self { trace, finished, discharged, returned }
    }
}

} // verus!
