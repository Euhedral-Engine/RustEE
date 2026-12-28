// verus: proven
//! Predecessor settlement evidence carried through cohort operations.

use super::super::BankedLifo;
use crate::pool::banked_lifo::trusted::debt_calls::{
    DebtCommitted, DebtDischarged, DebtKey, DebtSettlement,
};
use crate::pool::banked_lifo::trusted::inventory::{Revision, bitmap_inventory};
use crate::pool::banked_lifo::trusted::refs_model::{DebtAcknowledgment, RecordPublication};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

pub(in crate::pool::banked_lifo) tracked struct DebtSettlementReceipt {
    ghost trace: DebtSettlement,
    ghost started: ThreadView,
    ghost finished: ThreadView,
    tracked discharged: Option<DebtDischarged>,
    tracked acknowledgment: Option<DebtAcknowledgment>,
    tracked returned: Option<bitmap_inventory::samples>,
}

impl DebtSettlementReceipt {
    pub closed spec fn trace(self) -> DebtSettlement { self.trace }

    pub closed spec fn started(self) -> ThreadView { self.started }

    pub closed spec fn finished(self) -> ThreadView { self.finished }

    pub closed spec fn discharged(self) -> Option<DebtDischarged> { self.discharged }

    pub closed spec fn returned(self) -> Option<bitmap_inventory::samples> { self.returned }

    pub(in crate::pool::banked_lifo) closed spec fn acknowledgment(self) -> Option<DebtAcknowledgment> { self.acknowledgment }

    pub(in crate::pool::banked_lifo) proof fn borrow_acknowledgment(tracked &self)
        -> (tracked receipt: Option<&DebtAcknowledgment>)
        ensures
            receipt.is_some() == self.acknowledgment().is_some(),
            receipt.is_some() ==> *receipt.unwrap() == self.acknowledgment().unwrap(),
    {
        if self.acknowledgment.is_some() { Some(self.acknowledgment.tracked_borrow()) } else { None }
    }

    pub(in crate::pool::banked_lifo) open spec fn for_head(
        self, lifo: &BankedLifo, id: usize, subject: Option<(DebtKey, RecordPublication)>,
        commit: Option<&DebtCommitted>, started: ThreadView, finished: ThreadView,
    ) -> bool {
        &&& self.started() == started
        &&& finished.contains(self.finished())
        &&& self.trace().witnessed(lifo, id, subject, commit, started, self.finished())
        &&& commit.is_some() ==> self.acknowledgment().is_some()
            && self.acknowledgment().unwrap().matches(commit.unwrap().key())
        &&& self.discharged() == self.trace().discharged
        &&& self.exact_return(lifo)
    }

    pub(in crate::pool::banked_lifo) open spec fn exact_return(self, lifo: &BankedLifo) -> bool {
        let trace = self.trace();
        &&& self.returned().is_some() == trace.returned.is_some()
        &&& self.returned() == if self.discharged().is_some() {
            self.discharged().unwrap().value().bitmap_receipt()
        } else { None }
        &&& self.returned().is_some() ==> {
            let (physical, entered) = trace.returned.unwrap();
            let sample = self.returned().unwrap();
            &&& self.discharged().is_some()
            &&& trace.predecessor.is_some()
            &&& physical.occupation == trace.predecessor.unwrap().1.binding.occupation
            &&& physical.occupation == self.discharged().unwrap().value().units().publication.value().binding.occupation
            &&& lifo.free_records.released_at_revision(physical.occupation.index as usize, physical,
                sample, entered, self.finished())
            &&& !Revision::of(sample).has_occupation(physical.occupation)
        }
    }

    pub(in crate::pool::banked_lifo) proof fn discharged_receipt(tracked &self)
        -> (tracked discharge: Option<&DebtDischarged>)
        ensures discharge.is_some() == self.discharged().is_some(),
            discharge.is_some() ==> self.discharged() == Some(*discharge.unwrap()),
    {
        if self.discharged.is_some() {
            Some(self.discharged.tracked_borrow())
        } else {
            None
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

    pub(super) proof fn issue(
        lifo: &BankedLifo, trace: DebtSettlement, started: ThreadView, finished: ThreadView,
        tracked acknowledgment: Option<DebtAcknowledgment>, tracked discharged: Option<DebtDischarged>, tracked returned: Option<bitmap_inventory::samples>,
    ) -> (tracked receipt: Self)
        requires
            discharged == trace.discharged,
            trace.returned.is_some() ==> discharged.is_some(),
            returned == if discharged.is_some() { discharged.unwrap().value().bitmap_receipt() } else { None },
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
            receipt.trace() == trace, receipt.acknowledgment() == acknowledgment,
            receipt.started() == started,
            receipt.finished() == finished,
            receipt.discharged() == discharged,
            receipt.exact_return(lifo),
    {
        if discharged.is_some() {
            let tracked paid = discharged.tracked_borrow();
            let units = paid.value().units();
            let (entered, decrement) = trace.decremented.unwrap();
            paid.value().project_bitmap(lifo, paid.key(), units, entered, decrement, trace.returned, finished);
        }
        Self { trace, started, finished, acknowledgment, discharged, returned }
    }
}

} // verus!
