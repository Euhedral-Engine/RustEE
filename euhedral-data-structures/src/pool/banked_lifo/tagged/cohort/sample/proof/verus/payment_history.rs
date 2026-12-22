// verus: proven
//! Persistent payment evidence checked at a later cohort sample.

use crate::pool::banked_lifo::free_ids::FreeIds;
use crate::pool::banked_lifo::trusted::debt_calls::{DebtCommitted, DebtDischarged, DebtLedger};
use crate::pool::banked_lifo::trusted::inventory::{Revision, bitmap_inventory};
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

pub(in crate::pool::banked_lifo) tracked struct PaymentHistory<'a> {
    tracked commitment: &'a DebtCommitted,
    tracked discharge: Option<&'a DebtDischarged>,
    tracked vacancy: Option<&'a bitmap_inventory::samples>,
}

impl<'a> PaymentHistory<'a> {
    pub(in crate::pool::banked_lifo) closed spec fn commitment(self) -> DebtCommitted { *self.commitment }

    pub(in crate::pool::banked_lifo) closed spec fn discharge(self) -> Option<&'a DebtDischarged> { self.discharge }

    pub(in crate::pool::banked_lifo) closed spec fn vacancy(self) -> Option<&'a bitmap_inventory::samples> { self.vacancy }

    pub(in crate::pool::banked_lifo) closed spec fn registered(self, debts: InstanceId, bitmap: InstanceId) -> bool {
        let commitment = self.commitment();
        &&& commitment.instance_id() == debts
        &&& self.discharge().is_some() ==> {
            let paid = self.discharge().unwrap();
            &&& paid.instance_id() == debts && paid.key() == commitment.key()
            &&& paid.value().bitmap_receipt() == if self.vacancy().is_some() { Some(*self.vacancy().unwrap()) } else { None }
            &&& self.vacancy().is_some() ==> {
                let sample = self.vacancy().unwrap();
                let occupation = paid.value().units().publication.value().binding.occupation;
                &&& sample.instance_id() == bitmap && occupation.inventory == bitmap
                &&& sample.key() == sample.value().revision && occupation.birth <= sample.key()
                &&& !Revision::of(*sample).has_occupation(occupation)
            }
        }
        &&& self.discharge().is_none() ==> self.vacancy().is_none()
    }

    pub(in crate::pool::banked_lifo) proof fn borrow(
        tracked commitment: &'a DebtCommitted, tracked discharge: Option<&'a DebtDischarged>,
        tracked vacancy: Option<&'a bitmap_inventory::samples>, bitmap: InstanceId,
    ) -> (tracked history: Self)
        requires
            discharge.is_none() ==> vacancy.is_none(),
            discharge.is_some() ==> {
                let paid = discharge.unwrap();
                &&& paid.instance_id() == commitment.instance_id() && paid.key() == commitment.key()
                &&& paid.value().bitmap_receipt() == if vacancy.is_some() { Some(*vacancy.unwrap()) } else { None }
                &&& vacancy.is_some() ==> {
                    let sample = vacancy.unwrap();
                    let occupation = paid.value().units().publication.value().binding.occupation;
                    &&& sample.instance_id() == bitmap && occupation.inventory == bitmap
                    &&& sample.key() == sample.value().revision && occupation.birth <= sample.key()
                    &&& !Revision::of(*sample).has_occupation(occupation)
                }
            },
        ensures
            history.commitment() == *commitment, history.discharge() == discharge, history.vacancy() == vacancy,
            history.registered(commitment.instance_id(), bitmap),
    {
        Self { commitment, discharge, vacancy }
    }

    pub(super) proof fn evidence(tracked &self) -> (tracked evidence: (&'a DebtCommitted, Option<&'a DebtDischarged>))
        ensures *evidence.0 == self.commitment(), evidence.1 == self.discharge(),
    {
        (self.commitment, self.discharge)
    }

    pub(super) proof fn floor(tracked &self) -> (tracked floor: Option<&'a bitmap_inventory::samples>)
        ensures floor == self.vacancy(),
    {
        self.vacancy
    }

    pub(super) proof fn project_registry(self, debts: InstanceId, bitmap: InstanceId)
        requires self.registered(debts, bitmap),
        ensures
            self.commitment().instance_id() == debts,
            self.discharge().is_some() ==> self.discharge().unwrap().instance_id() == debts,
            self.vacancy().is_some() ==> self.vacancy().unwrap().instance_id() == bitmap,
    {}

    pub(in crate::pool::banked_lifo) closed spec fn seen(self, ledger: DebtLedger, records: Revision) -> bool {
        let commitment = self.commitment();
        &&& ledger.origins.get(commitment.key()) == Some(commitment.value())
        &&& self.discharge().is_some() ==> {
            let paid = self.discharge().unwrap();
            &&& ledger.discharged.get(paid.key()) == Some(paid.value())
            &&& !ledger.paying.dom().contains(paid.key())
        }
        &&& self.vacancy().is_some() ==> FreeIds::follows_floor(*self.vacancy().unwrap(), records)
    }

    pub(super) proof fn observe(
        self, ledger: DebtLedger, records: Revision, registry: InstanceId,
    )
        requires
            ledger.registered(registry),
            ledger.origins.get(self.commitment().key()) == Some(self.commitment().value()),
            self.discharge().is_some() ==>
                ledger.discharged.get(self.discharge().unwrap().key()) == Some(self.discharge().unwrap().value()),
            self.vacancy().is_some() ==> FreeIds::follows_floor(*self.vacancy().unwrap(), records),
        ensures self.seen(ledger, records),
    {}

    pub(in crate::pool::banked_lifo) proof fn project(self, ledger: DebtLedger, records: Revision, debts: InstanceId)
        requires self.registered(debts, records.inventory), self.seen(ledger, records),
        ensures
            ledger.origins.get(self.commitment().key()) == Some(self.commitment().value()),
            self.discharge().is_some() ==> {
                let paid = self.discharge().unwrap();
                &&& paid.key() == self.commitment().key()
                &&& ledger.discharged.get(paid.key()) == Some(paid.value())
                &&& !ledger.paying.dom().contains(paid.key())
            },
            self.vacancy().is_some() ==>
                !records.has_occupation(self.discharge().unwrap().value().units().publication.value().binding.occupation),
    {
        if self.vacancy().is_some() {
            let vacancy = self.vacancy().unwrap();
            let occupation = self.discharge().unwrap().value().units().publication.value().binding.occupation;
            if records.has_occupation(occupation) {
                assert(records.snapshot.occupations.dom().contains(occupation.index));
                assert(vacancy.value().occupations.get(occupation.index) == Some(occupation.birth));
            }
        }
    }
}

} // verus!
