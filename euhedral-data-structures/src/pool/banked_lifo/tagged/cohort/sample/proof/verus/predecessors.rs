// verus: proven
//! Outstanding obligations and checked-out predecessor payments at a cohort RMW.

use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use crate::pool::banked_lifo::tagged::cohort::verus::CensusAnchor;
use crate::pool::banked_lifo::trusted::CohortRoots;
use crate::pool::banked_lifo::trusted::debt_calls::{
    DebtCommitted, DebtCustody, DebtInvariant, DebtKey, DebtLedger,
};
use crate::pool::banked_lifo::trusted::id_model::OccupationId;
use crate::pool::banked_lifo::trusted::inventory::{Revision, bitmap_inventory};
use crate::pool::banked_lifo::trusted::root_records::exact_debt;

verus! {

pub(in crate::pool::banked_lifo) tracked struct PredecessorCensus {
    ghost root: CohortRoots::messages,
    ghost records: bitmap_inventory::samples,
    ghost ledger: DebtLedger,
    ghost registry: (InstanceId, InstanceId),
}

impl PredecessorCensus {
    pub(in crate::pool::banked_lifo) closed spec fn ledger(self) -> DebtLedger { self.ledger }

    pub(in crate::pool::banked_lifo) closed spec fn revision(self) -> Revision { Revision::of(self.records) }

    pub(in crate::pool::banked_lifo) open spec fn occupation(self, key: DebtKey) -> Option<OccupationId> {
        let ledger = self.ledger();
        if ledger.origins.dom().contains(key) && ledger.origins[key].units.is_some() {
            Some(ledger.origins[key].units.unwrap().publication.value().binding.occupation)
        } else {
            None
        }
    }

    pub(in crate::pool::banked_lifo) open spec fn live_outstanding(self, key: DebtKey) -> bool {
        let occupation = self.occupation(key);
        &&& !self.ledger().paid.dom().contains(key)
        &&& occupation.is_some()
        &&& self.revision().has_occupation(occupation.unwrap())
    }

    pub(in crate::pool::banked_lifo) open spec fn live_payment(self, key: DebtKey) -> bool {
        let occupation = self.occupation(key);
        &&& self.ledger().paying.dom().contains(key)
        &&& occupation.is_some()
        &&& self.revision().has_occupation(occupation.unwrap())
    }

    pub(in crate::pool::banked_lifo) closed spec fn at(
        self, root: CohortRoots::messages, records: bitmap_inventory::samples,
        registry: (InstanceId, InstanceId),
    ) -> bool {
        &&& self.root == root && self.records == records && self.registry == registry
        &&& self.ledger().registered(registry.0)
        &&& root.value().debt.is_some() ==> {
            &&& root.value().identity.is_some()
            &&& self.ledger().origins.get(root.value().identity.unwrap()) == root.value().debt
        }
    }

    pub(in crate::pool::banked_lifo) proof fn project(
        self, root: CohortRoots::messages, records: bitmap_inventory::samples,
        registry: (InstanceId, InstanceId),
    )
        requires self.at(root, records, registry),
        ensures
            self.revision() == Revision::of(records),
            self.ledger().registered(registry.0),
            root.value().debt.is_some() ==> {
                &&& root.value().identity.is_some()
                &&& self.ledger().origins.get(root.value().identity.unwrap()) == root.value().debt
            },
    {}

    pub(super) proof fn read(
        tracked anchor: &CensusAnchor, tracked records: &bitmap_inventory::samples,
        tracked debts: &DebtInvariant, tracked current: Option<&DebtCommitted>,
        tracked credit: OpenInvariantCredit,
    ) -> (tracked snapshot: Self)
        requires exact_debt(if current.is_some() { Some(*current.unwrap()) } else { None },
            anchor.root().value(), debts.constant().1),
        ensures snapshot.at(anchor.root(), *records, debts.constant()),
        opens_invariants [debts.namespace()]
    {
        let root = anchor.root();
        let ghost ledger;
        open_atomic_invariant_in_proof!(credit => debts.inner() => state => {
            DebtCustody::project_ledger(&state);
            if current.is_some() {
                DebtCustody::confirm(&state, current.tracked_unwrap());
            }
            ledger = state.1.value();
        });
        Self { root, records: *records, ledger, registry: debts.constant() }
    }
}

} // verus!
