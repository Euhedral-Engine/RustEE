// verus: proven
//! Single-use exchange rights issued by the physical debt precheck.

use euhedral_weak_memory::atomic_weak::{LoadData, UpdateData};
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

use super::super::record::NO_DEBT;
use super::epoch_charges::epoch_charges;
use super::epoch_refs::{EpochIdentity, EpochLifetime};
use super::metadata::{MetadataBinding, MetadataKey};
use super::record_fields::FieldState;

euhedral_weak_memory::objective_tokens!(debt_calls {
    Instance,
    next,
    issued
});

verus! {

pub ghost struct DebtCheck {
    pub record: MetadataKey,
    pub birth: nat,
    pub value: u64,
    pub event: LoadData,
}

pub ghost struct DebtResult {
    pub value: u64,
    pub event: UpdateData,
}

pub ghost struct DebtCheckout {
    pub binding: MetadataBinding,
    pub fields: FieldState,
    pub epoch: Option<EpochLifetime>,
    pub epoch_identity: EpochIdentity,
    pub inline_charge: Option<epoch_charges::slots>,
    pub call: nat,
}

} // verus!

tokenized_state_machine! {
    debt_calls {
        fields {
            #[sharding(variable)]
            pub next: nat,
            #[sharding(map)]
            pub issued: Map<nat, DebtCheck>,
        }

        #[invariant]
        pub fn assigned(&self) -> bool {
            forall|id: nat| #[trigger] self.issued.dom().contains(id) ==> id < self.next
        }

        init! {
            new() {
                init next = 0;
                init issued = Map::empty();
            }
        }

        transition! {
            issue(checked: DebtCheck) {
                require(checked.value != NO_DEBT as u64);
                add issued += [pre.next => checked];
                update next = pre.next + 1;
            }
        }

        #[inductive(new)]
        fn new_inductive(post: Self) {}

        #[inductive(issue)]
        fn issue_inductive(pre: Self, post: Self, checked: DebtCheck) {}
    }
}
