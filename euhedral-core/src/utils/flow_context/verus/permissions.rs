// verus: proven
//! One permission per counter and one for the active flag.

use super::super::local_cell::CellPermission;
use super::{FlowContext, Slot};
use vstd::prelude::*;

verus! {

pub tracked struct Counters {
    pub(super) tracked satisfied_request: CellPermission<u64>,
    pub(super) tracked original_request: CellPermission<u64>,
    pub(super) tracked satisfied_pull: CellPermission<u64>,
    pub(super) tracked original_pull: CellPermission<u64>,
}

impl Counters {
    pub open(super) spec fn belongs_to(&self, context: &FlowContext) -> bool {
        &&& self.satisfied_request.matches_cell(&context.satisfied_request)
        &&& self.original_request.matches_cell(&context.original_request)
        &&& self.satisfied_pull.matches_cell(&context.satisfied_pull)
        &&& self.original_pull.matches_cell(&context.original_pull)
    }

    pub open(super) spec fn values(&self) -> (u64, u64, u64, u64) {
        (
            self.satisfied_request.value(),
            self.original_request.value(),
            self.satisfied_pull.value(),
            self.original_pull.value(),
        )
    }
}

pub(super) tracked struct SlotAccess {
    pub(super) tracked active: CellPermission<bool>,
    pub(super) tracked counters: Counters,
}

impl SlotAccess {
    pub(super) open spec fn belongs_to(&self, slot: &Slot) -> bool {
        self.active.matches_cell(&slot.active) && self.counters.belongs_to(&slot.context)
    }
}

} // verus!
