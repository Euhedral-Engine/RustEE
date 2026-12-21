// verus: proven
//! Stores operation receipts that hold no thread-local permissions.

use super::ProtocolKey;
use super::registration::{FireTrace, RecheckTrace};
use vstd::prelude::*;

verus! {

pub tracked struct TraceReceipt {
    pub ghost id: nat,
    pub tracked fire: Option<FireTrace>,
    pub tracked recheck: Option<RecheckTrace>,
}

impl TraceReceipt {
    pub open spec fn valid(self, key: ProtocolKey, operation: nat) -> bool {
        &&& self.id == operation
        &&& self.fire.is_some() ==> self.fire.unwrap().valid(key)
        &&& self.recheck.is_some() ==> {
            &&& self.recheck.unwrap().valid(key)
            &&& self.recheck.unwrap().unlocked.element().owner.operation == operation
        }
    }
}

pub tracked struct TraceJournal {
    pub tracked entries: Map<nat, TraceReceipt>,
    pub ghost first: Option<nat>,
}

// SAFETY: Each map entry contains a ghost operation ID, immutable event facts, and persistent
// ClaimOwnership failure-read and released-message tokens. It carries no ViewSeen or local order cursor.
unsafe impl euhedral_weak_memory::thread_view::Objective for TraceJournal {}

pub(super) tracked struct CompletedCalls {
    pub ghost issued: nat,
    pub ghost active: Set<nat>,
    pub ghost callbacks: Set<nat>,
    pub ghost outcomes: Map<nat, bool>,
    pub ghost matched_operation: bool,
    pub tracked fired: Option<FireTrace>,
    pub tracked registrar: Option<RecheckTrace>,
}

} // verus!
