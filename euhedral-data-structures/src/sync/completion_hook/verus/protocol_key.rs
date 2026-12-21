// verus: proven
//! Immutable allocation identities for the shared completion protocol.

use crate::sync::ClaimCell;
use crate::sync::claim_cell::{FailedRead, ReleasedMessage};
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::atomic_weak::full_fence::{Event, EventKind, execution};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

pub ghost struct ProtocolKey {
    pub publication: AtomicPointsTo<bool>,
    pub initial: nat,
    pub slot: CellId,
    pub slot_instance: InstanceId,
}

impl ProtocolKey {
    pub(in crate::sync) open spec fn names<T>(self, slot: &ClaimCell<T>) -> bool {
        self.slot == slot.location() && self.slot_instance == slot.proof_instance()
    }

    pub open spec fn timestamp(self, view: ThreadView) -> Option<nat> {
        self.publication.get_timestamp(view)
    }

    pub open spec fn failed(self, witness: FailedRead, event: Event) -> bool {
        &&& witness.instance_id() == self.slot_instance
        &&& event.occurred()
        &&& event.execution() == execution()
        &&& event.kind() == (EventKind::FailedCas { location: self.slot, source: witness.element() })
    }

    pub open spec fn released(self, witness: ReleasedMessage, event: Event) -> bool {
        &&& witness.instance_id() == self.slot_instance
        &&& event.occurred()
        &&& event.execution() == execution()
        &&& event.kind() == (EventKind::Write { location: self.slot, timestamp: witness.element().stamp, seq_cst: false })
    }
}

} // verus!
