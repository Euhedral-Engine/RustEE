// verus: proven
//! The reissued role recovers the front its reader parked, with the readable the registry enqueued.

use crate::queues::chunk::compact_payload::CompactBoundedState;
use crate::queues::chunk::compact_payload::ParkingReceipt;
use crate::queues::chunk::compact_payload::parked_front::ParkedCompactFront;
use crate::queues::chunk::compact_payload::physical::{PublicationParts, packed_item};
use crate::queues::chunk::{CompactPointer, PointerSlot};
use crate::queues::core::Core;
use crate::queues::role_access::RoleRight;
use crate::queues::verus::bounded_physical::PhysicalReader;
use crate::queues::verus::publication_registry::EnqueuedPublication;
use euhedral_weak_memory::thread_view::ViewSeen;
use std::sync::Arc;
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

proof fn the_reissued_role_recovers_the_original_compact_readable<T: CompactPointer>(
    owner: &Arc<Core<T, PointerSlot<T>>>, tracked protocol: &CompactBoundedState<T>,
    tracked credit: OpenInvariantCredit, tracked reader: &PhysicalReader,
    tracked receipt: &mut ParkingReceipt, tracked reissued: &RoleRight, tracked seen: ViewSeen,
    tracked enqueue: &EnqueuedPublication<PublicationParts<T>, *mut u8>,
)
    requires
        !owner.without_bounded_protocol(), *protocol == owner.compact_bounded_protocol(),
        protocol.matches_core(&**owner),
        old(receipt).id() == protocol.parking_identity(),
        old(receipt).matches_reader(*reader, owner.role_fields().consumer_flag().id()),
        !reader@.loaned(),
        reissued.matches(&owner.role_fields().consumer_flag()), reissued.reader_id() == Some(reader.id()),
        old(receipt).mark().unwrap().stamp < reissued.stamp(),
        seen@.contains(reader@.seen), seen@.contains(reissued.required_view()),
        Some(enqueue.registry()) == protocol.shared_key().registry,
        enqueue.record().ticket == reader@.published,
    ensures final(receipt).mark().is_none(),
    opens_invariants [crate::queues::chunk::compact_payload::parked_front::canonical::parking_namespace()]
{
    let tracked restored =
        ParkedCompactFront::resume_current(&**owner, protocol, credit, reader, receipt, reissued, seen);
    let ghost index = protocol.shared_key().index(reader@.published);
    let ghost slot = protocol.slot_values()[index as int];
    restored.agrees_with(&slot, protocol, *reader, enqueue);
    assert(restored.item() == packed_item(enqueue.record().payload));
}

} // verus!
