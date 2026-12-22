// verus: proven
//! The reissued role retains the exact parked publication and readable permission.

use crate::queues::chunk::compact_payload::CompactRead;
use crate::queues::chunk::compact_payload::parked_front::ParkedCompactFront;
use crate::queues::chunk::compact_payload::physical::{PublicationParts, packed_item};
use crate::queues::chunk::{CompactPointer, PointerSlot};
use crate::queues::core::Core;
use crate::queues::role_access::RoleRight;
use crate::queues::verus::bounded_physical::PhysicalReader;
use crate::queues::verus::bounded_physical::front_loan::shared::SharedFront;
use crate::queues::verus::publication_registry::{ClaimedPublication, EnqueuedPublication};
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::ViewSeen;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

type Live<T> = SharedFront<PublicationParts<T>, (), *mut u8>;
type Owned<T> = (ClaimedPublication<PublicationParts<T>, *mut u8>, CompactRead<T>);

proof fn the_reissued_role_recovers_the_original_compact_readable<T: CompactPointer>(
    owner: &Arc<Core<T, PointerSlot<T>>>, slot: &PointerSlot<T>,
    point: AtomicPointsTo<*mut u8>, tracked parked: ParkedCompactFront<T>,
    tracked shared: &Live<T>, tracked reader: &PhysicalReader,
    tracked reissued: &RoleRight, tracked seen: ViewSeen,
    tracked enqueue: &EnqueuedPublication<PublicationParts<T>, *mut u8>,
) -> (tracked owned: Owned<T>)
    requires
        parked.matches(&**owner, shared.constant(), *reader),
        reissued.matches(&owner.role_fields().consumer_flag()),
        reissued.reader_id() == Some(reader.id()),
        parked.issued() < reissued.stamp(), reader@.seen == parked.required_view(),
        seen@.contains(reissued.required_view()), seen@.contains(parked.required_view()),
        enqueue.registry() == parked.registry(), enqueue.record().ticket == parked.publication().ticket,
        parked.readable().matches(slot, point),
        parked.readable().item() == packed_item(parked.publication().payload),
        parked.readable().stamp() == parked.publication().message.stamp,
        parked.readable().raw() == parked.publication().message.word,
    ensures
        owned.0.record() == enqueue.record(),
        owned.1.matches(slot, point),
        owned.1.item() == packed_item(enqueue.record().payload),
        owned.1.stamp() == enqueue.record().message.stamp,
        owned.1.raw() == enqueue.record().message.word,
{
    let tracked owned = parked.resume(&**owner, shared, reader, reissued, seen);
    owned.0.agrees_with(enqueue);
    owned
}

} // verus!
