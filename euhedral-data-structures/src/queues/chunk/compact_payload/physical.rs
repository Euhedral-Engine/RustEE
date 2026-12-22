// verus: proven
//! Objective custody of the physical compact slot publication.

use super::{
    CompactLease, CompactPointer, CompactPublication, LINK_ADDRESS, Ordering, PointerSlot,
};
use crate::queues::core::Core;
use crate::queues::core::assembly::activation::BoundedStart;
use crate::queues::core::assembly::activation::physical::activate_compact;
use crate::queues::verus::front_history::FrontMessage;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::atomic_weak::PeekPublication;
use euhedral_weak_memory::thread_view::ViewAt;
use vstd::prelude::*;

verus! {

pub(in crate::queues::chunk) type PublicationParts<T> = (ViewAt<CompactLease<T>>, Ghost<PeekPublication>);

pub(in crate::queues::chunk) closed spec fn packed_item<T>(parts: PublicationParts<T>) -> T {
    parts.0.value().value()
}

pub(in crate::queues::chunk) closed spec fn records<T: CompactPointer>(
    slots: Seq<PointerSlot<T>>, index: usize, parts: PublicationParts<T>, point: AtomicPointsTo<*mut u8>, message: FrontMessage<*mut u8>,
) -> bool {
    let write = parts.1@;
    &&& index < slots.len()
    &&& slots[index as int].ptr.loc() == point.loc()
    &&& write.recorded_by(point)
    &&& write.value() == parts.0.value().pointer()
    &&& message.word == write.value()
    &&& message.word.addr() != 0 && message.word.addr() != LINK_ADDRESS
    &&& message.stamp == write.timestamp()
    &&& message.message == write.message_view()
    &&& message.message.contains(parts.0.thread_view())
    &&& parts.0.thread_view().contains(parts.0.value().initialized_at())
}

impl<T: CompactPointer> CompactPublication<T> {
    pub(in crate::queues::chunk) closed spec fn physical_parts(self) -> PublicationParts<T> {
        (self.lease, Ghost(self.write))
    }

    pub(in crate::queues::chunk) proof fn pack_physical(tracked self) -> (tracked parts: PublicationParts<T>)
        ensures parts == self.physical_parts(),
    {
        (self.lease, Ghost(self.write))
    }

    pub(in crate::queues::chunk) proof fn unpack_physical(tracked parts: PublicationParts<T>) -> (tracked published: Self)
        ensures published.physical_parts() == parts,
    {
        CompactPublication { lease: parts.0, write: PeekPublication::from_metadata(parts.1) }
    }

    pub(in crate::queues::chunk) proof fn unpack_recorded(
        slots: Seq<PointerSlot<T>>, index: usize, tracked parts: PublicationParts<T>,
        point: AtomicPointsTo<*mut u8>, message: FrontMessage<*mut u8>,
    ) -> (tracked published: Self)
        requires records(slots, index, parts, point, message),
        ensures
            published.physical_parts() == parts,
            published.matches(&slots[index as int], point),
            published.receipt().timestamp == message.stamp,
            published.required_view() == message.message,
            published.item() == packed_item(parts),
            published.raw() == message.word,
    {
        Self::unpack_physical(parts)
    }

    pub(in crate::queues::chunk) proof fn pack_recorded(
        tracked self, slots: Seq<PointerSlot<T>>, index: usize, point: AtomicPointsTo<*mut u8>,
    ) -> (tracked parts: PublicationParts<T>)
        requires index < slots.len(), self.matches(&slots[index as int], point),
        ensures
            parts == self.physical_parts(),
            packed_item(parts) == self.item(),
            self.receipt().order == Ordering::Release,
            records(slots, index, parts, point, FrontMessage {
                stamp: self.receipt().timestamp, word: self.raw(), message: self.required_view(),
            }),
    {
        self.write.recorded_message(point);
        self.pack_physical()
    }
}


pub(in crate::queues) proof fn check_initial_activation<T: CompactPointer>(
    core: &Core<T, PointerSlot<T>>, capacity: u64, tracked start: BoundedStart<T, PointerSlot<T>>,
)
    requires core.starts_bounded(capacity, start), 0 < capacity <= usize::MAX,
{
    let tracked packet = activate_compact::<T, PublicationParts<T>>(core, capacity, 0,
        |slots, i, data, point, message| records::<T>(slots, i, data, point, message), start);
    assert(core.retains_first_chunk(packet.0@.pointer(), packet.0@.slot_values()));
    assert(packet.1.constant().window.matches_core(core));
    assert(packet.1.constant().records == (|i: usize, data: PublicationParts<T>,
        point: AtomicPointsTo<*mut u8>, message: FrontMessage<*mut u8>|
        records(packet.0@.slot_values(), i, data, point, message)));
}

} // verus!
