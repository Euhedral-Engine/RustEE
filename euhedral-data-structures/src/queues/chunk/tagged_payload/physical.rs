// verus: proven
//! Objective custody of the physical tagged slot publication.

use super::{FULL, Ordering, PublishedValue, StoreData, TaggedSlot};
use crate::queues::core::Core;
use crate::queues::core::assembly::activation::BoundedStart;
use crate::queues::core::assembly::activation::physical::activate_tagged;
use crate::queues::verus::front_history::FrontMessage;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::ViewAt;
use vstd::cell::CellId;
use vstd::cell::pcell_maybe_uninit::PointsTo;
use vstd::prelude::*;

verus! {

pub(in crate::queues::chunk) type PublicationParts<T> = (ViewAt<PointsTo<T>>, Ghost<(StoreData, CellId)>);

pub(in crate::queues::chunk) closed spec fn records<T>(
    slots: Seq<TaggedSlot<T>>, index: usize, parts: PublicationParts<T>, point: AtomicPointsTo<u8>, message: FrontMessage<u8>,
) -> bool {
    let (receipt, tag) = parts.1@;
    &&& index < slots.len()
    &&& slots[index as int].state.loc() == point.loc()
    &&& slots[index as int].value.id() == parts.0.value().id()
    &&& parts.0.value().is_init()
    &&& tag == point.loc()
    &&& receipt.order == Ordering::Release
    &&& message.word == FULL
    &&& point.hist().get(message.stamp) == Some((FULL, message.message))
    &&& receipt.timestamp == message.stamp
    &&& receipt.message_view == message.message
    &&& message.message.contains(parts.0.thread_view())
}

impl<T> PublishedValue<T> {
    pub(in crate::queues::chunk) closed spec fn physical_parts(self) -> PublicationParts<T> {
        (self.value, Ghost((self.release, self.tag)))
    }

    pub(in crate::queues::chunk) proof fn pack_physical(tracked self) -> (tracked parts: PublicationParts<T>)
        ensures parts == self.physical_parts(),
    {
        (self.value, Ghost((self.release, self.tag)))
    }

    pub(in crate::queues::chunk) proof fn unpack_physical(tracked parts: PublicationParts<T>) -> (tracked published: Self)
        ensures published.physical_parts() == parts,
    {
        PublishedValue { value: parts.0, release: parts.1@.0, tag: parts.1@.1 }
    }
}


pub(in crate::queues) proof fn check_initial_activation<T>(
    core: &Core<T, TaggedSlot<T>>, capacity: u64, tracked start: BoundedStart<T, TaggedSlot<T>>,
)
    requires core.starts_bounded(capacity, start), 0 < capacity <= usize::MAX,
{
    let tracked packet = activate_tagged::<T, PublicationParts<T>>(core, capacity, 0,
        |slots, i, data, point, message| records::<T>(slots, i, data, point, message), start);
    assert(core.retains_first_chunk(packet.0@.pointer(), packet.0@.slot_values()));
    assert(packet.1.constant().window.matches_core(core));
    assert(packet.1.constant().records == (|i: usize, data: PublicationParts<T>,
        point: AtomicPointsTo<u8>, message: FrontMessage<u8>|
        records(packet.0@.slot_values(), i, data, point, message)));
}

} // verus!
