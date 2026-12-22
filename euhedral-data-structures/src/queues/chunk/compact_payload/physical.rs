// verus: proven
//! Objective custody of the physical compact slot publication.

use super::{
    CompactLease, CompactPointer, CompactPublication, LINK_ADDRESS, Ordering, PointerSlot,
};
use crate::queues::core::Core;
use crate::queues::core::assembly::FirstChunkBinding;
use crate::queues::core::assembly::activation::BoundedStart;
use crate::queues::core::assembly::activation::physical::{activate_compact, physical_cells};
use crate::queues::sp_access::verus::EntryCache;
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
use crate::queues::verus::bounded_physical::{
    PhysicalInvariant, PhysicalKey, PhysicalReader, ReaderProgress,
};
use crate::queues::verus::bounded_spsc::BoundedKey;
use crate::queues::verus::front_history::FrontMessage;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::atomic_weak::PeekPublication;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
use std::ptr;
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(T)]
pub tracked struct CompactBoundedState<T: CompactPointer> {
    ghost binding: FirstChunkBinding<T, PointerSlot<T>>,
    tracked slots: PhysicalInvariant<PublicationParts<T>, (), *mut u8>,
}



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


impl<T: CompactPointer> CompactBoundedState<T> {
    pub(in crate::queues) closed spec fn binding(&self) -> FirstChunkBinding<T, PointerSlot<T>> {
        self.binding
    }

    pub(in crate::queues) closed spec fn reader_id(&self) -> vstd::resource::Loc {
        self.slots.constant().reader
    }

    pub(in crate::queues) closed spec fn writer_id(&self) -> vstd::resource::Loc {
        self.slots.constant().writer
    }

    pub(in crate::queues) closed spec fn namespace(&self) -> int {
        self.slots.namespace()
    }

    pub(in crate::queues) closed spec fn initial_view(&self) -> ThreadView {
        self.slots.constant().initial
    }

    pub(in crate::queues::chunk) closed spec fn shared_key(&self) -> PhysicalKey<PublicationParts<T>, (), *mut u8> {
        self.slots.constant()
    }

    pub(in crate::queues) closed spec fn has_typed_custody(&self) -> bool {
        let data = self.binding().slot_values();
        let key = self.shared_key();
        &&& key.records == (|i: usize, right: PublicationParts<T>, point: AtomicPointsTo<*mut u8>, message: FrontMessage<*mut u8>|
            records(data, i, right, point, message))
        &&& key.vacant == (|_i: usize, _right: (), _seen: ThreadView| true)
    }

    pub(in crate::queues) closed spec fn window_key(&self) -> BoundedKey {
        self.shared_key().window
    }

    pub(in crate::queues) closed spec fn matches_physical_slots(&self) -> bool {
        let binding = self.binding();
        let key = self.shared_key();
        &&& self.has_typed_custody()
        &&& key.window.cells == physical_cells(binding.slot_values(), |slot: PointerSlot<T>| slot.bounded_word())
        &&& key.vacancy == ptr::null_mut::<u8>()
        &&& key.payload == crate::queues::chunk::compact_allocation::compact_payload_word()
    }

    pub(in crate::queues) open spec fn matches_core(&self, core: &Core<T, PointerSlot<T>>) -> bool {
        let binding = self.binding();
        &&& core.retains_first_chunk(binding.pointer(), binding.slot_values())
        &&& self.matches_physical_slots()
        &&& self.window_key().matches_core(core)
    }

    pub(in crate::queues::chunk) proof fn borrow_slots<'a>(
        tracked &'a self, core: &Core<T, PointerSlot<T>>,
    ) -> (tracked shared: &'a PhysicalInvariant<PublicationParts<T>, (), *mut u8>)
        requires self.matches_core(core),
        ensures
            core.retains_first_chunk(self.binding().pointer(), self.binding().slot_values()),
            shared.constant().window == self.window_key(),
            shared.constant().window.matches_core(core),
            shared.namespace() == self.namespace(),
            shared.constant().window.cells == physical_cells(self.binding().slot_values(),
                |slot: PointerSlot<T>| slot.bounded_word()),
            shared.constant().vacancy == ptr::null_mut::<u8>(),
            shared.constant().payload == crate::queues::chunk::compact_allocation::compact_payload_word(),
            shared.constant().reader == self.reader_id(),
            shared.constant().writer == self.writer_id(),
            shared.constant().initial == self.initial_view(),
            shared.constant().records == (|i: usize, right: PublicationParts<T>, point: AtomicPointsTo<*mut u8>, message: FrontMessage<*mut u8>|
                records(self.binding().slot_values(), i, right, point, message)),
            shared.constant().vacant == (|_i: usize, _right: (), _seen: ThreadView| true),
    {
        &self.slots
    }

    pub(in crate::queues) proof fn activate(
        core: &Core<T, PointerSlot<T>>, capacity: u64, namespace: int,
        tracked start: BoundedStart<T, PointerSlot<T>>,
    ) -> (tracked out: (Self, PhysicalReader, EntryCache, ViewSeen, ViewSeen, ViewSeen, PhysicalWriter))
        requires core.starts_bounded(capacity, start), 0 < capacity <= usize::MAX,
        ensures
            out.0.matches_core(core), out.0.reader_id() == out.1.id(),
            out.0.initial_view() == out.5@,
            out.0.writer_id() == out.6.id(),
            out.6@.end == 0, !out.6@.reserved, out.6@.seen == out.3@, out.6@.floor == out.2.origin(),
            out.6@.tickets.valid(), out.6@.tickets.visible(out.3@),
            out.6@.tickets.positions().tail == 0,
            out.6@.tickets.positions().epoch == 2 * capacity,
            out.1@ == (ReaderProgress { ticket: 0, claimed: false, parked: false, seen: out.5@ }),
            core.initial_allocation_view() == Some(out.4@),
            out.2 == start.entry_cache(),
    {
        let tracked (binding, slots, reader, entry, words, allocation, seen, writer) =
            activate_compact::<T, PublicationParts<T>>(core, capacity, namespace,
                |slots, i, data, point, message| records::<T>(slots, i, data, point, message), start);
        let ghost values = binding@.slot_values();
        assert(slots.constant().records == (|index: usize, right: PublicationParts<T>,
            point: AtomicPointsTo<*mut u8>, message: FrontMessage<*mut u8>|
            records(values, index, right, point, message)));
        assert(slots.constant().vacant == (|_i: usize, _right: (), _view: ThreadView| true));
        let tracked state = Self { binding: binding@, slots };
        assert(state.has_typed_custody());
        (state, reader, entry, words, allocation, seen, writer)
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
