// verus: proven
//! Objective custody of the physical tagged slot publication.

use super::{FULL, Ordering, PublishedValue, StoreData, TaggedSlot};
use crate::queues::chunk::tagged_allocation::tagged_vacancy;
use crate::queues::core::Core;
use crate::queues::core::assembly::FirstChunkBinding;
use crate::queues::core::assembly::activation::BoundedStart;
use crate::queues::core::assembly::activation::physical::{activate_tagged, physical_cells};
use crate::queues::sp_access::verus::EntryCache;
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
use crate::queues::verus::bounded_physical::{
    PhysicalInvariant, PhysicalKey, PhysicalReader, ReaderProgress,
};
use crate::queues::verus::front_history::FrontMessage;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
use vstd::cell::CellId;
use vstd::cell::pcell_maybe_uninit::PointsTo;
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(T)]
pub tracked struct TaggedBoundedState<T> {
    ghost binding: FirstChunkBinding<T, TaggedSlot<T>>,
    tracked slots: PhysicalInvariant<PublicationParts<T>, Vacancy<T>, u8>,
}



pub(in crate::queues::chunk) type PublicationParts<T> = (ViewAt<PointsTo<T>>, Ghost<(StoreData, CellId)>);
pub(in crate::queues::chunk) type TaggedCell<T> = ViewAt<PointsTo<T>>;
pub(in crate::queues::chunk) type Vacancy<T> = TaggedCell<T>;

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

    pub(in crate::queues::chunk) proof fn unpack_recorded(
        slots: Seq<TaggedSlot<T>>, index: usize, tracked parts: PublicationParts<T>,
        point: AtomicPointsTo<u8>, message: FrontMessage<u8>,
    ) -> (tracked published: Self)
        requires records(slots, index, parts, point, message),
        ensures
            published.physical_parts() == parts,
            published.matches(&slots[index as int], point),
            published.receipt().timestamp == message.stamp,
            published.required_view() == message.message,
            published.item() == parts.0.value().value(),
    {
        Self::unpack_physical(parts)
    }

    pub(in crate::queues::chunk) proof fn pack_recorded(
        tracked self, slots: Seq<TaggedSlot<T>>, index: usize, point: AtomicPointsTo<u8>,
    ) -> (tracked parts: PublicationParts<T>)
        requires index < slots.len(), self.matches(&slots[index as int], point),
        ensures
            parts == self.physical_parts(),
            parts.0.value().is_init(),
            parts.0.value().value() == self.item(),
            parts.0.thread_view() == self.staged_view(),
            parts.1@ == (self.receipt(), point.loc()),
            self.receipt().order == Ordering::Release,
            records(slots, index, parts, point, FrontMessage {
                stamp: self.receipt().timestamp, word: FULL, message: self.required_view(),
            }),
    {
        self.pack_physical()
    }
}


impl<T> TaggedBoundedState<T> {
    pub(in crate::queues) closed spec fn binding(&self) -> FirstChunkBinding<T, TaggedSlot<T>> {
        self.binding
    }

    pub(in crate::queues) closed spec fn reader_id(&self) -> vstd::resource::Loc {
        self.slots.constant().reader
    }

    pub(in crate::queues) closed spec fn writer_id(&self) -> vstd::resource::Loc {
        self.slots.constant().writer
    }

    pub(in crate::queues) closed spec fn initial_view(&self) -> ThreadView {
        self.slots.constant().initial
    }

    pub(in crate::queues) closed spec fn namespace(&self) -> int { self.slots.namespace() }

    pub(in crate::queues) closed spec fn shared_key(&self) -> PhysicalKey<PublicationParts<T>, Vacancy<T>, u8> {
        self.slots.constant()
    }

    pub(in crate::queues) closed spec fn has_typed_custody(&self) -> bool {
        let data = self.binding().slot_values();
        let key = self.shared_key();
        &&& key.records == (|i: usize, right: PublicationParts<T>, point: AtomicPointsTo<u8>, message: FrontMessage<u8>|
            records(data, i, right, point, message))
        &&& key.vacant == (|i: usize, right: Vacancy<T>, seen: ThreadView| tagged_vacancy(data, i, right, seen))
    }

    pub(in crate::queues) open spec fn matches_core(&self, core: &Core<T, TaggedSlot<T>>) -> bool {
        let binding = self.binding();
        let key = self.shared_key();
        &&& core.retains_first_chunk(binding.pointer(), binding.slot_values())
        &&& self.has_typed_custody()
        &&& key.window.matches_core(core)
        &&& key.window.cells == physical_cells(binding.slot_values(), |slot: TaggedSlot<T>| slot.bounded_word())
        &&& key.vacancy == crate::queues::queue_utils::EMPTY
        &&& key.payload == crate::queues::chunk::tagged_allocation::tagged_payload_word()
    }

    pub(in crate::queues::chunk) proof fn borrow_slots<'a>(
        tracked &'a self, core: &Core<T, TaggedSlot<T>>,
    ) -> (tracked shared: &'a PhysicalInvariant<PublicationParts<T>, Vacancy<T>, u8>)
        requires self.matches_core(core),
        ensures
            core.retains_first_chunk(self.binding().pointer(), self.binding().slot_values()),
            shared.constant() == self.shared_key(),
            shared.namespace() == self.namespace(),
            shared.constant().window.matches_core(core),
            shared.constant().window.cells == physical_cells(self.binding().slot_values(),
                |slot: TaggedSlot<T>| slot.bounded_word()),
            shared.constant().vacancy == crate::queues::queue_utils::EMPTY,
            shared.constant().payload == crate::queues::chunk::tagged_allocation::tagged_payload_word(),
            shared.constant().reader == self.reader_id(),
            shared.constant().writer == self.writer_id(),
            shared.constant().initial == self.initial_view(),
            shared.constant().records == (|i: usize, right: PublicationParts<T>, point: AtomicPointsTo<u8>, message: FrontMessage<u8>|
                records(self.binding().slot_values(), i, right, point, message)),
            shared.constant().vacant == (|i: usize, right: Vacancy<T>, seen: ThreadView|
                tagged_vacancy(self.binding().slot_values(), i, right, seen)),
    {
        &self.slots
    }

    pub(in crate::queues) proof fn activate(
        core: &Core<T, TaggedSlot<T>>, capacity: u64, namespace: int,
        tracked start: BoundedStart<T, TaggedSlot<T>>,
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
            activate_tagged::<T, PublicationParts<T>>(core, capacity, namespace,
                |slots, i, data, point, message| records::<T>(slots, i, data, point, message), start);
        let ghost values = binding@.slot_values();
        assert(slots.constant().records == (|index: usize, right: PublicationParts<T>,
            point: AtomicPointsTo<u8>, message: FrontMessage<u8>|
            records(values, index, right, point, message)));
        assert(slots.constant().vacant == (|i: usize, right: Vacancy<T>, view: ThreadView|
            tagged_vacancy(values, i, right, view)));
        let tracked state = Self { binding: binding@, slots };
        assert(state.has_typed_custody());
        (state, reader, entry, words, allocation, seen, writer)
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
    assert(packet.1.constant().vacant == (|i: usize, value: ViewAt<PointsTo<T>>, seen: ThreadView|
        tagged_vacancy(packet.0@.slot_values(), i, value, seen)));
}

} // verus!
