// verus: proven
//! Bounded activation joins the original allocation, slot histories and cursor permissions.

use super::super::{Core, FirstChunkBinding};
use super::BoundedStart;
use crate::queues::chunk::sealed::Sealed;
use crate::queues::chunk::{
    CompactPointer, PointerSlot, SlotStorage, TaggedSlot, compact_allocation, empty_slots,
    tagged_allocation,
};
use crate::queues::queue_utils::EMPTY;
use crate::queues::sp_access::verus::EntryCache;
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
use crate::queues::verus::bounded_physical::{PhysicalInvariant, PhysicalReader, ReaderProgress};
use crate::queues::verus::bounded_reuse_view::covers_head_message;
use crate::queues::verus::bounded_spsc::{BoundedKey, Window};
use crate::queues::verus::front_history::FrontMessage;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::{Objective, ThreadView, ViewAt, ViewSeen};
use std::ptr;
use vstd::cell::CellId;
use vstd::cell::pcell_maybe_uninit::PointsTo;
use vstd::prelude::*;

verus! {

pub(in crate::queues) type PhysicalStart<T, S, R, E, V> = (
    Ghost<FirstChunkBinding<T, S>>, PhysicalInvariant<R, E, V>, PhysicalReader,
    EntryCache, ViewSeen, ViewSeen, ViewSeen, PhysicalWriter,
);

pub(in crate::queues) open spec fn physical_cells<S>(
    slots: Seq<S>, cell: spec_fn(S) -> CellId,
) -> Seq<CellId> {
    Seq::new(slots.len(), |i: int| cell(slots[i]))
}

proof fn initial_window<T, S: SlotStorage<T>, R: Objective>(
    core: &Core<T, S>, capacity: u64, cell: spec_fn(S) -> CellId,
    tracked start: BoundedStart<T, S>,
) -> (tracked out: (Ghost<FirstChunkBinding<T, S>>, S::Initialization, Window<R>, EntryCache, ViewSeen, ViewSeen, Ghost<BoundedKey>))
    requires core.starts_bounded(capacity, start), 0 < capacity <= usize::MAX,
    ensures
        core.retains_first_chunk(out.0@.pointer(), out.0@.slot_values()),
        S::slots_initialized(out.0@.slot_values(), out.1),
        out.6@.matches_core(core),
        out.6@.cells == physical_cells(out.0@.slot_values(), cell),
        out.6@.capacity == capacity,
        out.2.valid(out.6@), out.2.first() == 0, out.2.end() == 0,
        out.2.claim.is_none(), out.2.reservation().is_none(),
        out.2.head_ticket() == 0, out.2.tail_ticket() == 0,
        out.2.released == 0, out.2.cleared == 0,
        out.2.rights == Map::empty(), out.2.retired == Map::empty(),
        out.2.tickets.visible(out.4@),
        out.3.current_for(out.2.tickets), out.3.entered(out.2.head),
        covers_head_message(out.2.head, out.3.origin()),
        out.2.tickets.positions().epoch == out.3.origin().position + 2 * capacity,
        out.4@.contains(out.3.origin().seen),
        out.3 == start.entry_cache(),
        core.initial_allocation_view() == Some(out.5@),
{
    let tracked (slots, producer, head, entry, words_seen, allocation_seen) =
        core.into_bounded_start(capacity, start);
    core.first_slot_custody(slots);
    let tracked (binding, initialization) = slots;
    let ghost key = BoundedKey {
        head: core.head_counter().loc(), epoch: core.epoch_counter().loc(),
        tail: core.tail_counter().loc(), head_chunk: core.head_chunk_id(),
        tail_chunk: core.tail_chunk_loc(), capacity: capacity as usize,
        cells: physical_cells(binding@.slot_values(), cell),
    };
    let tracked window = Window::<R>::empty(key, head, producer);
    (binding, initialization, window, entry, words_seen, allocation_seen, Ghost(key))
}

pub(in crate::queues) proof fn activate_compact<T: CompactPointer, R: Objective>(
    core: &Core<T, PointerSlot<T>>, capacity: u64, namespace: int,
    records: spec_fn(Seq<PointerSlot<T>>, usize, R, AtomicPointsTo<*mut u8>, FrontMessage<*mut u8>) -> bool,
    tracked start: BoundedStart<T, PointerSlot<T>>,
) -> (tracked out: PhysicalStart<T, PointerSlot<T>, R, (), *mut u8>)
    requires core.starts_bounded(capacity, start), 0 < capacity <= usize::MAX,
    ensures
        core.retains_first_chunk(out.0@.pointer(), out.0@.slot_values()),
        out.1.constant().window.matches_core(core),
        out.1.constant().window.cells == physical_cells(out.0@.slot_values(),
            |slot: PointerSlot<T>| slot.bounded_word()),
        out.1.constant().reader == out.2.id(), out.1.constant().initial == out.6@,
        out.1.constant().vacancy == ptr::null_mut::<u8>(),
        out.1.constant().vacancy.addr() == 0,
        out.1.constant().vacant == (|_index: usize, _vacant: (), _seen: ThreadView| true),
        out.1.constant().payload == compact_allocation::compact_payload_word(),
        out.1.constant().records == (|i: usize, data: R, point: AtomicPointsTo<*mut u8>, message: FrontMessage<*mut u8>|
            records(out.0@.slot_values(), i, data, point, message)),
        out.1.namespace() == namespace,
        out.1.constant().writer == out.7.id(),
        out.7@.end == 0, !out.7@.reserved, out.7@.seen == out.4@, out.7@.floor == out.3.origin(),
        out.7@.tickets.valid(), out.7@.tickets.visible(out.4@),
        out.7@.tickets.positions().tail == 0,
        out.7@.tickets.positions().epoch == 2 * capacity,
        out.2@ == (ReaderProgress { ticket: 0, claimed: false, parked: false, seen: out.6@ }),
        core.initial_allocation_view() == Some(out.5@),
        out.3 == start.entry_cache(),
{
    let tracked (binding, initialized, window, entry, words_seen, allocation_seen, key) =
        initial_window::<T, PointerSlot<T>, R>(core, capacity, |slot: PointerSlot<T>| slot.bounded_word(), start);
    let ghost slots = binding@.slot_values();
    empty_slots::compact_initialization_matches(slots, initialized);
    let tracked (physical, reader, slots_seen, writer) =
        compact_allocation::install_physical(slots, key@, namespace,
            |i, data, point, message| records(slots, i, data, point, message),
            initialized, window, entry.origin(), words_seen@);
    (binding, physical, reader, entry, words_seen, allocation_seen, slots_seen, writer)
}

pub(in crate::queues) proof fn activate_tagged<T, R: Objective>(
    core: &Core<T, TaggedSlot<T>>, capacity: u64, namespace: int,
    records: spec_fn(Seq<TaggedSlot<T>>, usize, R, AtomicPointsTo<u8>, FrontMessage<u8>) -> bool,
    tracked start: BoundedStart<T, TaggedSlot<T>>,
) -> (tracked out: PhysicalStart<T, TaggedSlot<T>, R, ViewAt<PointsTo<T>>, u8>)
    requires core.starts_bounded(capacity, start), 0 < capacity <= usize::MAX,
    ensures
        core.retains_first_chunk(out.0@.pointer(), out.0@.slot_values()),
        out.1.constant().window.matches_core(core),
        out.1.constant().window.cells == physical_cells(out.0@.slot_values(),
            |slot: TaggedSlot<T>| slot.bounded_word()),
        out.1.constant().reader == out.2.id(), out.1.constant().initial == out.6@,
        out.1.constant().vacancy == EMPTY,
        out.1.constant().payload == tagged_allocation::tagged_payload_word(),
        out.1.constant().records == (|i: usize, data: R, point: AtomicPointsTo<u8>, message: FrontMessage<u8>|
            records(out.0@.slot_values(), i, data, point, message)),
        out.1.constant().vacant == (|i: usize, value: ViewAt<PointsTo<T>>, seen: ThreadView|
            tagged_allocation::tagged_vacancy(out.0@.slot_values(), i, value, seen)),
        out.1.namespace() == namespace,
        out.1.constant().writer == out.7.id(),
        out.7@.end == 0, !out.7@.reserved, out.7@.seen == out.4@, out.7@.floor == out.3.origin(),
        out.7@.tickets.valid(), out.7@.tickets.visible(out.4@),
        out.7@.tickets.positions().tail == 0,
        out.7@.tickets.positions().epoch == 2 * capacity,
        out.2@ == (ReaderProgress { ticket: 0, claimed: false, parked: false, seen: out.6@ }),
        core.initial_allocation_view() == Some(out.5@),
        out.3 == start.entry_cache(),
{
    let tracked (binding, initialized, window, entry, words_seen, allocation_seen, key) =
        initial_window::<T, TaggedSlot<T>, R>(core, capacity, |slot: TaggedSlot<T>| slot.bounded_word(), start);
    let ghost slots = binding@.slot_values();
    empty_slots::tagged_initialization_matches(slots, initialized);
    let tracked (physical, reader, slots_seen, writer) =
        tagged_allocation::install_physical(slots, key@, namespace,
            |i, data, point, message| records(slots, i, data, point, message),
            initialized, window, entry.origin(), words_seen@);
    (binding, physical, reader, entry, words_seen, allocation_seen, slots_seen, writer)
}

} // verus!
