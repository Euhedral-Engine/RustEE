// verus: proven
//! Bounded activation joins the original allocation, slot histories and cursor permissions.

use super::super::{Core, FirstChunkBinding};
use super::{BoundedStart, initial_producer_state};
use crate::queues::chunk::SlotStorage;
use crate::queues::chunk::sealed::Sealed;
pub(in crate::queues) use crate::queues::chunk::sealed::physical_cells;
use crate::queues::sp_access::verus::EntryCache;
use crate::queues::verus::bounded_spsc::{BoundedKey, Window};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

pub(in crate::queues::core) proof fn initial_window<T, S: SlotStorage<T>>(
    core: &Core<T, S>, capacity: u64, cell: spec_fn(S) -> CellId,
    tracked start: BoundedStart<T, S>,
) -> (tracked out: (Ghost<FirstChunkBinding<T, S>>, S::Initialization, Window<()>, EntryCache, ViewSeen, ViewSeen, Ghost<BoundedKey>))
    requires core.starts_bounded(capacity, start), 0 < capacity <= usize::MAX,
    ensures
        core.retains_first_chunk(out.0@.pointer(), out.0@.slot_values()),
        S::slots_initialized(out.0@.slot_values(), out.1),
        out.6@.matches_core(core),
        out.6@.cells == physical_cells(out.0@.slot_values(), cell),
        out.6@.capacity == capacity,
        out.2.is_initial(out.6@, out.3.origin(), out.4@),
        out.0@ == start.binding(),
        out.3 == start.entry_cache(),
        initial_producer_state(out.6@, out.2.head, out.2.tickets, out.3, out.4@),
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
    let tracked window = Window::<()>::empty(key, head, producer);
    (binding, initialization, window, entry, words_seen, allocation_seen, Ghost(key))
}

} // verus!
