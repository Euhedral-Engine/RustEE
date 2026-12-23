// verus: proven
//! The packet that proves a detached chunk empty.

use super::super::{Chunk, SlotStorage};
use crate::queues::sp_access::verus::EntryRight;
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use std::ptr;
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

/// The latest EMPTY history and uninitialized payload of every slot, the null successor
/// history and the original entry marker, with the stamp of the successor's null.
pub(in crate::queues) type VacantChunk<T, S> = (
    <S as crate::queues::chunk::sealed::Sealed>::Initialization,
    AtomicPointsTo<*mut Chunk<T, S>>,
    Ghost<nat>,
    EntryRight,
);

/// The packet covers exactly the slots of `chunk` (`slots_vacant` is an iff on the index set),
/// its null successor cell and its original entry marker, all latest at `view`.
pub(in crate::queues) open spec fn vacant_chunk<T, S: SlotStorage<T>>(
    chunk: Chunk<T, S>, packet: VacantChunk<T, S>, view: ThreadView,
) -> bool {
    &&& S::slots_vacant(chunk.slot_values(), packet.0)
    &&& view.contains(S::vacancy_view(packet.0))
    &&& packet.1.loc() == chunk.successor_location()
    &&& packet.1.hist().get_value(packet.2@) == Some(ptr::null_mut::<Chunk<T, S>>())
    &&& sees_latest(packet.1, view, packet.2@)
    &&& packet.3.valid()
    &&& packet.3.word().loc() == chunk.entry_location()
    &&& view.contains(packet.3.reset_seen())
    &&& sees_latest(packet.3.word(), view, packet.3.latest())
}

/// The pieces `Chunk::new` hands back for a fresh chunk, seen at a view that holds every view
/// they were made at, form the same packet as a recycled chunk's.
pub(in crate::queues) proof fn fresh_vacant_chunk<T, S: SlotStorage<T>>(
    chunk: Chunk<T, S>, packet: VacantChunk<T, S>, view: ThreadView, next_view: ThreadView,
)
    requires
        S::slots_initialized(chunk.slot_values(), packet.0),
        packet.1.loc() == chunk.successor_location(),
        packet.1.hist().is_singleton(packet.2@, (ptr::null_mut::<Chunk<T, S>>(), next_view)),
        packet.1.get_timestamp(next_view) == Some(packet.2@),
        packet.3.valid(), packet.3.entry().is_none(),
        packet.3.word().loc() == chunk.entry_location(),
        packet.3.word().get_timestamp(packet.3.reset_seen()) == Some(packet.3.reset()),
        view.contains(S::vacancy_view(packet.0)),
        view.contains(next_view),
        view.contains(packet.3.reset_seen()),
    ensures vacant_chunk(chunk, packet, view),
{
    S::initial_vacancies(chunk.slot_values(), packet.0);
    packet.1.get_timestamp_monotonic(view, next_view);
    packet.3.word().get_timestamp_monotonic(view, packet.3.reset_seen());
}

/// A packet whose entry marker was reset, or restarted, at a later view is still the packet of the
/// same chunk.
pub(in crate::queues) proof fn entry_changed<T, S: SlotStorage<T>>(
    chunk: Chunk<T, S>, packet: VacantChunk<T, S>, entry: EntryRight, earlier: ThreadView,
    current: ThreadView,
)
    requires
        vacant_chunk(chunk, packet, earlier), current.contains(earlier),
        entry.valid(), entry.entry().is_none(),
        entry.word().loc() == chunk.entry_location(),
        current.contains(entry.reset_seen()),
    ensures vacant_chunk(chunk, (packet.0, packet.1, packet.2, entry), current),
{
    ThreadView::contains_trans(current, earlier, S::vacancy_view(packet.0));
    packet.1.get_timestamp_monotonic(current, earlier);
    entry.word().get_timestamp_monotonic(current, entry.reset_seen());
}

pub(in crate::queues) proof fn later_vacancy<T, S: SlotStorage<T>>(
    chunk: Chunk<T, S>, packet: VacantChunk<T, S>, earlier: ThreadView, current: ThreadView,
)
    requires vacant_chunk(chunk, packet, earlier), current.contains(earlier),
    ensures vacant_chunk(chunk, packet, current),
{
    ThreadView::contains_trans(current, earlier, S::vacancy_view(packet.0));
    ThreadView::contains_trans(current, earlier, packet.3.reset_seen());
    packet.1.get_timestamp_monotonic(current, earlier);
    packet.3.word().get_timestamp_monotonic(current, earlier);
}

} // verus!
