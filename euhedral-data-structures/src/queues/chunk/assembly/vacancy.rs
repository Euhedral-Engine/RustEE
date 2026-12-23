// verus: proven
//! Affine custody of a detached chunk's original cells, carried by its box.

#[cfg(verus_keep_ghost)]
pub(in crate::queues::chunk) mod packet;

#[cfg(verus_keep_ghost)]
use super::super::boxed_storage::VacantChunk;
use super::{Chunk, SlotStorage};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt};
#[cfg(verus_keep_ghost)]
use packet::later_vacancy;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use packet::vacant_chunk;
use vstd::prelude::*;

verus! {

impl<T, S: SlotStorage<T>> Chunk<T, S> {
    pub(in crate::queues) closed spec fn recycle_ready(&self) -> bool {
        &&& self.terminal_empty()
        &&& self.recycled@ matches Some(sealed)
            && vacant_chunk(*self, sealed.value(), sealed.thread_view())
    }

    /// A ready chunk names the view its vacancy was sealed at.
    pub(in crate::queues) proof fn recycle_ready_has_view(&self)
        requires self.recycle_ready(),
        ensures self.recycle_view().is_some(),
    {
        self.recycle_view_is_sealed();
    }

    pub(in crate::queues) closed spec fn holds_vacancy(&self, packet: VacantChunk<T, S>) -> bool {
        self.recycled@ matches Some(sealed) && sealed.value() == packet
    }

    /// The same cells: this is what a restaged or recovered box keeps of its original.
    pub(in crate::queues) open spec fn same_cells(&self, other: &Self) -> bool {
        &&& self.slot_values() == other.slot_values()
        &&& self.successor_location() == other.successor_location()
        &&& self.entry_location() == other.entry_location()
    }
}

/// The ring takes exactly the chunks that carry their vacancy.
pub(in crate::queues) open spec fn live_accepts<T, S: SlotStorage<T>>() -> spec_fn(Chunk<T, S>) -> bool {
    |chunk: Chunk<T, S>| chunk.recycle_ready()
}

/// The ring requires the view at which the vacancy was sealed.
pub(in crate::queues) open spec fn live_required_view<T, S: SlotStorage<T>>() -> spec_fn(Chunk<T, S>) -> Option<ThreadView> {
    |chunk: Chunk<T, S>| chunk.recycle_view()
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Chunk<T, S> {
    /// Seals the vacancy into the box; the next owner recovers it once.
    #[inline(always)]
    #[verus_spec(
        with Tracked(packet): Tracked<VacantChunk<T, S>>, Tracked(seen): Tracked<&mut ViewSeen>
        requires
            old(self).recycle_view().is_none(), old(self).terminal_empty(),
            vacant_chunk(*old(self), packet, old(seen)@),
        ensures
            final(self).same_cells(old(self)),
            final(self).recycle_ready(), final(self).holds_vacancy(packet),
            final(self).recycle_view() == Some(final(seen)@),
            final(seen)@.contains(old(seen)@),
        opens_invariants any
        no_unwind
    )]
    pub(in crate::queues) fn install_vacancy(&mut self) {
        proof_decl! {
            let ghost before = *self;
            let tracked (sealed, ready) = ViewAt::new_incl(packet, *seen);
            later_vacancy(before, packet, seen@, ready@);
            *self.recycled.borrow_mut() = Some(sealed);
            *seen = ready;
        }
    }

    /// Takes the vacancy back out of a received box.
    #[inline(always)]
    #[verus_spec(
        with Tracked(seen): Tracked<&ViewSeen> -> packet: Tracked<VacantChunk<T, S>>
        requires
            old(self).recycle_ready(),
            seen@.contains(old(self).recycle_view().unwrap()),
        ensures
            final(self).same_cells(old(self)),
            final(self).terminal_empty(), final(self).recycle_view().is_none(),
            old(self).holds_vacancy(packet@),
            vacant_chunk(*final(self), packet@, seen@),
        opens_invariants any
        no_unwind
    )]
    #[allow(dead_code, reason = "the recycler pop caller is composed separately")]
    #[allow(clippy::unused_unit, reason = "the proof returns the recovered packet")]
    pub(in crate::queues) fn recover_vacancy(&mut self) {
        proof_decl! {
            let tracked sealed = self.recycled.borrow_mut().tracked_take();
            let tracked packet = sealed.into_inner(*seen);
            later_vacancy(*self, packet, sealed.thread_view(), seen@);
        }
        proof_with! { |= Tracked(packet) }
        ()
    }
}
