// verus: proven
//! Affine custody of a detached chunk's original cells, carried by its box.

#[cfg(verus_keep_ghost)]
pub(in crate::queues::chunk) mod packet;

use super::{Chunk, SlotStorage};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt};
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use packet::{VacantChunk, entry_changed, later_vacancy, vacant_chunk};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

impl<T, S: SlotStorage<T>> Chunk<T, S> {
    pub(in crate::queues) closed spec fn recycle_ready(&self) -> bool {
        &&& self.terminal_empty()
        &&& self.recycled@ matches Some(sealed)
            && vacant_chunk(*self, sealed.value(), sealed.thread_view())
    }

    /// Ready, of the queue's slot count, and sealed with an entry marker that belongs to no producer
    /// or to this queue's head.
    pub(in crate::queues) closed spec fn recycle_ready_for(&self, mp: bool, len: usize, head: CellId) -> bool {
        &&& self.recycle_ready()
        &&& self.slot_values().len() == len
        &&& self.recycled@ matches Some(sealed) && entry_ready(mp, sealed.value(), head)
    }

    /// A chunk the ring accepts is ready and names the view its vacancy was sealed at.
    pub(in crate::queues) proof fn recycle_ready_for_has_view(&self, mp: bool, len: usize, head: CellId)
        requires self.recycle_ready_for(mp, len, head),
        ensures self.recycle_ready(), self.recycle_view().is_some(),
    {
    }

    pub(in crate::queues) closed spec fn holds_vacancy(&self, packet: VacantChunk<T, S>) -> bool {
        self.recycled@ matches Some(sealed) && sealed.value() == packet
    }

    /// Installing a vacancy changes only the erased recycling packet.
    pub(in crate::queues) closed spec fn installed_on(&self, original: &Self) -> bool {
        *self == (Self { recycled: self.recycled, ..*original })
    }

    /// The same cells: this is what a restaged or recovered box keeps of its original.
    pub(in crate::queues) open spec fn same_cells(&self, other: &Self) -> bool {
        &&& self.slot_values() == other.slot_values()
        &&& self.successor_location() == other.successor_location()
        &&& self.entry_location() == other.entry_location()
    }
}

/// The entry marker of a packet belongs to no producer or to the queue whose head is `head`.
/// A multi-producer queue (`mp`) never resets a marker, so its chunks must start entered.
pub(in crate::queues) open spec fn entry_ready<T, S: SlotStorage<T>>(
    mp: bool, packet: VacantChunk<T, S>, head: CellId,
) -> bool {
    &&& packet.3.owner() is None || packet.3.owner() == Some(head)
    &&& mp ==> packet.3.initial_entered()
}

/// The ring takes exactly the chunks of the queue's slot count that carry their vacancy and whose
/// entry marker the queue may reset.
pub(in crate::queues) open spec fn live_accepts<T, S: SlotStorage<T>>(
    mp: bool, len: usize, head: CellId,
) -> spec_fn(Chunk<T, S>) -> bool {
    |chunk: Chunk<T, S>| chunk.recycle_ready_for(mp, len, head)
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
        with Tracked(packet): Tracked<VacantChunk<T, S>>, Tracked(seen): Tracked<&mut ViewSeen>,
            Ghost(mp): Ghost<bool>, Ghost(len): Ghost<usize>, Ghost(head): Ghost<CellId>
        requires
            old(self).recycle_view().is_none(), old(self).terminal_empty(),
            vacant_chunk(*old(self), packet, old(seen)@),
            old(self).slot_values().len() == len, entry_ready(mp, packet, head),
        ensures
            final(self).same_cells(old(self)), final(self).installed_on(old(self)),
            final(self).recycle_ready(), final(self).holds_vacancy(packet),
            final(self).recycle_ready_for(mp, len, head),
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
        with Tracked(seen): Tracked<&ViewSeen>, Ghost(mp): Ghost<bool>, Ghost(len): Ghost<usize>, Ghost(head): Ghost<CellId>
            -> packet: Tracked<VacantChunk<T, S>>
        requires
            old(self).recycle_ready_for(mp, len, head),
            seen@.contains(old(self).recycle_view().unwrap()),
        ensures
            final(self).slot_values().len() == len, entry_ready(mp, packet@, head),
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
