// verus: proven
//! Affine custody of a detached chunk's original cells, carried by its box.

#[cfg(verus_keep_ghost)]
pub(in crate::queues::chunk) mod packet;

use super::super::boxed_storage::VacantChunk;
use super::{Chunk, SlotStorage};
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt};
#[cfg(verus_keep_ghost)]
use packet::{later_vacancy, vacant_chunk};
use vstd::prelude::*;

verus! {

impl<T, S: SlotStorage<T>> Chunk<T, S> {
    pub(in crate::queues) closed spec fn recycle_ready(&self) -> bool {
        &&& self.terminal_empty()
        &&& self.recycled@ matches Some(sealed)
            && vacant_chunk(*self, sealed.value(), sealed.thread_view())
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

    /// Seals the vacancy into the box; the next owner recovers it once.
    #[inline(always)]
    #[allow(dead_code, reason = "the recycler callers are composed separately")]
    pub(in crate::queues) fn install_vacancy(
        &mut self,
        Tracked(packet): Tracked<VacantChunk<T, S>>,
        Tracked(seen): Tracked<&mut ViewSeen>,
    )
        requires
            old(self).recycle_view().is_none(), old(self).terminal_empty(),
            vacant_chunk(*old(self), packet, old(seen)@),
        ensures
            final(self).same_cells(old(self)),
            final(self).recycle_ready(), final(self).holds_vacancy(packet),
            final(self).recycle_view() == Some(final(seen)@),
            final(seen)@.contains(old(seen)@),
        opens_invariants none
        no_unwind
    {
        proof {
            let ghost before = *self;
            let tracked (sealed, ready) = ViewAt::new_incl(packet, *seen);
            later_vacancy(before, packet, seen@, ready@);
            *self.recycled.borrow_mut() = Some(sealed);
            *seen = ready;
        }
    }

    /// Takes the vacancy back out of a received box.
    #[inline(always)]
    #[allow(dead_code, reason = "the recycler callers are composed separately")]
    pub(in crate::queues) fn recover_vacancy(
        &mut self,
        Tracked(seen): Tracked<&ViewSeen>,
    ) -> (packet: Tracked<VacantChunk<T, S>>)
        requires
            old(self).recycle_ready(),
            seen@.contains(old(self).recycle_view().unwrap()),
        ensures
            final(self).same_cells(old(self)),
            final(self).terminal_empty(), final(self).recycle_view().is_none(),
            old(self).holds_vacancy(packet@),
            vacant_chunk(*final(self), packet@, seen@),
        opens_invariants none
        no_unwind
    {
        let tracked packet;
        proof {
            let tracked sealed = self.recycled.borrow_mut().tracked_take();
            packet = sealed.into_inner(*seen);
            later_vacancy(*self, packet, sealed.thread_view(), seen@);
        }
        Tracked(packet)
    }
}

} // verus!
