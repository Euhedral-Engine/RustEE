// verus: proven
//! Entry observation through the producer's actual tail cursor.

use super::ProducerState;
use crate::queues::chunk::{Chunk, SlotStorage, raw_owner::borrow_raw};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{EntryCache, EntryRight, ProducerTickets};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, group_view_history, load_acquire, load_relaxed,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;

verus! {

broadcast use group_view_history;

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> ProducerState<Chunk<T, S>> {
    /// Observes the marker of the successor currently in the tail cursor.
    ///
    /// # Safety
    ///
    /// The caller owns the sole producer role and its waiting flag. The current
    /// tail allocation must remain live and permit a shared borrow for the call.
    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "Verus attaches the cursor and entry receipts to the return"
    )]
    #[verus_spec(
        with Ghost(expected): Ghost<*mut Chunk<T, S>>, Ghost(cursor_stamp): Ghost<nat>,
            Tracked(lease): Tracked<&ChunkLease<T, S>>,
            Tracked(points): Tracked<&AtomicPointsTo<*mut Chunk<T, S>>>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(right): Tracked<&EntryRight>,
            Tracked(cache): Tracked<&mut EntryCache>, Tracked(tickets): Tracked<&ProducerTickets>
                -> observed: (Ghost<LoadData>, Ghost<LoadData>, Ghost<ThreadView>)
        requires
            points.loc() == self.tail_chunk_loc(),
            sees_latest(*points, old(view)@, cursor_stamp),
            points.hist().get_value(cursor_stamp) == Some(expected),
            lease.binds(expected), old(view)@.contains(lease.initialized_at()),
            lease.chunk_value().entry_location() == right.activation().0,
            right.valid(), old(view)@.contains(right.reset_seen()),
            tickets.valid(), old(cache).current_for(*tickets),
            old(cache).matches(*right, *old(waiting)), *old(waiting),
            old(cache).renewed().is_none(),
        ensures
            observed.0@.order == Ordering::Relaxed,
            observed.0@.timestamp == cursor_stamp,
            load_relaxed(*points, old(view)@, observed.2@, expected,
                observed.0@.timestamp, observed.0@.message_view),
            observed.2@.contains(old(view)@), final(view)@.contains(observed.2@),
            final(view)@.contains(old(view)@),
            observed.1@.order == Ordering::Acquire,
            load_acquire(right.word(), observed.2@, final(view)@, !*final(waiting),
                observed.1@.timestamp, observed.1@.message_view),
            final(cache).current_for(*tickets), final(cache).matches(*right, *final(waiting)),
            final(cache).renewed().is_none(),
            if *final(waiting) {
                &&& observed.1@.timestamp == right.reset()
                &&& final(cache).floor().is_none()
            } else {
                &&& observed.1@.timestamp == right.entry().unwrap().stamp
                &&& final(cache).floor() == Some(right.entry().unwrap().floor)
                &&& final(view)@.contains(right.entry().unwrap().floor.seen)
            },
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) unsafe fn observe_tail_entry(&self, waiting: &mut bool) {
        proof_decl! {
            let ghost cursor_read;
            let ghost entry_read;
            let ghost before = view@;
        }
        let pointer = {
            proof_with! { Tracked(points), Tracked(view) => Ghost(cursor_read) }
            self.read_chunk()
        };
        proof_decl! {
            assert(points.hist().contains_timestamp(cursor_read.timestamp));
            assert(cursor_read.timestamp == cursor_stamp);
            assert(pointer == expected);
            let ghost after_cursor = view@;
            ThreadView::contains_trans(after_cursor, before, lease.initialized_at());
            ThreadView::contains_trans(after_cursor, before, right.reset_seen());
        }
        // SAFETY: The sole producer keeps its current allocation live until it links the next chunk.
        let chunk =
            verus_exec_expr! { unsafe { borrow_raw(pointer, Tracked(lease), Tracked(&*view)) } };
        {
            proof_with! { Tracked(right), Tracked(view), Tracked(cache), Tracked(tickets) => Ghost(entry_read) }
            chunk.entry_marker().observe(waiting);
        }
        proof_decl! {
            ThreadView::contains_trans(view@, after_cursor, before);
        }
        proof_with! { |= (Ghost(cursor_read), Ghost(entry_read), Ghost(after_cursor)) }
        ()
    }
}
