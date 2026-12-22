// verus: proven
//! Starts a shared compact front borrow with the actual consumer's role and Arc.

use super::{Consumer, Single};
use crate::queues::chunk::{CompactPointer, PointerSlot};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderLease;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;

#[verus_verify]
impl<T: CompactPointer> Consumer<T, Single, PointerSlot<T>> {
    /// Borrows the advertised item through the exact consumer and word.
    ///
    /// # Safety
    ///
    /// The handle must own the sole reader of its attached stationary bounded queue.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::needless_lifetimes,
        reason = "the checked view and custody follow the receiver borrow"
    )]
    #[verus_spec(item =>
        with Tracked(view): Tracked<&'a mut ViewSeen>, Tracked(credit): Tracked<OpenInvariantCredit>
        requires
            old(self).release_bound(), old(self).accessible_at(old(view)@),
            !old(self).arc().without_bounded_protocol(),
            old(self).arc().compact_bounded_protocol().matches_core(&*old(self).arc()),
            old(self).arc().initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
            old(self).carried_reader() matches Some(lease) && lease.at_published_head()
                && lease.physical().id() == old(self).arc().compact_bounded_protocol().reader_id(),
        ensures
            final(self).arc() == old(self).arc(), final(self).carried() == old(self).carried(),
            final(view)@.contains(old(view)@),
            item.is_none() ==> {
                let prior = old(self).carried_reader().unwrap();
                let next = final(self).carried_reader().unwrap();
                &&& final(self).release_bound() && final(self).carried_reader().is_some()
                &&& next.physical().id() == prior.physical().id() && next.physical()@ == prior.physical()@
                &&& next.head() == prior.head() && next.stamp() == prior.stamp()
                &&& next.parking_id() == prior.parking_id() && next.parking_receipt() == prior.parking_receipt()
            },
            item matches Some(item) ==> final(self).held_front() matches Some(front)
                && *item == front.item() && front.visible(final(view)@)
                && !final(self).release_bound(),
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn peek_first_bounded<'a>(&'a mut self) -> Option<&'a T> {
        proof! {
            self.bind_arc();
            self.bind_custody();
        }
        proof_decl! {
            let tracked role = self.custody.borrow().tracked_borrow();
            let tracked lease = self.reader.borrow_mut().tracked_take();
            let ghost flag = self.arc().role_fields().consumer_flag();
            let ghost parking = lease.parking_id();
            let ghost before = view@;
            let tracked (Ghost(head), mut reader, idle) = lease.park(flag.id(), role.stamp());
            let tracked updates;
        }
        // SAFETY: This handle owns the only cursor of its original bounded chunk.
        let slot = unsafe {
            proof_with! { Tracked(role), Tracked(&mut reader), Tracked(&mut *view), Tracked(credit)
            => Tracked(updates) }
            self.core.claim_compact_front()
        };
        proof! {
            ThreadView::contains_trans(view@, before, role.required_view());
            let tracked next = ReaderLease::bind(head, flag.id(), role.stamp(), parking, reader);
            let tracked next = if slot.is_some() {
                next.with_held_idle(idle)
            } else {
                next.with_idle(idle)
            };
            *self.reader.borrow_mut() = Some(next);
            *self.front.borrow_mut() = updates;
            self.bind_custody();
        }
        let slot = slot?;
        proof_decl! {
            let tracked front = self.front.borrow().tracked_borrow();
            let tracked reader = self.reader.borrow().tracked_borrow().borrow_physical(flag.id(), role.stamp());
        }
        // SAFETY: The slot and the retained word both borrow this sole receiver.
        let item = unsafe {
            proof_with! { Tracked(front), Tracked(reader), Tracked(&*view) }
            slot.peek_retained()
        };
        Some(item)
    }
}
