// verus: proven
//! Verified public single-producer `offer` and `fill` operations.

#[cfg(verus_keep_ghost)]
mod receipt;

#[cfg(verus_keep_ghost)]
pub use receipt::SpscEnqueue;

use super::{Producer, Single, SlotStorage};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
#[cfg(verus_keep_ghost)]
use crate::queues::WriterLease;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use receipt::{record_enqueue_map, wrap_receipt_map};

verus! {

broadcast use group_thread_view_axioms;

impl<T, S: SlotStorage<T>> Producer<T, Single, S> {
    /// A fill preserves the input vector's allocated capacity even on a short return.
    pub closed spec fn preserves_capacity(before: Vec<T>, after: Vec<T>) -> bool {
        allocated_capacity(after) == allocated_capacity(before)
    }

    /// The logical tail and acquired head in counter units when the last call refused an item.
    pub closed spec fn full_observation(&self) -> Option<(int, int)> {
        match self.carried_writer() {
            Some(lease) => match lease.refusal() {
                Some(sample) => Some((2 * self.spsc_ticket(), sample.observed.1.position)),
                None => None,
            },
            None => None,
        }
    }

    /// The observation belongs to this queue and is between the call's start and end views.
    pub closed spec fn observed_full(&self, before: ThreadView, after: ThreadView) -> bool {
        &&& self.carried_writer() matches Some(lease)
        &&& lease.refusal() matches Some(sample)
        &&& sample.full(self.arc().head_counter().loc(), 2 * self.spsc_ticket(),
            self.requested_bounded_capacity(), before, after)
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Producer<T, Single, S> {
    /// Appends `item`. If the producer sees no free slot, a bounded queue may return
    /// `Err(item)` with the original item unchanged. A consumer may still be publishing
    /// free space or may free it after the check.
    /// On an unbounded queue, a normal return is always `Ok(())`. If the producer sees no
    /// usable slot, the queue may grow even if space exists or opens before linking.
    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: Tracked<Option<SpscEnqueue<T, S>>>
        requires
            old(self).spsc_attached_at(old(view)@),
        ensures
            old(self).requested_bounded_capacity().is_some() ==>
                old(self).spsc_head_floor() <= final(self).spsc_head_floor(),
            final(self).full_observation().is_some() == result.is_err(),
            result.is_err() ==> final(self).observed_full(old(view)@, final(view)@),
            final(self).full_observation() matches Some((tail, head)) ==> {
                &&& head == final(self).spsc_head_floor()
                &&& tail == 2 * final(self).spsc_ticket()
                &&& final(self).requested_bounded_capacity() matches Some(size)
                &&& tail - head == 2 * size as int
            },
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).spsc_registry() == old(self).spsc_registry(),
            final(self).spsc_attached_at(final(view)@),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).can_release(final(view)@),
            final(self).carries_enrolled_writer(),
            final(view)@.contains(old(view)@),
            old(self).requested_bounded_capacity().is_none() ==> result == Ok(()),
            result.is_ok() == receipt@.is_some(),
            match result {
                Ok(()) => {
                    &&& final(self).spsc_ticket() == old(self).spsc_ticket() + 1
                    &&& (forall |t: int| t != old(self).spsc_ticket() ==>
                        #[trigger] final(self).enqueued_ticket(t) == old(self).enqueued_ticket(t))
                    &&& final(self).enqueued_ticket(old(self).spsc_ticket()) matches Some(stored)
                        && stored.registry() == old(self).spsc_registry()
                        && stored.ticket() == old(self).spsc_ticket()
                        && stored.item() == item
                        && final(view)@.contains(stored.published_view())
                    &&& receipt@ matches Some(enq)
                        && enq.registry() == old(self).spsc_registry()
                        && enq.ticket() == old(self).spsc_ticket()
                        && enq.item() == item
                        && final(view)@.contains(enq.published_view())
                }
                Err(returned) => {
                    &&& returned == item
                    &&& final(self).spsc_ticket() == old(self).spsc_ticket()
                    &&& (forall |t: int| #[trigger] final(self).enqueued_ticket(t)
                        == old(self).enqueued_ticket(t))
                }
            },
        opens_invariants any
    )]
    pub fn offer(&mut self, item: T) -> Result<(), T> {
        proof_decl! {
            self.bind_arc();
            self.bind_custody();
            self.bind_writer_enrollment();
            self.expose_spsc_attached(view@);
            let ghost wid = self.arc().spsc_writer_id();
            assert(self.arc().writer_enrolled(wid));
            let tracked role = self.custody.borrow_mut().tracked_take();
            let tracked lease = self.writer.borrow_mut().tracked_take();
            let ghost flag = self.arc().role_fields().producer_flag();
            let tracked state = lease.into_progress(flag.id(), role.stamp());
            let tracked next_state;
            let tracked next_role;
            let tracked refusal;
            let tracked raw_receipt;
        }
        // SAFETY: this is the only live single-producer handle, and `&mut self` excludes concurrent use.
        let result = unsafe {
            proof_with! {
                Tracked(state), Tracked(role), Tracked(&mut *view)
                => (Tracked(next_state), Tracked(next_role), Tracked(raw_receipt), Tracked(refusal))
            }
            self.core.sp_offer(item)
        };
        proof_decl! {
            let tracked next_lease = WriterLease::finish(flag.id(), next_role.stamp(), next_state, refusal);
            *self.writer.borrow_mut() = Some(next_lease);
            *self.custody.borrow_mut() = Some(next_role);
            let tracked wrapped = if raw_receipt.is_some() {
                let tracked enq = SpscEnqueue::wrap(raw_receipt.tracked_unwrap());
                let tracked copy = enq.duplicate();
                self.enqueues.borrow_mut().tracked_insert(enq.ticket(), copy);
                Some(enq)
            } else {
                None
            };
            self.bind_arc();
            self.bind_custody();
            self.bind_same_handle(old(self));
            assert forall |id| #[trigger] self.arc().writer_enrolled(id) implies
                WriterLease::writer_id(self.carried_writer()) == Some(id) by {
                self.arc().writer_enrollment_unique(id, wid);
            };
            self.bind_writer_enrollment();
            self.can_use_at(view@);
            self.can_release_at(view@);
            self.expose_spsc_attached(view@);
        }
        proof_with! { |= Tracked(wrapped) }
        result
    }

    /// Moves a prefix of `items` into the queue and returns the number moved.
    /// A bounded queue may stop when the producer sees no free slot, leaving the remaining
    /// items in order. A consumer may still be publishing free space or may free it later.
    /// An unbounded queue may grow when the producer sees no usable slot. On normal
    /// return it takes all the items and returns the original length.
    #[inline]
    #[verus_spec(taken =>
        with Tracked(view): Tracked<&mut ViewSeen>
            -> receipts: Tracked<Map<int, SpscEnqueue<T, S>>>
        requires
            old(self).spsc_attached_at(old(view)@),
        ensures
            old(self).requested_bounded_capacity().is_some() ==>
                old(self).spsc_head_floor() <= final(self).spsc_head_floor(),
            final(self).full_observation().is_some() == (taken < old(items)@.len()),
            (taken < old(items)@.len()) ==> final(self).observed_full(old(view)@, final(view)@),
            final(self).full_observation() matches Some((tail, head)) ==> {
                &&& head == final(self).spsc_head_floor()
                &&& tail == 2 * final(self).spsc_ticket()
                &&& final(self).requested_bounded_capacity() matches Some(size)
                &&& tail - head == 2 * size as int
            },
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).spsc_registry() == old(self).spsc_registry(),
            final(self).spsc_attached_at(final(view)@),
            final(self).droppable(final(view)@),
            final(self).can_use(final(view)@),
            final(self).can_release(final(view)@),
            final(self).carries_enrolled_writer(),
            final(view)@.contains(old(view)@),
            taken <= old(items)@.len(),
            final(items)@ == old(items)@.skip(taken as int),
            Self::preserves_capacity(*old(items), *final(items)),
            old(self).requested_bounded_capacity().is_none() ==> taken == old(items)@.len(),
            final(self).spsc_ticket() == old(self).spsc_ticket() + taken as int,
            forall |t: int| !(old(self).spsc_ticket() <= t < old(self).spsc_ticket() + taken as int) ==>
                #[trigger] final(self).enqueued_ticket(t) == old(self).enqueued_ticket(t),
            forall |i: int| #[trigger] receipts@.contains_key(i) <==> 0 <= i < taken as int,
            forall |i: int| 0 <= i < taken as int ==> {
                let enq = #[trigger] receipts@[i];
                &&& enq.registry() == old(self).spsc_registry()
                &&& enq.ticket() == old(self).spsc_ticket() + i
                &&& enq.item() == old(items)@[i]
                &&& final(view)@.contains(enq.published_view())
                &&& final(self).enqueued_ticket(old(self).spsc_ticket() + i) matches Some(stored)
                    && stored.registry() == old(self).spsc_registry()
                    && stored.ticket() == old(self).spsc_ticket() + i
                    && stored.item() == old(items)@[i]
                    && final(view)@.contains(stored.published_view())
            },
        opens_invariants any
    )]
    pub fn fill(&mut self, items: &mut Vec<T>) -> usize {
        proof_decl! {
            self.bind_arc();
            self.bind_custody();
            self.bind_writer_enrollment();
            self.expose_spsc_attached(view@);
            let ghost wid = self.arc().spsc_writer_id();
            let ghost reg = self.arc().spsc_registry_id();
            let ghost incoming = items@;
            assert(self.arc().writer_enrolled(wid));
            let tracked role = self.custody.borrow_mut().tracked_take();
            let tracked lease = self.writer.borrow_mut().tracked_take();
            let ghost flag = self.arc().role_fields().producer_flag();
            let tracked state = lease.into_progress(flag.id(), role.stamp());
            let ghost base_ticket = state.writer()@.end;
            let tracked next_state;
            let tracked next_role;
            let tracked refusal;
            let tracked raw_receipts;
        }
        // SAFETY: as for `offer`.
        let taken = unsafe {
            proof_with! {
                Tracked(state), Tracked(role), Tracked(&mut *view)
                => (Tracked(next_state), Tracked(next_role), Tracked(raw_receipts), Tracked(refusal))
            }
            self.core.sp_fill(items)
        };
        proof_decl! {
            let tracked next_lease = WriterLease::finish(flag.id(), next_role.stamp(), next_state, refusal);
            *self.writer.borrow_mut() = Some(next_lease);
            *self.custody.borrow_mut() = Some(next_role);
            let tracked wrapped = wrap_receipt_map(
                raw_receipts, taken as int, reg, base_ticket, incoming, view@,
            );
            record_enqueue_map(self.enqueues.borrow_mut(), &wrapped, taken as int, base_ticket);
            self.bind_arc();
            self.bind_custody();
            self.bind_same_handle(old(self));
            assert forall |id| #[trigger] self.arc().writer_enrolled(id) implies
                WriterLease::writer_id(self.carried_writer()) == Some(id) by {
                self.arc().writer_enrollment_unique(id, wid);
            };
            self.bind_writer_enrollment();
            self.can_use_at(view@);
            self.can_release_at(view@);
            self.expose_spsc_attached(view@);
        }
        proof_with! { |= Tracked(wrapped) }
        taken
    }
}
