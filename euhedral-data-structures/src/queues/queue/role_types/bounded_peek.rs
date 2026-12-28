// verus: proven
//! Starts a shared compact front borrow with the actual consumer's role and Arc.

use super::{Consumer, ReceiverFront, Single};
use crate::queues::chunk::{CompactPointer, PointerSlot};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::empty_slots::compact_held_ready;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::sealed::Sealed;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderLease;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::BoundedFrontRead;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;

verus! {

impl<T: CompactPointer> Consumer<T, Single, PointerSlot<T>> {
    #[inline(always)]
    #[allow(dead_code, reason = "checked callers borrow the erased front receipt")]
    pub(in crate::queues) fn borrow_held_compact_front(&self)
        -> (held: Tracked<&ReceiverFront<PointerSlot<T>>>)
        requires self.held_front().is_some(),
        ensures *held@ == self.held_front().unwrap(),
        opens_invariants none
        no_unwind
    {
        Tracked(self.front.borrow().tracked_borrow())
    }
}

} // verus!

#[verus_verify]
impl<T: CompactPointer> Consumer<T, Single, PointerSlot<T>> {
    /// Borrows the advertised item through the exact consumer and word.
    ///
    /// # Safety
    ///
    /// This handle must be the sole reader of its stationary bounded queue and inherit any
    /// earlier consumer's clears. Hold that role without reentry until the borrow ends.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::needless_lifetimes,
        reason = "the checked view and custody follow the receiver borrow"
    )]
    #[verus_spec(item =>
        with Tracked(view): Tracked<&'a mut ViewSeen>, Tracked(credit): Tracked<OpenInvariantCredit>
            -> observed: Ghost<BoundedFrontRead<*mut u8>>
        requires
            old(self).release_bound(), old(self).accessible_at(old(view)@),
            !old(self).arc().without_bounded_protocol(),
            old(self).arc().compact_bounded_protocol().matches_core(&*old(self).arc()),
            old(self).arc().initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
            old(self).carried_reader() matches Some(lease) && lease.at_published_head()
                && !lease.physical()@.republished && !lease.physical()@.front_parked
                && lease.physical().id() == old(self).arc().compact_bounded_protocol().reader_id()
                && lease.parking_receipt().is_some()
                && lease.parking_id() == PointerSlot::<T>::parking_id(old(self).arc().bounded_state()),
        ensures
            final(self).arc() == old(self).arc(), final(self).carried() == old(self).carried(),
            final(self).carried_spsc_active().is_none(),
            final(self).carried_mp_active().is_none(),
            final(view)@.contains(old(view)@), final(self).accessible_at(final(view)@), final(self).role_bound(),
            ({
                let prior = old(self).carried_reader().unwrap().physical();
                observed@.at(old(self).arc().compact_bounded_protocol().window_key(), prior@.ticket,
                    core::ptr::null_mut::<u8>(), prior@.seen, old(view)@, final(view)@)
            }),
            item.is_none() == observed@.slot.publication.is_none(),
            ({
                let prior = old(self).carried_reader().unwrap();
                let next = final(self).carried_reader().unwrap();
                &&& final(self).carried_reader().is_some()
                &&& next.matches(prior.flag(), prior.stamp())
                &&& next.flag() == prior.flag() && next.stamp() == prior.stamp()
                &&& next.head() == prior.head()
                &&& next.parking_id() == prior.parking_id() && next.parking_receipt() == prior.parking_receipt()
                &&& next.physical().id() == prior.physical().id()
                &&& next.physical()@.published == prior.physical()@.published
                &&& next.physical()@.seen == prior.physical()@.seen
                &&& !next.physical()@.taken
                &&& next.physical()@.republished == prior.physical()@.republished
                &&& next.physical()@.front_parked == prior.physical()@.front_parked
                &&& item.is_none() ==> next.physical()@ == prior.physical()@
                    && final(self).release_bound() && final(self).held_front().is_none()
                    && final(self).droppable(final(view)@)
                &&& item.is_some() ==> next.held_idle_valid()
            }),
            item matches Some(item) ==> final(self).held_front() matches Some(front) && {
                let reader = final(self).carried_reader().unwrap().physical();
                &&& reader@.ticket == observed@.slot.ticket + 1 && reader@.loaned()
                &&& *item == front.item() && front.visible(final(view)@)
                &&& front.at_core(&*final(self).arc(), reader)
                &&& front.registry() == final(self).arc().compact_bounded_protocol().registry_id()
                &&& front.observed(observed@.slot)
                &&& front.repeats(&final(self).arc().compact_bounded_protocol(), reader)
                &&& !final(self).release_bound()
                &&& final(self).droppable(final(view)@)
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn peek_first_bounded<'a>(&'a mut self) -> Option<&'a T> {
        proof! {
            self.expose_single_protocol();
            self.bind_arc();
            self.bind_custody();
        }
        proof_decl! {
            let tracked role = self.custody.borrow().tracked_borrow();
            let tracked lease = self.reader.borrow_mut().tracked_take();
            let ghost flag = self.arc().role_fields().consumer_flag();
            let ghost prior = lease;
            let ghost parking = lease.parking_id();
            let ghost before = view@;
            let tracked (Ghost(head), mut reader, idle) = lease.park(flag.id(), role.stamp());
            let tracked updates;
            let ghost observed;
        }
        // SAFETY: This handle owns the only cursor of its original bounded chunk.
        let slot = unsafe {
            proof_with! { Tracked(role), Tracked(&mut reader), Tracked(&mut *view), Tracked(credit)
            => (Tracked(updates), Ghost(observed)) }
            self.core.claim_compact_front()
        };
        proof! {
            ThreadView::contains_trans(view@, before, role.required_view());
            ThreadView::contains_trans(view@, before, prior.physical()@.seen);
            assert(reader@.seen == prior.physical()@.seen);
            let tracked next = ReaderLease::bind(head, flag.id(), role.stamp(), parking, reader);
            let tracked next = if slot.is_some() {
                next.with_held_idle(idle)
            } else {
                next.with_idle(idle)
            };
            assert(next.flag() == prior.flag() && next.stamp() == prior.stamp());
            assert(next.parking_id() == prior.parking_id() && next.parking_receipt() == prior.parking_receipt());
            assert(next.physical().id() == prior.physical().id() && next.physical()@.published == prior.physical()@.published);
            *self.reader.borrow_mut() = Some(next);
            *self.front.borrow_mut() = updates;
            self.bind_custody();
            assert(self.accessible_at(view@));
            if slot.is_none() {
                assert(self.release_bound());
                assert(next.physical()@ == prior.physical()@);
            } else {
                assert(self.front@.unwrap().at_core(&*self.arc(), next.physical()));
                self.front@.unwrap().project_core(&*self.arc(), next.physical());
                assert(self.front@.unwrap().registry() == self.arc().compact_bounded_protocol().registry_id());
                assert(self.front@.unwrap().observed(observed.slot));
                compact_held_ready::<T>(&*self.arc(), self.front@.unwrap(), next.physical(), view@);
                assert(self.held_facts(view@));
                self.held_releasable_is(view@);
            }
        }
        let item = if let Some(slot) = slot {
            proof_decl! {
                let tracked front = self.front.borrow().tracked_borrow();
                let tracked reader = self.reader.borrow().tracked_borrow().borrow_physical(flag.id(), role.stamp());
            }
            // SAFETY: The sole receiver kept the view after prior clears and
            // acquired the publication. Its loan prevents reuse during the borrow.
            let item = unsafe {
                proof_with! { Tracked(front), Tracked(reader), Tracked(&*view) }
                slot.peek_retained()
            };
            Some(item)
        } else {
            None
        };
        proof_with! { |= Ghost(observed) }
        item
    }

    /// Borrows the held front again: the same slot, the same claim, and no new observation of the queue's state.
    ///
    /// # Safety
    ///
    /// This handle must be the sole reader of its stationary bounded queue and inherit any
    /// earlier consumer's clears. Hold that role without reentry until the borrow ends.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::needless_lifetimes,
        reason = "the checked view and custody follow the receiver borrow"
    )]
    #[verus_spec(item =>
        with Tracked(view): Tracked<&'a mut ViewSeen>
            -> observed: Ghost<BoundedFrontRead<*mut u8>>
        requires
            old(self).held_front() matches Some(front) && {
                &&& front.at_core(&*old(self).arc(), old(self).carried_reader().unwrap().physical())
                &&& front.visible(old(view)@)
                &&& front.repeats(&old(self).arc().compact_bounded_protocol(), old(self).carried_reader().unwrap().physical())
            },
            old(self).accessible_at(old(view)@),
            old(self).role_bound(),
            old(self).carried_spsc_active().is_none(),
            old(self).carried_mp_active().is_none(),
            !old(self).arc().without_bounded_protocol(),
            old(self).arc().compact_bounded_protocol().matches_core(&*old(self).arc()),
            old(self).arc().initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
            old(self).carried_reader() matches Some(lease) && lease.held_idle_valid()
                && lease.physical().id() == old(self).arc().compact_bounded_protocol().reader_id()
                && lease.parking_receipt().is_some()
                && lease.parking_id() == PointerSlot::<T>::parking_id(old(self).arc().bounded_state()),
        ensures
            final(self).arc() == old(self).arc(), final(self).carried() == old(self).carried(),
            final(self).carried_spsc_active().is_none(),
            final(self).carried_mp_active().is_none(),
            final(view)@.contains(old(view)@), final(self).accessible_at(final(view)@),
            final(self).held_front() == old(self).held_front(), final(self).role_bound(),
            ({
                let prior = old(self).carried_reader().unwrap().physical();
                observed@.at(old(self).arc().compact_bounded_protocol().window_key(), prior@.published,
                    core::ptr::null_mut::<u8>(), prior@.seen, old(view)@, final(view)@)
            }),
            ({
                let prior = old(self).carried_reader().unwrap();
                let next = final(self).carried_reader().unwrap();
                &&& final(self).carried_reader().is_some()
                &&& next.matches(prior.flag(), prior.stamp())
                &&& next.flag() == prior.flag() && next.stamp() == prior.stamp()
                &&& next.head() == prior.head()
                &&& next.parking_id() == prior.parking_id() && next.parking_receipt() == prior.parking_receipt()
                &&& next.physical().id() == prior.physical().id()
                &&& next.physical()@ == prior.physical()@
                &&& next.held_idle_valid()
            }),
            final(self).held_front() matches Some(front) && {
                let reader = final(self).carried_reader().unwrap().physical();
                &&& *item == front.item() && front.visible(final(view)@)
                &&& front.at_core(&*final(self).arc(), reader)
                &&& front.observed(observed@.slot)
                &&& front.repeats(&final(self).arc().compact_bounded_protocol(), reader)
                &&& final(self).droppable(final(view)@)
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn peek_again_bounded<'a>(&'a mut self) -> &'a T {
        proof! {
            self.expose_single_protocol();
            self.bind_arc();
            self.bind_custody();
        }
        proof_decl! {
            let tracked role = self.custody.borrow().tracked_borrow();
            let tracked lease = self.reader.borrow_mut().tracked_take();
            let ghost flag = self.arc().role_fields().consumer_flag();
            let ghost prior = lease;
            let ghost parking = lease.parking_id();
            let ghost before = view@;
            let tracked (Ghost(head), mut reader, idle) = lease.into_held(flag.id(), role.stamp());
            let tracked front = self.front.borrow().tracked_borrow();
            let ghost observed;
        }
        // SAFETY: This handle owns the only cursor of its original bounded chunk.
        let slot = unsafe {
            proof_with! { Tracked(role), Tracked(&mut reader), Tracked(&mut *view), Tracked(front) => Ghost(observed) }
            self.core.repeat_compact_front()
        };
        proof! {
            ThreadView::contains_trans(view@, before, role.required_view());
            ThreadView::contains_trans(view@, before, prior.physical()@.seen);
            let tracked next = ReaderLease::bind(head, flag.id(), role.stamp(), parking, reader).with_held_idle(idle);
            *self.reader.borrow_mut() = Some(next);
            self.bind_custody();
            assert(self.accessible_at(view@));
            compact_held_ready::<T>(&*self.arc(), self.front@.unwrap(), next.physical(), view@);
            assert(self.held_facts(view@));
            self.held_releasable_is(view@);
        }
        proof_decl! {
            let tracked front = self.front.borrow().tracked_borrow();
            let tracked reader = self.reader.borrow().tracked_borrow().borrow_physical(flag.id(), role.stamp());
        }
        // SAFETY: The sole receiver kept the view after prior clears and
        // acquired the publication. Its loan prevents reuse during the borrow.
        let item = unsafe {
            proof_with! { Tracked(front), Tracked(reader), Tracked(&*view) }
            slot.unwrap().peek_retained()
        };
        proof_with! { |= Ghost(observed) }
        item
    }
}
