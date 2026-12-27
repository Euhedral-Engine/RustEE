// verus: proven
//! Carries the current consumer handle's reader through one bounded poll.

use super::{Consumer, Single, SlotStorage};
use crate::queues::chunk::bounded_consume::BoundedConsume;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::bounded_consume::bounded_poll_completed;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderLease;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;

#[verus_verify]
impl<T, S: SlotStorage<T>> Consumer<T, Single, S> {
    /// Polls the native bounded front while holding the matching reader.
    ///
    /// # Safety
    ///
    /// The handle carries the consumer role of an attached stationary bounded SPSC queue.
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "checked callers provide the erased bounded reader evidence"
    )]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(credit): Tracked<Option<OpenInvariantCredit>>
            -> events: Tracked<S::Evidence>
        requires
            old(self).role_bound(), old(self).carried_spsc_active().is_none(),
            old(self).carried_mp_active().is_none(), old(self).accessible_at(old(view)@),
            credit.is_some() == old(self).held_front().is_some(),
            old(self).carried_reader() matches Some(lease) && S::matches_reader(&*old(self).arc(), lease.physical())
                && if let Some(front) = old(self).held_front() {
                    &&& lease.held_idle_valid() &&& lease.matches(
                        old(self).arc().role_fields().consumer_flag().id(), old(self).carried().unwrap().stamp())
                    &&& S::held_ready(&*old(self).arc(), front, lease.physical(), old(view)@)
                } else {
                    lease.ready_to_return() && lease.at_published_head() && !lease.physical()@.republished && !lease.physical()@.front_parked
                },
            old(self).arc().initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
        ensures
            final(self).arc() == old(self).arc(), final(self).carried() == old(self).carried(),
            final(self).carried_spsc_active().is_none(),
            final(self).carried_mp_active().is_none(),
            final(self).release_bound(), final(self).accessible_at(final(view)@),
            final(self).droppable(final(view)@),
            final(view)@.contains(old(view)@),
            old(self).held_front() matches Some(front) ==> result == S::held_item(front),
            final(self).carried_reader() matches Some(lease) && {
                let prior = old(self).carried_reader().unwrap();
                &&& lease.head() == prior.head() &&& lease.stamp() == prior.stamp()
                &&& lease.physical().id() == prior.physical().id()
                &&& lease.parking_receipt() == prior.parking_receipt()
                &&& S::matches_reader(&*final(self).arc(), lease.physical())
                &&& bounded_poll_completed(&*final(self).arc(), prior.physical()@.unclaimed(), lease.physical()@,
                    result, events@, old(view)@, final(view)@)
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn poll_bounded_checked(&mut self) -> Option<T>
    where
        S: BoundedConsume<T>,
    {
        proof! {
            self.expose_single_protocol();
            self.bind_arc();
            self.bind_custody();
        }
        proof_decl! {
            let tracked role = self.custody.borrow().tracked_borrow();
            let tracked lease = self.reader.borrow_mut().tracked_take();
            let ghost flag = self.arc().role_fields().consumer_flag();
            let ghost before = view@;
            let ghost prior = lease.physical()@;
            let ghost parking_id = lease.parking_id();
            let tracked held = if self.front@.is_some() { Some(self.front.borrow_mut().tracked_take()) } else { None };
            let tracked (Ghost(head), mut reader, idle) = if held.is_some() {
                lease.into_held(flag.id(), role.stamp())
            } else {
                lease.park(flag.id(), role.stamp())
            };
        }
        // SAFETY: This handle owns the reader of the original bounded allocation.
        let (item, _events) = verus_exec_expr! {
            unsafe { S::poll_bounded(&*self.core, Tracked(role), Tracked(&mut reader), Tracked(&mut *view), Tracked(held), Tracked(credit)) }
        };
        proof_decl! {
            ThreadView::contains_trans(view@, before, role.required_view());
            if item.is_none() {
                ThreadView::contains_trans(view@, before, prior.seen);
            } else {
                ThreadView::contains_refl(view@);
            }
            let tracked lease = ReaderLease::bind(head, flag.id(), role.stamp(), parking_id, reader);
            *self.reader.borrow_mut() = Some(lease.with_idle(idle));
            self.bind_custody();
        }
        proof_with! { |= _events }
        item
    }

    /// Takes back the front a previous holder parked: the handle a checkout returns may carry a
    /// marked receipt (`carries_ready_reader` says it matches the reader and the flag), and the
    /// lease it keeps afterwards holds that front like a peeked one. A handle with
    /// no marked receipt is left as it is.
    ///
    /// # Safety
    ///
    /// The handle carries the consumer role of an attached stationary bounded SPSC queue.
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "checked callers provide the erased bounded reader evidence"
    )]
    #[verus_spec(
        with Tracked(view): Tracked<&ViewSeen>, Tracked(credit): Tracked<OpenInvariantCredit>,
            Tracked(reissue_credit): Tracked<OpenInvariantCredit>
        requires
            old(self).role_bound(), old(self).carried_spsc_active().is_none(),
            old(self).carried_mp_active().is_none(), old(self).accessible_at(view@), old(self).held_front().is_none(),
            !old(self).arc().without_bounded_protocol(),
            old(self).carried_reader() matches Some(lease) && S::matches_reader(&*old(self).arc(), lease.physical())
                && lease.ready_to_return()
                && lease.parking_id() == S::parking_id(old(self).arc().bounded_state()),
        ensures
            final(self).arc() == old(self).arc(), final(self).carried() == old(self).carried(),
            final(self).carried_spsc_active().is_none(),
            final(self).carried_mp_active().is_none(),
            final(self).role_bound(), final(self).accessible_at(view@), final(self).droppable(view@),
            final(self).carried_reader() matches Some(next) && {
                let prior = old(self).carried_reader().unwrap();
                &&& S::matches_reader(&*final(self).arc(), next.physical())
                &&& next.matches(old(self).arc().role_fields().consumer_flag().id(), old(self).carried().unwrap().stamp())
                &&& next.head() == prior.head() &&& next.parking_id() == prior.parking_id()
                &&& next.stamp() == prior.stamp() &&& next.physical()@.seen == prior.physical()@.seen
                &&& next.physical().id() == prior.physical().id()
                &&& next.physical()@.published == prior.physical()@.published
                &&& next.physical()@.ticket == prior.physical()@.ticket
                &&& next.physical()@.claim == prior.physical()@.claim
                &&& if prior.parking_receipt() matches Some(receipt) && receipt.mark().is_some() {
                    &&& final(self).held_front() matches Some(front)
                        && S::held_ready(&*final(self).arc(), front, next.physical(), view@)
                    &&& next.held_idle_valid()
                } else {
                    &&& final(self).held_front().is_none()
                    &&& final(self).carried_reader() == old(self).carried_reader()
                }
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn resume_front_checked(&mut self)
    where
        S: BoundedConsume<T>,
    {
        proof! {
            self.expose_single_protocol();
            self.bind_arc();
            self.bind_custody();
        }
        proof_decl! {
            let tracked role = self.custody.borrow().tracked_borrow();
            let tracked lease = self.reader.borrow_mut().tracked_take();
            let ghost prior = lease;
        }
        // SAFETY: This handle owns the reader of the original bounded allocation.
        let _resumed = verus_exec_expr! {
            unsafe {
                S::resume_bounded(
                    &*self.core, Tracked(role), Tracked(lease), Tracked(view), Tracked(credit), Tracked(reissue_credit))
            }
        };
        proof_decl! {
            let tracked (lease, front) = _resumed.get();
            *self.reader.borrow_mut() = Some(lease);
            *self.front.borrow_mut() = front;
            self.bind_custody();
            assert(self.accessible_at(view@));
            self.can_release_at(view@);
            if self.front@.is_some() {
                assert(self.held_facts(view@));
                self.held_releasable_is(view@);
            }
        }
    }
}
