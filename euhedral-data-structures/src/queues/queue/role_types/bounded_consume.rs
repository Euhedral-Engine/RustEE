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
            old(self).role_bound(), old(self).accessible_at(old(view)@),
            credit.is_some() == old(self).held_front().is_some(),
            old(self).carried_reader() matches Some(lease) && S::matches_reader(&*old(self).arc(), lease.physical())
                && if let Some(front) = old(self).held_front() {
                    &&& lease.held_idle_valid() &&& lease.matches(
                        old(self).arc().role_fields().consumer_flag().id(), old(self).carried().unwrap().stamp())
                    &&& S::held_ready(&*old(self).arc(), front, lease.physical(), old(view)@)
                } else {
                    lease.ready_to_return() && lease.at_published_head()
                },
            old(self).arc().initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
        ensures
            final(self).arc() == old(self).arc(), final(self).carried() == old(self).carried(),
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
}
