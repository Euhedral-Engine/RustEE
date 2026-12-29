// verus: proven
//! Release of the actual handle's linear claim.

use super::super::{Consumer, Producer, Role, SlotStorage};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::sealed::Sealed;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_claim::{Checkout, FlagReleased};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderLease;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::{
    atomic_weak::StoreData,
    thread_view::{ThreadView, ViewSeen},
};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;

#[verus_verify]
impl<T, P: Role, S: SlotStorage<T>> Producer<T, P, S> {
    #[inline]
    #[allow(clippy::unused_unit, reason = "Verus returns an erased atomic receipt")]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen> -> released: (Ghost<StoreData>, Tracked<FlagReleased>)
        requires
            old(self).droppable(old(view)@),
        ensures
            final(self).arc() == old(self).arc(),
            final(self).carried().is_none(), final(self).carried_writer().is_none(),
            released.0@.order == Ordering::Release,
            released.0@.timestamp > old(self).carried().unwrap().stamp(),
            released.0@.message_view == final(view)@,
            released.1@.flag() == old(self).arc().role_fields().producer_flag().id(),
            released.1@.history() == old(self).arc().role_fields().producer_flag().release_history(),
            old(self).spsc_attached_at(old(view)@) ==> released.1@.writer_end() == Some(old(self).spsc_ticket()),
            released.1@.store() == released.0@,
            final(view)@.contains(old(view)@),
        opens_invariants [old(self).arc().role_fields().producer_flag().namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn release_claim(&mut self) {
        let flag = self.core.role_flags().producer();
        proof! {
            self.bind_arc();
            self.bind_custody();
            self.expose_spsc_attached(view@);
            self.bind_writer_enrollment();
            if self.spsc_attached_at(view@) {
                assert(self.arc().writer_enrolled(self.arc().spsc_writer_id()));
                assert(self.carried_writer().is_some());
            }
            self.can_use_at(view@);
        }
        proof_decl! {
            let tracked right = self.custody.borrow_mut().tracked_take();
            let tracked mut exclusive = None;
            let tracked writer = if self.writer@.is_some() {
                Some(self.writer.borrow_mut().tracked_take())
            } else {
                None
            };
            let ghost released;
            let tracked receipt;
        }
        {
            proof_with! { Tracked(right), Tracked(view), Tracked(None), Tracked(writer), Tracked(&mut exclusive) => (Ghost(released), Tracked(receipt)) }
            flag.release()
        }
        proof! {
            self.bind_arc();
            self.bind_custody();
        }
        proof_with! { |= (Ghost(released), Tracked(receipt)) }
        ()
    }
}

#[verus_verify]
impl<T, C: Role, S: SlotStorage<T>> Consumer<T, C, S> {
    /// Releases the claim of the handle. A held front is handed back first: the reader is parked
    /// with the front, so the next holder of the role takes the same front again. The steps
    /// are ghost; they spend credits created here and add no instruction.
    #[inline]
    #[allow(clippy::unused_unit, reason = "Verus returns an erased atomic receipt")]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(exclusive): Tracked<&mut Option<Checkout>>
            -> released: (Ghost<StoreData>, Tracked<FlagReleased>)
        requires
            old(self).droppable(old(view)@),
            *old(exclusive) matches Some(pass) ==> old(self).checkout_matches(pass)
                && pass@.is_none(),
        ensures
            final(exclusive).is_some() == old(exclusive).is_some(),
            *final(exclusive) matches Some(pass) ==> old(self).checkout_matches(pass)
                && pass@ == Some((released.0@.timestamp, final(view)@)),
            final(self).arc() == old(self).arc(),
            final(self).carried().is_none(),
            final(self).carried_reader().is_none(),
            final(self).held_front().is_none(),
            final(self).carried_spsc_active().is_none(),
            final(self).carried_mp_active().is_none(),
            released.0@.order == Ordering::Release,
            released.0@.timestamp > old(self).carried().unwrap().stamp(),
            released.0@.message_view == final(view)@,
            released.1@.flag() == old(self).arc().role_fields().consumer_flag().id(),
            released.1@.store() == released.0@,
            released.1@.stamp() == released.0@.timestamp,
            released.1@.history() == old(self).arc().role_fields().consumer_flag().release_history(),
            old(self).matches_release(&released.1@),
            old(self).held_front().is_none() ==>
                released.1@.parked() == ReaderLease::returned_mark(old(self).carried_reader()),
            old(self).held_front().is_some() ==> (released.1@.parked() matches Some(mark) && {
                let prior = old(self).carried_reader().unwrap().physical();
                &&& mark.stamp == old(self).carried().unwrap().stamp()
                &&& mark.flag == old(self).arc().role_fields().consumer_flag().id()
                &&& mark.reader == prior.id() &&& mark.ticket == prior@.published
                &&& prior@.claim == Some(mark.claim)
            }),
            old(self).spsc_attached_at(old(view)@) ==>
                released.1@.spsc_progress() == Some((
                    old(self).spsc_ticket(),
                    old(self).spsc_held_peek(),
                    old(self).spsc_front_ready(),
                )),
            final(view)@.contains(old(view)@),
        opens_invariants any
        no_unwind
    )]
    pub(in crate::queues) fn release_claim(&mut self) {
        let flag = self.core.role_flags().consumer();
        let _protocol = self.core.borrow_bounded_protocol();
        proof! {
            use_type_invariant(&*self);
            self.bind_arc();
            self.bind_custody();
            self.can_release_at(view@);
            self.held_releasable_is(view@);
            self.spsc_releasable_is(view@);
            self.mp_releasable_is(view@);
            self.expose_spsc_attached(view@);
            self.expose_mp_attached(view@);
            assert(self.accessible_at(view@) && self.role_bound());
            ThreadView::contains_refl(view@);
            if self.front@.is_some() {
                assert(self.held_facts(view@));
                self.carried_reader().unwrap().held_parkable_is(
                    self.arc().role_fields().consumer_flag().id(), self.carried().unwrap().stamp(),
                    S::parking_id(self.arc().bounded_state()));
            }
        }
        proof_decl! {
            let tracked view_credit = create_open_invariant_credit();
            let tracked store_credit = create_open_invariant_credit();
            let tracked restore_credit = create_open_invariant_credit();
            let ghost before = view@;
            let ghost flag_id = flag.id();
            let tracked right = self.custody.borrow_mut().tracked_take();
            let tracked reader = if self.front@.is_some() {
                let tracked lease = self.reader.borrow_mut().tracked_take();
                let tracked front = self.front.borrow_mut().tracked_take();
                let ghost prior = lease;
                let tracked (parked, received) = <S as Sealed>::park_held(
                    _protocol.get().tracked_borrow(), view_credit, store_credit, restore_credit,
                    flag_id, right.stamp(), lease, front, *view);
                parked.parked_ready_is(flag_id, right.stamp());
                parked.same_lease_is(&prior);
                *view = received;
                Some(parked)
            } else if self.spsc_active@.is_some() {
                let tracked lease = self.reader.borrow_mut().tracked_take();
                let tracked active = self.spsc_active.borrow_mut().tracked_take();
                let ghost parking_id = lease.parking_id();
                let tracked (Ghost(head), mut physical, receipt) =
                    lease.into_spsc(flag_id, right.stamp());
                (&*self.core).park_spsc_consumer(
                    active, &mut physical, view, restore_credit, view_credit, store_credit,
                );
                let tracked parked = ReaderLease::from_spsc(
                    head, flag_id, right.stamp(), parking_id, physical, receipt,
                );
                Some(parked)
            } else if self.mp_active@.is_some() {
                let tracked lease = self.reader.borrow_mut().tracked_take();
                let tracked active = self.mp_active.borrow_mut().tracked_take();
                let ghost parking_id = lease.parking_id();
                let tracked (Ghost(head), mut physical, receipt) =
                    lease.into_spsc(flag_id, right.stamp());
                (&*self.core).park_mp_active(
                    active, &mut physical, view, restore_credit, view_credit,
                );
                let tracked parked = ReaderLease::from_spsc(
                    head, flag_id, right.stamp(), parking_id, physical, receipt,
                );
                Some(parked)
            } else if self.reader@.is_some() {
                Some(self.reader.borrow_mut().tracked_take())
            } else {
                None
            };
            let ghost mid = view@;
            let ghost released;
            let tracked receipt;
        }
        proof! {
            ThreadView::contains_trans(mid, before, right.required_view());
            ThreadView::contains_refl(mid);
        }
        {
            proof_with! { Tracked(right), Tracked(view), Tracked(reader), Tracked(None), Tracked(exclusive) => (Ghost(released), Tracked(receipt)) }
            flag.release()
        }
        proof! {
            ThreadView::contains_trans(view@, mid, before);
            receipt.bind_stamp();
            self.bind_arc();
            self.bind_custody();
        }
        proof_with! { |= (Ghost(released), Tracked(receipt)) }
        ()
    }

    /// Crate-visible alias of `release_claim` exposing only public contract predicates so
    /// crate-root proof clients can verify `Drop::drop` handoff through `Queue::try_consumer`.
    #[inline]
    #[allow(
        dead_code,
        clippy::unused_unit,
        reason = "verified crate-root proof client exercises Drop::drop handoff"
    )]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(exclusive): Tracked<&mut Option<Checkout>>
            -> released: Tracked<FlagReleased>
        requires
            old(self).droppable(old(view)@),
            *old(exclusive) matches Some(pass) ==> old(self).checkout_matches(pass)
                && pass@.is_none(),
        ensures
            final(exclusive).is_some() == old(exclusive).is_some(),
            *final(exclusive) matches Some(pass) ==> old(self).checkout_matches(pass)
                && pass@ == Some((released@.stamp(), final(view)@)),
            old(self).matches_release(&released@),
            old(self).spsc_attached_at(old(view)@) ==>
                released@.spsc_progress() == Some((
                    old(self).spsc_ticket(),
                    old(self).spsc_held_peek(),
                    old(self).spsc_front_ready(),
                )),
            final(view)@.contains(old(view)@),
        opens_invariants any
        no_unwind
    )]
    pub(crate) fn release_handoff(&mut self) {
        proof_decl! {
            let ghost _store;
            let tracked receipt;
        }
        {
            proof_with! { Tracked(view), Tracked(exclusive) => (Ghost(_store), Tracked(receipt)) }
            self.release_claim();
        }
        proof_with! { |= Tracked(receipt) }
        ()
    }
}
