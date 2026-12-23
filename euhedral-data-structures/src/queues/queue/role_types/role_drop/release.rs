// verus: proven
//! Release of the actual handle's linear claim.

use super::super::{Consumer, Producer, Role, SlotStorage};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::sealed::Sealed;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_claim::FlagReleased;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::{
    atomic_weak::StoreData,
    thread_view::{ThreadView, ViewSeen},
};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::invariant::{OpenInvariantCredit, create_open_invariant_credit};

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
            released.1@.store() == released.0@,
            final(view)@.contains(old(view)@),
        opens_invariants [old(self).arc().role_fields().producer_flag().namespace()]
        no_unwind
    )]
    pub(super) fn release_claim(&mut self) {
        let flag = self.core.role_flags().producer();
        proof! {
            self.bind_arc();
            self.bind_custody();
            self.can_use_at(view@);
        }
        proof_decl! {
            let tracked right = self.custody.borrow_mut().tracked_take();
            let tracked writer = if self.writer@.is_some() {
                Some(self.writer.borrow_mut().tracked_take())
            } else {
                None
            };
            let ghost released;
            let tracked receipt;
        }
        {
            proof_with! { Tracked(right), Tracked(view), Tracked(None), Tracked(writer) => (Ghost(released), Tracked(receipt)) }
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
        with Tracked(view): Tracked<&mut ViewSeen> -> released: (Ghost<StoreData>, Tracked<FlagReleased>)
        requires
            old(self).droppable(old(view)@),
        ensures
            final(self).arc() == old(self).arc(),
            final(self).carried().is_none(),
            final(self).carried_reader().is_none(),
            final(self).held_front().is_none(),
            released.0@.order == Ordering::Release,
            released.0@.timestamp > old(self).carried().unwrap().stamp(),
            released.0@.message_view == final(view)@,
            released.1@.flag() == old(self).arc().role_fields().consumer_flag().id(),
            released.1@.store() == released.0@,
            final(view)@.contains(old(view)@),
        opens_invariants any
        no_unwind
    )]
    pub(super) fn release_claim(&mut self) {
        let flag = self.core.role_flags().consumer();
        let protocol = self.core.borrow_bounded_protocol();
        let view_credit = verus_exec_expr! {{ let tracked credit: OpenInvariantCredit = create_open_invariant_credit(); Tracked::<OpenInvariantCredit>(credit) }};
        let store_credit = verus_exec_expr! {{ let tracked credit: OpenInvariantCredit = create_open_invariant_credit(); Tracked::<OpenInvariantCredit>(credit) }};
        let restore_credit = verus_exec_expr! {{ let tracked credit: OpenInvariantCredit = create_open_invariant_credit(); Tracked::<OpenInvariantCredit>(credit) }};
        proof! {
            self.bind_arc();
            self.bind_custody();
            self.can_release_at(view@);
            self.held_releasable_is(view@);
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
            let ghost before = view@;
            let ghost flag_id = flag.id();
            let tracked right = self.custody.borrow_mut().tracked_take();
            let tracked reader = if self.front@.is_some() {
                let tracked lease = self.reader.borrow_mut().tracked_take();
                let tracked front = self.front.borrow_mut().tracked_take();
                let ghost prior = lease;
                let tracked (parked, received) = <S as Sealed>::park_held(
                    protocol.get().tracked_borrow(), view_credit.get(), store_credit.get(), restore_credit.get(),
                    flag_id, right.stamp(), lease, front, *view);
                parked.parked_ready_is(flag_id, right.stamp());
                parked.same_lease_is(&prior);
                *view = received;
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
        }
        {
            proof_with! { Tracked(right), Tracked(view), Tracked(reader), Tracked(None) => (Ghost(released), Tracked(receipt)) }
            flag.release()
        }
        proof! {
            ThreadView::contains_trans(view@, mid, before);
            self.bind_arc();
            self.bind_custody();
        }
        proof_with! { |= (Ghost(released), Tracked(receipt)) }
        ()
    }
}
