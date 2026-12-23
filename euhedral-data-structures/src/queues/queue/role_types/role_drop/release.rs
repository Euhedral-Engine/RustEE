// verus: proven
//! Release of the actual handle's linear claim.

use super::super::{Consumer, Producer, Role, SlotStorage};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::consumer_claim::FlagReleased;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::{atomic_weak::StoreData, thread_view::ViewSeen};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;

#[verus_verify]
impl<T, P: Role, S: SlotStorage<T>> Producer<T, P, S> {
    #[inline]
    #[allow(clippy::unused_unit, reason = "Verus returns an erased atomic receipt")]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen> -> released: (Ghost<StoreData>, Tracked<FlagReleased>)
        requires
            old(self).release_bound(),
            old(self).can_use(old(view)@),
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
    #[inline]
    #[allow(clippy::unused_unit, reason = "Verus returns an erased atomic receipt")]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen> -> released: (Ghost<StoreData>, Tracked<FlagReleased>)
        requires
            old(self).can_release(old(view)@),
        ensures
            final(self).arc() == old(self).arc(),
            final(self).carried().is_none(),
            final(self).carried_reader().is_none(),
            released.0@.order == Ordering::Release,
            released.0@.timestamp > old(self).carried().unwrap().stamp(),
            released.0@.message_view == final(view)@,
            released.1@.flag() == old(self).arc().role_fields().consumer_flag().id(),
            released.1@.store() == released.0@,
            final(view)@.contains(old(view)@),
        opens_invariants [old(self).arc().role_fields().consumer_flag().namespace()]
        no_unwind
    )]
    pub(super) fn release_claim(&mut self) {
        let flag = self.core.role_flags().consumer();
        proof! {
            self.bind_arc();
            self.bind_custody();
            self.can_release_at(view@);
        }
        proof_decl! {
            let tracked right = self.custody.borrow_mut().tracked_take();
            let tracked reader = if self.reader@.is_some() {
                Some(self.reader.borrow_mut().tracked_take())
            } else {
                None
            };
            let ghost released;
            let tracked receipt;
        }
        {
            proof_with! { Tracked(right), Tracked(view), Tracked(reader), Tracked(None) => (Ghost(released), Tracked(receipt)) }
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
