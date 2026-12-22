// verus: proven
//! Release of the actual handle's linear claim.

use super::super::{Consumer, Producer, Role, SlotStorage};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderLease;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::{atomic_weak::StoreData, thread_view::ViewSeen};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;

#[verus_verify]
impl<T, P: Role, S: SlotStorage<T>> Producer<T, P, S> {
    #[inline]
    #[allow(clippy::unused_unit, reason = "Verus returns an erased atomic receipt")]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen> -> released: Ghost<StoreData>
        requires
            old(self).carried() matches Some(right) && right.matches(&old(self).arc().role_fields().producer_flag()),
            old(self).can_use(old(view)@),
        ensures
            final(self).arc() == old(self).arc(),
            final(self).carried().is_none(),
            released@.order == Ordering::Release,
            released@.timestamp > old(self).carried().unwrap().stamp(),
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
            let ghost released;
        }
        {
            proof_with! { Tracked(right), Tracked(view), Tracked(None) => Ghost(released) }
            flag.release()
        }
        proof! {
            self.bind_arc();
            self.bind_custody();
        }
        proof_with! { |= Ghost(released) }
        ()
    }
}

#[verus_verify]
impl<T, C: Role, S: SlotStorage<T>> Consumer<T, C, S> {
    #[inline]
    #[allow(clippy::unused_unit, reason = "Verus returns an erased atomic receipt")]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen> -> released: Ghost<StoreData>
        requires
            old(self).carried() matches Some(right) && right.matches(&old(self).arc().role_fields().consumer_flag()),
            old(self).can_use(old(view)@),
            old(self).carried().unwrap().reader_id() == ReaderLease::reader_id(old(self).carried_reader()),
            old(self).carried_reader() matches Some(reader) ==> {
                &&& reader.matches(old(self).arc().role_fields().consumer_flag().id(), old(self).carried().unwrap().stamp())
                &&& reader.unclaimed()
            },
        ensures
            final(self).arc() == old(self).arc(),
            final(self).carried().is_none(),
            final(self).carried_reader().is_none(),
            released@.order == Ordering::Release,
            released@.timestamp > old(self).carried().unwrap().stamp(),
            final(view)@.contains(old(view)@),
        opens_invariants [old(self).arc().role_fields().consumer_flag().namespace()]
        no_unwind
    )]
    pub(super) fn release_claim(&mut self) {
        let flag = self.core.role_flags().consumer();
        proof! {
            self.bind_arc();
            self.bind_custody();
            self.can_use_at(view@);
        }
        proof_decl! {
            let tracked right = self.custody.borrow_mut().tracked_take();
            let tracked reader = if self.reader@.is_some() {
                Some(self.reader.borrow_mut().tracked_take())
            } else {
                None
            };
            let ghost released;
        }
        {
            proof_with! { Tracked(right), Tracked(view), Tracked(reader) => Ghost(released) }
            flag.release()
        }
        proof! {
            self.bind_arc();
            self.bind_custody();
        }
        proof_with! { |= Ghost(released) }
        ()
    }
}
