// verus: proven
//! First bounded publication with the public producer's original rights.

use super::{Producer, Single, SlotStorage};
use crate::queues::chunk::bounded_offer::BoundedOffer;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::bounded_offer::{
    FirstBoundedWrite, first_offer_committed, first_offer_ready,
};
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::activation::BoundedActors;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

verus! {
broadcast use group_thread_view_axioms;
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Producer<T, Single, S> {
    /// Publishes the first item using the original bounded activation and producer.
    ///
    /// # Safety
    /// The producer must still own the original bounded activation before its first publication.
    #[inline(always)]
    #[allow(
        dead_code,
        clippy::unused_unit,
        reason = "the checked first offer carries erased progress"
    )]
    #[verus_spec(
        with Tracked(actors): Tracked<BoundedActors<T, S>>, Tracked(view): Tracked<&mut ViewSeen>
            -> out: (Tracked<BoundedActors<T, S>>, Ghost<FirstBoundedWrite<<S as crate::queues::chunk::bounded_offer::BoundedPublication<T>>::Publication>>)
        requires
            old(self).carried() matches Some(role) && role.matches(&old(self).arc().role_fields().producer_flag())
                && old(view)@.contains(role.required_view()),
            old(self).arc().starts_with_bounded_actors(actors.key@.capacity as u64, actors),
        ensures
            final(self).arc() == old(self).arc(), final(self).carried() == old(self).carried(),
            first_offer_committed(&*final(self).arc(), actors, out.0@, item, out.1@,
                old(view)@.join(actors.words_seen@).join(actors.allocation_seen@).join(actors.slots_seen@),
                final(view)@),
            final(view)@.contains(old(view)@),
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn offer_first_bounded(&mut self, item: T)
    where
        S: BoundedOffer<T>,
    {
        proof! {
            self.bind_arc();
            self.bind_custody();
        }
        proof_decl! {
            let tracked role = self.custody.borrow_mut().tracked_take();
            *view = view.join(actors.words_seen).join(actors.allocation_seen).join(actors.slots_seen);
            assert(first_offer_ready(&*self.arc(), actors, role, view@));
        }
        // SAFETY: The producer holds this queue's original activation and matching role.
        let _finished = verus_exec_expr! {
            unsafe { S::install_first(&*self.core, item, Tracked(actors), Tracked(role), Tracked(view)) }
        };
        proof_decl! {
            let tracked actors = _finished.0.get();
            let tracked role = _finished.1.get();
            *self.custody.borrow_mut() = Some(role);
            self.bind_custody();
            let ghost receipt = _finished.2@;
        }
        proof_with! { |= (Tracked(actors), Ghost(receipt)) }
        ()
    }
}
