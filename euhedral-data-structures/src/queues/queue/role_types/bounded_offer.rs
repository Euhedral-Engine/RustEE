// verus: proven
//! Bounded SPSC publication through the current public producer handle.

use super::{Producer, Single, SlotStorage};
use crate::queues::chunk::bounded_offer::BoundedOffer;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::bounded_offer::{
    BoundedPublication, BoundedWrite, bounded_offer_finished,
};
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::activation::BoundedActors;
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::bounded_admission::{BoundedAdmission, bounded_offer_ready};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;

#[verus_verify]
impl<T, S: SlotStorage<T>> Producer<T, Single, S> {
    /// Publishes under the current bounded writer's credit or returns the item.
    ///
    /// # Safety
    /// This handle owns the original stationary bounded SPSC producer activation.
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "checked callers carry the erased writer permission"
    )]
    #[verus_spec(result =>
        with Tracked(actors): Tracked<BoundedActors<T, S>>, Tracked(view): Tracked<&mut ViewSeen>
            -> progress: (Tracked<BoundedActors<T, S>>, Ghost<(BoundedAdmission, Option<BoundedWrite<<S as BoundedPublication<T>>::Publication>>)>)
        requires
            old(self).carried() matches Some(role) && bounded_offer_ready(&*old(self).arc(), actors, role, old(view)@),
        ensures
            final(self).arc() == old(self).arc(), final(self).carried() == old(self).carried(),
            bounded_offer_finished(&*final(self).arc(), actors, progress.0@, item, result,
                progress.1@.0, progress.1@.1, old(view)@, final(view)@),
            final(view)@.contains(old(view)@),
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn offer_bounded_checked(&mut self, item: T) -> Result<(), T>
    where
        S: BoundedOffer<T>,
    {
        proof! {
            self.bind_arc();
            self.bind_custody();
        }
        proof_decl! { let tracked role = self.custody.borrow_mut().tracked_take(); }
        // SAFETY: The actual handle holds the matching producer role and original activation.
        let (result, _actors, _role, _receipt) = verus_exec_expr! {
            unsafe { S::install_bounded(&*self.core, item, Tracked(actors), Tracked(role), Tracked(view)) }
        };
        proof_decl! {
            let tracked actors = _actors.get();
            let tracked role = _role.get();
            *self.custody.borrow_mut() = Some(role);
            self.bind_custody();
            let ghost receipt = _receipt@;
        }
        proof_with! { |= (Tracked(actors), Ghost(receipt)) }
        result
    }
}
