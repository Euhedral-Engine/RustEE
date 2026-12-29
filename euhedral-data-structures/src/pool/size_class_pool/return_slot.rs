// verus: proven
//! One physical slot return funded by a preissued call.

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::ReturnRights;
use super::SizeClassPool;
#[cfg(verus_keep_ghost)]
use super::construction::startup_bitmap_namespace;
#[cfg(verus_keep_ghost)]
use super::value_slots::{LinkOwner, PublishedValue, SlotActors, SlotReturn};
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::ActorPhase;

#[verus_verify]
impl<const CLASSES: usize> SizeClassPool<CLASSES> {
    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the receipt and remaining rights"
    )]
    #[verus_spec(
        with Ghost(base): Ghost<int>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(item): Tracked<(PublishedValue, LinkOwner, SlotActors)>,
            Tracked(rights): Tracked<ReturnRights>
            -> out: Tracked<(SlotReturn, ReturnRights)>
        requires
            self.slots.well_formed(startup_bitmap_namespace(base)),
            self.slots.published(idx, item.0), old(view)@.contains(item.0.view),
            self.slots.owns_link(idx, item.1, old(view)@),
            item.2.matches(self.slots.slot_actor_id(), ActorPhase::Returning(idx)),
            rights.valid_for(self.credit_id()), rights.next_id() < rights.end_id(),
        ensures
            out@.1.spent_next(rights),
            out@.0.receipt.instance_id() == self.credit_id(),
            out@.0.receipt.element().0 == rights.next_id(),
            out@.0.receipt.element().2.returned_slot == Some(idx as nat),
            out@.0.publication.instance_id() == self.credit_id(),
            out@.0.publication.element().0 == idx,
            out@.0.publication.element().1.1.contains(old(view)@),
            final(view)@.contains(old(view)@),
            self.credit_seen(final(view)@, out@.0.receipt.element().1),
        no_unwind
    )]
    pub(super) fn return_next_slot(&self, idx: u32) {
        proof_decl! {
            self.project_credit_id();
            let tracked (value, link, actors) = item;
            let tracked lease = self.slots.lease_for_return(idx, value, view@);
            let tracked (call, remaining) = rights.take_next();
            let tracked returned;
        }
        proof_with! {
            Tracked(view), Ghost(startup_bitmap_namespace(base)), Tracked(lease),
            Tracked(link), Tracked(actors), Tracked(call) => Tracked(returned)
        }
        self.slots.release(idx);
        proof_decl! { self.project_credit_seen(view@, returned.receipt.element().1); }
        proof_with! { |= Tracked((returned, remaining)) }
        ()
    }
}
