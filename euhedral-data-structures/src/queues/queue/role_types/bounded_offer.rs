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
use crate::queues::core::assembly::activation::{BoundedActors, BoundedHandleStart};
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::bounded_admission::{BoundedAdmission, bounded_writer_ready};
#[cfg(verus_keep_ghost)]
use crate::queues::{WriterLease, WriterState};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};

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
        with Ghost(prior): Ghost<BoundedActors<T, S>>, Tracked(start): Tracked<&BoundedHandleStart<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> progress: (Ghost<BoundedActors<T, S>>, Ghost<(BoundedAdmission, Option<BoundedWrite<<S as BoundedPublication<T>>::Publication>>)>, Ghost<ThreadView>, Tracked<Option<S::EnqueueEvidence>>)
        requires
            old(self).release_bound(), old(self).accessible_at(old(view)@),
            old(self).carried_writer() matches Some(lease)
                && lease.progress().writer() == prior.writer && lease.progress().entry() == prior.entry,
            start.words_seen == prior.words_seen, start.allocation_seen == prior.allocation_seen,
            start.checkout_seen == prior.slots_seen,
            old(self).carried() matches Some(role) && bounded_writer_ready(&*old(self).arc(), prior, role, old(view)@),
        ensures
            final(self).arc() == old(self).arc(), final(self).carried() == old(self).carried(),
            final(self).release_bound(), final(self).accessible_at(final(view)@),
            final(self).droppable(final(view)@),
            final(self).carried_writer() matches Some(lease)
                && lease.progress().writer() == progress.0@.writer && lease.progress().entry() == progress.0@.entry
                && lease.progress().startup() == old(self).carried_writer().unwrap().progress().startup(),
            bounded_offer_finished(&*final(self).arc(), prior, progress.0@, item, result,
                progress.1@.0, progress.1@.1, progress.3@, old(view)@, progress.2@),
            final(view)@.contains(progress.2@), final(view)@.contains(old(view)@),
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
        proof_decl! {
            let tracked role = self.custody.borrow_mut().tracked_take();
            let tracked lease = self.writer.borrow_mut().tracked_take();
            let ghost flag = self.arc().role_fields().producer_flag();
            let ghost original = lease.progress().required_view();
            let tracked state = lease.into_progress(flag.id(), role.stamp());
            let ghost startup = state.startup();
            let tracked (writer, entry) = state.into_parts();
            let tracked actors = BoundedActors {
                binding: Ghost(prior.binding@), key: Ghost(prior.key@),
                initial_head: prior.initial_head, reader: prior.reader, writer, entry,
                words_seen: start.words_seen, allocation_seen: start.allocation_seen,
                slots_seen: start.checkout_seen,
            };
            assert(actors == prior);
            let ghost before = view@;
        }
        // SAFETY: The actual handle holds the matching producer role and original activation.
        let (result, _actors, _role, _receipt, _enqueue) = verus_exec_expr! {
            unsafe { S::install_bounded(&*self.core, item, Tracked(actors), Tracked(role), Tracked(view)) }
        };
        proof_decl! {
            let tracked actors = _actors.get();
            let tracked role = _role.get();
            let ghost receipt = _receipt@;
            let ghost after = actors;
            let ghost published_view = view@;
            let tracked state = WriterState::new(actors.writer, actors.entry, startup);
            broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
            ThreadView::join_contains(prior.writer@.seen, startup);
            ThreadView::contains_trans(before, original, startup);
            ThreadView::contains_trans(published_view, before, startup);
            if result.is_err() {
                ThreadView::contains_trans(published_view, before, prior.writer@.seen);
            }
            let tracked covered = view.weaken(after.writer@.seen).join(view.weaken(startup));
            *view = view.join(covered);
            ThreadView::contains_trans(view@, published_view, before);
            ThreadView::contains_trans(view@, before, role.required_view());
            let tracked writer = WriterLease::bind(flag.id(), role.stamp(), state);
            *self.writer.borrow_mut() = Some(writer);
            *self.custody.borrow_mut() = Some(role);
            self.bind_custody();
        }
        proof_with! { |= (Ghost(after), Ghost(receipt), Ghost(published_view), _enqueue) }
        result
    }
}
