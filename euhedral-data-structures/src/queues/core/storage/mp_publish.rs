// verus: proven
//! Publish into the allocation retained by the successful multi-producer reservation.

use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::core::Core;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::returned::{
    Pending, Published, delivered, occurrence, publication, ready,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::TailReservation;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::shared::{
    Batch, Grant, Sample, Shared, Window,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::tickets::TicketInstance;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {
broadcast use group_thread_view_axioms;

impl<T, S: SlotStorage<T>> Core<T, S> {
    pub(in crate::queues) open spec fn publication_window(
        &self, window: Window<T, S>, shared: &Shared<T, S>, instance: TicketInstance,
    ) -> bool {
        &&& window.active() && window.instance == instance
        &&& (shared.constant() == window.context(None)
            || (window.cursor_only && exists |id| shared.constant() == #[trigger] window.context(Some(id))))
        &&& self.tail_counter().loc() == window.words.tail()
        &&& self.tail_chunk_loc() == window.chunk.loc() && self.epoch_counter().loc() == window.words.epoch()
        &&& window.key.slots() == self.ring_layout().slots()
        &&& exists |shift: nat| shift <= 30 && self.ring_layout().slots() == #[trigger] pow2(shift)
        &&& S::accepts(window.key, window.owner@.chunk_value().slot_values())
    }

    /// Connect the actual winner and offset to the complete native ticket, before masking.
    pub(in crate::queues) proof fn prepare_publication(
        &self, window: Window<T, S>, shared: &Shared<T, S>, tracked instance: TicketInstance,
        winner: TailReservation, tracked grant: Grant<T, S>, position: i64, offset: int,
        granted: ThreadView, seen: ThreadView,
    ) -> (tracked request: Pending<S, Chunk<T, S>>)
        requires
            self.publication_window(window, shared, instance),
            window.owner@.binds(window.pointer), winner.interval().0 == window.words.tail(),
            window.granted(winner, grant.0.right().position, grant, granted),
            0 <= offset, winner.interval().2 + 2 * offset == 2 * grant.0.right().position < winner.interval().3,
            represents(position, 2 * grant.0.right().position),
            seen.contains(granted), seen.contains(window.owner@.initialized_at()), seen.contains(window.key.initial),
        ensures
            self.publishing(shared, request, window.pointer, position, seen),
            request.winner == winner, request.generation == window.generation,
            request.offset == offset, request.grant == grant,
            request.instance == instance, request.key == window.key, request.id == window.id,
    {
        let p = grant.0.right().position;
        self.index_in_ring(position, p);
        Pending { instance, key: window.key, id: window.id, generation: window.generation, winner, grant, offset }
    }

    pub(in crate::queues) open spec fn publishing(
        &self, shared: &Shared<T, S>, pending: Pending<S, Chunk<T, S>>,
        chunk: *mut Chunk<T, S>, position: i64, seen: ThreadView,
    ) -> bool {
        &&& self.tail_counter().loc() == pending.winner.interval().0
        &&& represents(position, 2 * pending.grant.0.right().position)
        &&& ready::<T, S, Chunk<T, S>>(shared, pending, self, chunk, position, seen)
    }
}
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// # Safety
    /// The caller owns this slot in the original allocation until the Release.
    #[inline(always)]
    #[allow(
        clippy::unused_unit,
        reason = "the receipt erases from the native write"
    )]
    #[verus_spec(
        with Tracked(shared): Tracked<&Shared<T, S>>, Tracked(request): Tracked<Pending<S, Chunk<T, S>>>,
            Tracked(seen): Tracked<&mut ViewSeen> -> event: Tracked<Published<S, Chunk<T, S>>>
        requires self.publishing(shared, request, chunk, position, old(seen)@),
        ensures delivered(event@, request, item, old(seen)@, final(seen)@), final(seen)@.contains(old(seen)@),
    )]
    pub(in crate::queues) unsafe fn mp_publish(
        &self,
        chunk: *mut Chunk<T, S>,
        position: i64,
        item: T,
    ) {
        // SAFETY: The original allocation backs the claimed slot through publication.
        let _event = verus_exec_expr! { unsafe {
            S::publish_reserved(self, chunk, position, item, Tracked(shared), Tracked(request), Tracked(seen))
        } };
        proof_with! { |= _event }
        ()
    }

    /// # Safety
    /// A successful single reservation grants the vacant slot of this ticket.
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&Shared<T, S>>, Tracked(instance): Tracked<TicketInstance>,
            Tracked(batch): Tracked<Batch<T, S>>, Tracked(seen): Tracked<&mut ViewSeen>,
            Ghost(window): Ghost<Window<T, S>>, Ghost(sample): Ghost<Sample>
            -> event: Tracked<Published<S, Chunk<T, S>>>
        requires
            self.publication_window(window, shared, instance),
            window.tail_read(sample.0), window.issued(sample, batch, 2, old(seen)@),
            chunk == window.pointer, tail == sample.0.1@.0.observation().ticket,
            old(seen)@.contains(window.key.initial),
        ensures
            result == Ok(()), final(seen)@.contains(old(seen)@),
            ({
                let p = sample.0.1@.1 / 2;
                let grant = batch.1[p];
                &&& occurrence(event@, batch.0, window.generation, 0, p, grant.0.right().mark.id(), item)
                &&& delivered(event@, Pending {
                    instance, key: window.key, id: window.id, generation: window.generation,
                    winner: batch.0, grant, offset: 0,
                }, item, old(seen)@, final(seen)@)
            }),
    )]
    pub(in crate::queues) unsafe fn mp_publish_offer(
        &self,
        chunk: *mut Chunk<T, S>,
        tail: i64,
        item: T,
    ) -> Result<(), T> {
        proof_decl! {
            let ghost before = seen@;
            let ghost p = sample.0.1@.1 / 2;
            let tracked (winner, mut grants) = batch;
            assert(grants.contains_key(p));
            let tracked grant = grants.tracked_remove(p);
            ThreadView::contains_refl(before);
            let tracked request = self.prepare_publication(window, shared, instance, winner, grant, tail,
                0, before, before);
            let tracked event;
        }
        // SAFETY: The reservation still owns the original chunk and its claimed position.
        unsafe {
            proof_with! { Tracked(shared), Tracked(request), Tracked(&mut *seen) => Tracked(event) }
            self.mp_publish(chunk, tail, item);
        }
        proof_decl! { publication(event, request, item, before, seen@); }
        proof_with! { |= Tracked(event) }
        Ok(())
    }
}
