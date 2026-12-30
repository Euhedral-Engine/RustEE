// verus: proven
//! Publish into the allocation retained by the successful multi-producer reservation.

use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::core::Core;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::cycle_budget::CyclePermits;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::returned::{
    Pending, Published, authenticated, delivered, occurrence, publication, ready_for_key,
};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::INCREMENT;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::TailReservation;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::{
    GenFixed, LiveBatch, LiveGrant, LiveShared,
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
    pub(in crate::queues) open spec fn live_publication_ready(
        &self, shared: &LiveShared<T, S>,
    ) -> bool {
        let key = shared.constant();
        &&& key.observer.is_none() || key.cursor_only
        &&& self.tail_counter().loc() == key.words.tail()
        &&& self.epoch_counter().loc() == key.words.epoch()
        &&& self.head_counter().loc() == key.words.head()
        &&& self.tail_chunk_loc() == key.chunk_loc
        &&& key.slots == self.ring_layout().slots()
        &&& exists |shift: nat| shift <= 30 && self.ring_layout().slots() == #[trigger] pow2(shift)
    }

    /// Connect the actual winner and offset to the complete native ticket, before masking.
    pub(in crate::queues) proof fn prepare_publication(
        &self, shared: &LiveShared<T, S>, generation: nat, meta: GenFixed<T, S>,
        tracked instance: TicketInstance, winner: TailReservation, tracked grant: LiveGrant<T, S>,
        position: i64, offset: int, granted: ThreadView, seen: ThreadView, tracked payment: CyclePermits,
    ) -> (tracked request: Pending<S, Chunk<T, S>>)
        requires
            self.live_publication_ready(shared),
            payment.instance_id() == shared.constant().cycle.id(), payment.count() == 2,
            instance == meta.instance,
            meta.owner.1@.binds(meta.pointer),
            meta.owner.1@.chunk_value().slot_values().len() == shared.constant().slots,
            shared.constant().words.bounded() ==> meta.owner.0.is_none() && self.has_bounded_chunk() && self.bounded_lease() == meta.owner.1@,
            !shared.constant().words.bounded() ==> meta.owner.0 == Some(meta.owner.1@),
            S::accepts(meta.key, meta.owner.1@.chunk_value().slot_values()),
            meta.key.slots() == shared.constant().slots,
            winner.interval().0 == shared.constant().words.tail(),
            shared.constant().grant_ok(winner, generation, meta, grant.0.right().position, grant, granted),
            0 <= offset, winner.interval().2 + 2 * offset == 2 * grant.0.right().position < winner.interval().3,
            represents(position, 2 * grant.0.right().position),
            seen.contains(granted), seen.contains(meta.owner.1@.initialized_at()),
        ensures
            self.publishing(shared, request, meta.pointer, position, seen),
            request.winner == winner, request.generation == generation,
            request.offset == offset, request.grant == (grant.0, grant.1),
            request.receipt == grant.2, request.payment == payment,
            request.instance == instance, request.key == meta.key, request.id == meta.share_id,
    {
        let p = grant.0.right().position;
        self.index_in_ring(position, p);
        ThreadView::contains_trans(seen, granted, grant.0.right().mark@.seen);
        let tracked (slot_grant, cell, receipt) = grant;
        let tracked req = Pending {
            instance, key: meta.key, id: meta.share_id, generation, winner,
            grant: (slot_grant, cell), receipt, offset, payment,
        };
        assert(ready_for_key::<T, S, Chunk<T, S>>(Some(shared.constant()), req, self, meta.pointer, position, seen));
        req
    }

    pub(in crate::queues) open spec fn publishing(
        &self, shared: &LiveShared<T, S>, pending: Pending<S, Chunk<T, S>>,
        chunk: *mut Chunk<T, S>, position: i64, seen: ThreadView,
    ) -> bool {
        &&& self.tail_counter().loc() == pending.winner.interval().0
        &&& represents(position, 2 * pending.grant.0.right().position)
        &&& crate::queues::chunk::returned::ready_for_key::<T, S, Chunk<T, S>>(
            Some(shared.constant()), pending, self, chunk, position, seen,
        )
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
        with Tracked(shared): Tracked<&LiveShared<T, S>>, Tracked(request): Tracked<Pending<S, Chunk<T, S>>>,
            Tracked(seen): Tracked<&mut ViewSeen> -> event: Tracked<Published<S, Chunk<T, S>>>
        requires self.publishing(shared, request, chunk, position, old(seen)@),
        ensures
            delivered(event@, request, item, old(seen)@, final(seen)@),
            authenticated::<T, S, Chunk<T, S>>(
                Some(shared.constant()), event@, request.generation, request.grant.0.right().position,
                request.grant.0.right().mark.id(), item, final(seen)@,
            ),
            final(seen)@.contains(old(seen)@),
        no_unwind
    )]
    pub(in crate::queues) unsafe fn mp_publish(
        &self,
        chunk: *mut Chunk<T, S>,
        position: i64,
        item: T,
    ) {
        // SAFETY: The original allocation backs the claimed slot through publication.
        let _event = verus_exec_expr! { unsafe {
            let tracked obj = shared.objective();
            S::publish_reserved(self, chunk, position, item, Tracked(obj), Tracked(request), Tracked(seen))
        } };
        proof_with! { |= _event }
        ()
    }

    /// # Safety
    /// A successful single reservation grants the vacant slot of this ticket.
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(batch): Tracked<LiveBatch<T, S>>, Tracked(payment): Tracked<CyclePermits>, Tracked(seen): Tracked<&mut ViewSeen>
            -> event: Tracked<Published<S, Chunk<T, S>>>
        requires
            self.live_publication_ready(shared),
            payment.instance_id() == shared.constant().cycle.id(), payment.count() == 2,
            shared.constant().batch_ok(batch, chunk, batch.0.interval().2, INCREMENT as int, old(seen)@),
            shared.constant().words.bounded() ==> self.has_bounded_chunk() && self.bounded_lease() == batch.2@.owner.1@,
            represents(tail, batch.0.interval().2),
        ensures
            result == Ok(()), final(seen)@.contains(old(seen)@),
            ({
                let p = batch.0.interval().2 / 2;
                let grant = batch.4[p];
                &&& occurrence(event@, batch.0, batch.1@, 0, p, grant.0.right().mark.id(), item)
                &&& authenticated::<T, S, Chunk<T, S>>(
                    Some(shared.constant()), event@, batch.1@, p, grant.0.right().mark.id(), item, final(seen)@,
                )
                &&& delivered(event@, Pending {
                    instance: batch.3, key: batch.2@.key, id: batch.2@.share_id, generation: batch.1@,
                    winner: batch.0, grant: (grant.0, grant.1), receipt: grant.2, offset: 0, payment,
                }, item, old(seen)@, final(seen)@)
            }),
        no_unwind
    )]
    pub(in crate::queues) unsafe fn mp_publish_offer(
        &self,
        chunk: *mut Chunk<T, S>,
        tail: i64,
        item: T,
    ) -> Result<(), T> {
        proof_decl! {
            let ghost before = seen@;
            let ghost start_pos = batch.0.interval().2;
            let ghost p = start_pos / 2;
            let tracked (winner, Ghost(generation), Ghost(meta), instance, mut grants) = batch;
            assert(grants.contains_key(p));
            let tracked grant = grants.tracked_remove(p);
            ThreadView::contains_refl(before);
            let tracked request = self.prepare_publication(
                shared, generation, meta, instance, winner, grant, tail, 0, before, before, payment,
            );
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
