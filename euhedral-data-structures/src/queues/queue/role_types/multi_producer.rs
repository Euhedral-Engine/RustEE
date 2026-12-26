// verus: proven
//! Verified public multi-producer handle operations (`Producer<T, Multi, S>::{offer, fill}`).

#[cfg(verus_keep_ghost)]
pub mod session;

use super::{Multi, Producer, SlotStorage};
#[cfg(verus_keep_ghost)]
pub use session::{
    MpConsumerHead, MpCycleBudget, MpCycleObserver, MpFillReceipt, MpLiveSession, MpOfferReceipt,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::INCREMENT;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::LiveWitness;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;

#[verus_verify]
impl<T, S: SlotStorage<T>> Producer<T, Multi, S> {
    /// Appends `item`. If the producer sees no free slot, a bounded queue may return
    /// `Err(item)` with the original item unchanged. A consumer may still be publishing
    /// free space or may free it after the check.
    /// On an unbounded queue, a normal return is always `Ok(())`. If the producer sees no
    /// usable slot, the queue may grow even if space exists or opens before linking.
    #[inline]
    #[verus_spec(result =>
        with Tracked(session): Tracked<&MpLiveSession<T, S>>,
            Tracked(observer): Tracked<&MpCycleObserver>,
            Tracked(budget): Tracked<&mut MpCycleBudget>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: Tracked<MpOfferReceipt<T, S>>
        requires
            session.matches_producer(self),
            session.owns_budget(old(budget)),
            session.observer_ready(observer, old(view)@),
            old(budget).remaining() >= 2,
        ensures
            final(view)@.contains(old(view)@),
            session.observer_ready(observer, final(view)@),
            session.owns_budget(final(budget)),
            !session.is_bounded() ==> result == Ok::<(), T>(()),
            receipt@.accepted() == result.is_ok(),
            match result {
                Ok(()) => {
                    &&& final(budget).remaining() == old(budget).remaining() - 2
                    &&& session.published_offer(&receipt@, item)
                },
                Err(back) => {
                    &&& session.is_bounded()
                    &&& back == item
                    &&& final(budget).remaining() == old(budget).remaining()
                },
            },
        opens_invariants any
    )]
    pub fn offer(&self, item: T) -> Result<(), T> {
        proof_decl! {
            assert(INCREMENT == 2) by (compute);
            self.bind_arc();
            session.open_producer_call(self, observer, budget, view@);
            let tracked ring = match &session.ring {
                Some(r) => Some(r),
                None => None,
            };
            let tracked mut witness: LiveWitness<T, S> = None;
            let tracked event;
        }
        // SAFETY: a queue with multiple producers never uses the single-producer methods.
        let result = unsafe {
            proof_with! { Tracked(&session.shared), Tracked(ring), Tracked(&observer.inner),
            Tracked(&mut budget.inner), Tracked(&mut witness), Tracked(&mut *view) => Tracked(event) }
            self.core.mp_offer(item)
        };
        proof_decl! {
            let tracked receipt = session.close_offer_call(observer, budget, view@, event, result, item);
        }
        proof_with! { |= Tracked(receipt) }
        result
    }

    /// Moves a prefix of `items` into the queue and returns the number moved.
    /// A bounded queue may stop when the producer sees no free slot, leaving the remaining
    /// items in order. A consumer may still be publishing free space or may free it later.
    /// An unbounded queue may grow when the producer sees no usable slot. On normal
    /// return it takes all the items and returns the original length.
    #[inline]
    #[verus_spec(moved =>
        with Tracked(session): Tracked<&MpLiveSession<T, S>>,
            Tracked(observer): Tracked<&MpCycleObserver>,
            Tracked(budget): Tracked<&mut MpCycleBudget>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: Tracked<MpFillReceipt<T, S>>
        requires
            session.matches_producer(self),
            session.owns_budget(old(budget)),
            session.observer_ready(observer, old(view)@),
            old(budget).remaining() >= (2 * old(items)@.len()) as nat,
        ensures
            final(view)@.contains(old(view)@),
            session.observer_ready(observer, final(view)@),
            session.owns_budget(final(budget)),
            0 <= moved <= old(items)@.len(),
            !session.is_bounded() ==> moved == old(items)@.len(),
            final(items)@ == old(items)@.skip(moved as int),
            MpFillReceipt::<T, S>::preserves_capacity(*old(items), *final(items)),
            final(budget).remaining() == old(budget).remaining() - (2 * moved) as nat,
            forall |i: int| #[trigger] receipt@.has_index(i) <==> 0 <= i < moved,
            forall |i: int| 0 <= i < moved ==>
                #[trigger] session.published_fill_at(&receipt@, i, old(items)@[i]),
            forall |i: int, j: int| 0 <= i < j < moved ==>
                #[trigger] receipt@.slot_position(i) < #[trigger] receipt@.slot_position(j),
        opens_invariants any
    )]
    pub fn fill(&self, items: &mut Vec<T>) -> usize {
        proof_decl! {
            assert(INCREMENT == 2) by (compute);
            self.bind_arc();
            session.open_producer_call(self, observer, budget, view@);
            let ghost before_items = *items;
            let tracked ring = match &session.ring {
                Some(r) => Some(r),
                None => None,
            };
            let tracked mut witness: LiveWitness<T, S> = None;
            let tracked events;
        }
        // SAFETY: as for `offer`.
        let moved = unsafe {
            proof_with! { Tracked(&session.shared), Tracked(ring), Tracked(&observer.inner),
            Tracked(&mut budget.inner), Tracked(&mut witness), Tracked(&mut *view) => Tracked(events) }
            self.core.mp_fill(items)
        };
        proof_decl! {
            let tracked receipt = session.close_fill_call(observer, budget, view@, events, before_items, *items, moved);
        }
        proof_with! { |= Tracked(receipt) }
        moved
    }
}
