// verus: proven
//! Verified public multi-producer handle operations (`Producer<T, Multi, S>::{offer, fill}`)
//! and crate-internal head observation and sole-consumer progress steps under `MpLiveSession`.

#[cfg(verus_keep_ghost)]
pub mod session;

use super::{Consumer, Multi, Producer, Role, SlotStorage};
use crate::queues::chunk::mp_consume::LiveConsume;
use crate::queues::queue_utils::INCREMENT;
#[cfg(verus_keep_ghost)]
pub use session::{
    MP_TICKET_PERIOD, MpConsumerHead, MpCycleBudget, MpCycleObserver, MpFillReceipt,
    MpHeadObservation, MpLiveSession, MpObserverShare, MpOfferReceipt,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::LiveWitness;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::exact_wrapping_credit;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

verus! {
broadcast use group_thread_view_axioms;
}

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
            receipt@.started_at() == old(view)@,
            receipt@.completed_at() == final(view)@,
            session.observer_ready(observer, final(view)@),
            session.owns_budget(final(budget)),
            !session.is_bounded() ==> result == Ok::<(), T>(()),
            receipt@.accepted() == result.is_ok(),
            match result {
                Ok(()) => {
                    &&& final(budget).remaining() == old(budget).remaining() - 2
                    &&& session.published_offer(&receipt@, item)
                    &&& 0 <= receipt@.slot_position()
                    &&& receipt@.item() == Some(item)
                },
                Err(back) => {
                    &&& session.is_bounded()
                    &&& back == item
                    &&& final(budget).remaining() == old(budget).remaining()
                    &&& receipt@.item().is_none()
                },
            },
        opens_invariants any
    )]
    pub fn offer(&self, item: T) -> Result<(), T> {
        proof_decl! {
            assert(INCREMENT == 2) by (compute);
            let ghost start_view = view@;
            self.bind_arc();
            session.open_producer_call(self, observer, budget, view@);
            let tracked ring = match &session.ring {
                Some(r) => Some(r),
                None => None,
            };
            let tracked mut witness: LiveWitness<T, S> = None;
            let tracked event;
            let tracked start_bound;
            let tracked end_read;
        }
        // SAFETY: a queue with multiple producers never uses the single-producer methods.
        let result = unsafe {
            proof_with! { Tracked(&session.shared), Tracked(ring), Tracked(&observer.inner),
            Tracked(&mut budget.inner), Tracked(&mut witness), Tracked(&mut *view)
            => (Tracked(event), Tracked(start_bound), Tracked(end_read)) }
            self.core.mp_offer(item)
        };
        proof_decl! {
            let tracked receipt = session.close_offer_call(
                observer, budget, start_view, view@, event, start_bound, end_read, result, item,
            );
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
            receipt@.started_at() == old(view)@,
            receipt@.completed_at() == final(view)@,
            receipt@.count() == moved as nat,
            session.observer_ready(observer, final(view)@),
            session.owns_budget(final(budget)),
            0 <= moved <= old(items)@.len(),
            !session.is_bounded() ==> moved == old(items)@.len(),
            final(items)@ == old(items)@.skip(moved as int),
            MpFillReceipt::<T, S>::preserves_capacity(*old(items), *final(items)),
            final(budget).remaining() == old(budget).remaining() - (2 * moved) as nat,
            session.published_fill(&receipt@, moved as nat),
            forall |i: int| #[trigger] receipt@.has_index(i) <==> 0 <= i < moved,
            forall |i: int| 0 <= i < moved ==>
                #[trigger] session.published_fill_at(&receipt@, i, old(items)@[i]),
            forall |i: int| 0 <= i < moved ==>
                0 <= #[trigger] receipt@.slot_position(i),
            forall |i: int, j: int| 0 <= i < j < moved ==>
                #[trigger] receipt@.slot_position(i) < #[trigger] receipt@.slot_position(j),
        opens_invariants any
    )]
    pub fn fill(&self, items: &mut Vec<T>) -> usize {
        proof_decl! {
            assert(INCREMENT == 2) by (compute);
            let ghost start_view = view@;
            self.bind_arc();
            session.open_producer_call(self, observer, budget, view@);
            let ghost before_items = *items;
            let tracked ring = match &session.ring {
                Some(r) => Some(r),
                None => None,
            };
            let tracked mut witness: LiveWitness<T, S> = None;
            let tracked events;
            let tracked start_bound;
            let tracked end_read;
        }
        // SAFETY: as for `offer`.
        let moved = unsafe {
            proof_with! { Tracked(&session.shared), Tracked(ring), Tracked(&observer.inner),
            Tracked(&mut budget.inner), Tracked(&mut witness), Tracked(&mut *view)
            => (Tracked(events), Tracked(start_bound), Tracked(end_read)) }
            self.core.mp_fill(items)
        };
        proof_decl! {
            let tracked receipt = session.close_fill_call(
                observer, budget, start_view, view@, events, start_bound, end_read,
                before_items, *items, moved,
            );
            assert forall |i: int| 0 <= i < moved implies
                #[trigger] session.published_fill_at(&receipt, i, old(items)@[i]) by {
                assert(before_items@[i] == old(items)@[i]);
                assert(session.published_fill_at(&receipt, i, before_items@[i]));
            };
            assert forall |i: int| 0 <= i < moved implies
                0 <= #[trigger] receipt.slot_position(i) by {};
        }
        proof_with! { |= Tracked(receipt) }
        moved
    }

    /// Samples the consumer head counter and produces an authenticated `MpHeadObservation`
    /// that can advance an `MpCycleObserver` or register a peer observer at the observed head.
    #[inline]
    #[allow(dead_code, reason = "called by verified multi-producer session proofs")]
    #[verus_spec(_head_ticket =>
        with Tracked(session): Tracked<&MpLiveSession<T, S>>,
            Tracked(observer): Tracked<&MpCycleObserver>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> head_obs: Tracked<MpHeadObservation>
        requires
            session.matches_producer(self),
            session.observer_ready(observer, old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            session.observer_ready(observer, final(view)@),
            session.head_observation_ok(&head_obs@, observer),
            final(view)@.contains(head_obs@.seen_at()),
        opens_invariants [session.namespace()]
        no_unwind
    )]
    pub(crate) fn mp_observe_head(&self) -> i64 {
        proof_decl! {
            self.bind_arc();
            session.open_producer_head_call(self, observer, view@);
            let tracked witness: LiveWitness<T, S> = None;
            let tracked head_read;
        }
        let ticket = {
            proof_with! { Tracked(&session.shared), Tracked(&observer.inner), Tracked(&witness), Tracked(&mut *view)
            => Tracked(head_read) }
            self.core.head_word().mp_read_head::<T, S>()
        };
        proof_decl! {
            let tracked obs = session.close_producer_head_call(observer, head_read, view@);
        }
        proof_with! { |= Tracked(obs) }
        ticket
    }
}

#[verus_verify]
#[allow(
    private_bounds,
    reason = "crate-private consumer helper uses the internal LiveConsume trait"
)]
impl<T, C: Role, S: LiveConsume<T>> Consumer<T, C, S> {
    /// Consumes the front published item (crossing at most one frozen `LINK` chunk boundary)
    /// and publishes the updated consumer head counter under `MpLiveSession`.
    ///
    /// # Safety
    /// The caller holds exclusive access to the queue's sole consumer cursor for the duration of this call.
    #[inline]
    #[verus_verify(spinoff_prover)]
    #[allow(dead_code, reason = "called by verified multi-producer session proofs")]
    #[verus_spec(item =>
        with Tracked(session): Tracked<&MpLiveSession<T, S>>,
            Tracked(head): Tracked<&mut MpConsumerHead<T, S>>,
            Tracked(pub_hint): Tracked<Option<(&MpOfferReceipt<T, S>, &MpCycleObserver)>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> head_obs: Tracked<Option<MpHeadObservation>>
        requires
            session.matches_consumer(self),
            session.consumer_head_ready(old(head), old(view)@),
            pub_hint matches Some((receipt, obs)) ==> {
                &&& receipt.accepted()
                &&& session.published_offer(receipt, receipt.item().unwrap())
                &&& receipt.slot_position() == old(head).gen_consumed()
                &&& old(view)@.contains(receipt.completed_at())
                &&& session.observer_ready(obs, old(view)@)
                &&& obs.floor() <= 2 * old(head).gen_consumed()
            },
        ensures
            final(view)@.contains(old(view)@),
            session.consumer_head_ready(final(head), final(view)@),
            final(head).cycle_floor() == old(head).cycle_floor(),
            pub_hint matches Some((receipt, _)) ==> item == receipt.item(),
            head_obs@.is_some() == item.is_some(),
            match item {
                Some(_) => {
                    &&& final(head).gen_consumed() == old(head).gen_consumed() + 1
                    &&& final(head).head_pos() == old(head).head_pos() + 2
                    &&& final(head).head_view() == final(view)@
                    &&& head_obs@.unwrap().position() == final(head).head_pos()
                    &&& head_obs@.unwrap().seen_at() == final(view)@
                    &&& final(view)@.contains(head_obs@.unwrap().seen_at())
                    &&& (pub_hint matches Some((_, obs)) ==>
                        session.head_observation_ok(&head_obs@.unwrap(), obs))
                },
                None => {
                    &&& final(head).gen_consumed() == old(head).gen_consumed()
                    &&& final(head).head_pos() == old(head).head_pos()
                },
            },
        opens_invariants any
    )]
    pub(crate) unsafe fn mp_consume_and_publish_head(&self) -> Option<T> {
        proof_decl! {
            let ghost start_view = view@;
            self.bind_arc();
            session.open_consumer_call(self, head, start_view);
            let ghost start_head_pos = head.inner.head_tok@.head_pos;
            assert(INCREMENT == 2) by (compute);
        }
        let pos_ticket = {
            proof_with! { Tracked(&session.shared), Tracked(&head.inner.head_tok), Tracked(&mut *view) }
            self.core.head_word().mp_read_own_head::<T, S>()
        };
        proof_decl! {
            let ghost after_own_head = view@;
            let ghost key = session.shared.constant();
            ThreadView::contains_trans(after_own_head, start_view, key.base);
            ThreadView::contains_trans(after_own_head, start_view, head.inner.head_tok@.head_view);
            ThreadView::contains_trans(after_own_head, start_view, head.inner.head_tok@.gen_cover_view);
            ThreadView::contains_trans(after_own_head, start_view, head.inner.reader@.floor);
            ThreadView::contains_trans(after_own_head, start_view, head.inner.gen_receipt.1@.1.owner.1@.initialized_at());
            assert forall |i: usize| i < key.slots
                && #[trigger] head.inner.head_tok@.gen_vacated.contains_key(i) implies
                after_own_head.contains(head.inner.head_tok@.gen_vacated[i].seen) by {
                ThreadView::contains_trans(after_own_head, start_view, head.inner.head_tok@.gen_vacated[i].seen);
            };
            let tracked core_hint = match &pub_hint {
                Some((receipt, obs)) => {
                    session.open_offer_hint(receipt, obs, start_view);
                    let tracked pr = receipt.pub_receipt.tracked_borrow();
                    ThreadView::contains_trans(after_own_head, start_view, receipt.completed_at());
                    ThreadView::contains_trans(after_own_head, receipt.completed_at(), pr.1@.4);
                    if obs.inner.anchor.is_some() {
                        ThreadView::contains_trans(
                            after_own_head, start_view, obs.inner.anchor.unwrap().1@.0.observation().seen,
                        );
                    }
                    Some((pr, &obs.inner))
                },
                None => None,
            };
        }
        // SAFETY: The caller holds exclusive ownership of the consumer cursor on this queue.
        let first = unsafe {
            proof_with! { Tracked(&session.shared), Tracked(&mut head.inner), Tracked(core_hint), Tracked(&mut *view) }
            self.core.mp_consume_slot_shared(pos_ticket)
        };
        let step = if first.crossed {
            proof_decl! {
                let ghost after_cross = view@;
                let tracked core_hint2 = match &pub_hint {
                    Some((receipt, obs)) => {
                        session.open_offer_hint(receipt, obs, start_view);
                        let tracked pr = receipt.pub_receipt.tracked_borrow();
                        ThreadView::contains_trans(after_cross, after_own_head, start_view);
                        ThreadView::contains_trans(after_cross, start_view, key.base);
                        ThreadView::contains_trans(after_cross, start_view, receipt.completed_at());
                        ThreadView::contains_trans(after_cross, receipt.completed_at(), pr.1@.4);
                        if obs.inner.anchor.is_some() {
                            ThreadView::contains_trans(
                                after_cross, start_view, obs.inner.anchor.unwrap().1@.0.observation().seen,
                            );
                        }
                        Some((pr, &obs.inner))
                    },
                    None => None,
                };
            }
            // SAFETY: After crossing `LINK`, the cursor owns the successor generation's chunk.
            unsafe {
                proof_with! { Tracked(&session.shared), Tracked(&mut head.inner), Tracked(core_hint2), Tracked(&mut *view) }
                self.core.mp_consume_slot_shared(pos_ticket)
            }
        } else {
            first
        };
        proof! {
            ThreadView::contains_trans(view@, after_own_head, start_view);
        }
        if step.item.is_some() {
            let next_head = pos_ticket.wrapping_add(INCREMENT);
            proof_decl! {
                let ghost before_pub = view@;
                let ghost new_pos = 2 * head.inner.head_tok@.gen_consumed;
                exact_wrapping_credit(pos_ticket, pos_ticket, INCREMENT, start_head_pos, start_head_pos);
                let tracked mut witness: LiveWitness<T, S> = None;
                let tracked head_read;
            }
            {
                proof_with! {
                    Tracked(&session.shared), Tracked(&mut head.inner.head_tok),
                    Ghost(new_pos), Tracked(&mut witness), Tracked(&mut *view)
                    => (Tracked(head_read), _)
                }
                self.core
                    .head_word()
                    .mp_publish_head_shared::<T, S>(next_head);
            }
            proof_decl! {
                let ghost after_pub = view@;
                ThreadView::contains_refl(after_pub);
                ThreadView::contains_trans(after_pub, before_pub, start_view);
                ThreadView::contains_trans(after_pub, before_pub, key.base);
                ThreadView::contains_trans(after_pub, before_pub, head.inner.head_tok@.gen_cover_view);
                ThreadView::contains_trans(after_pub, before_pub, head.inner.reader@.floor);
                ThreadView::contains_trans(after_pub, before_pub, head.inner.gen_receipt.1@.1.owner.1@.initialized_at());
                assert forall |i: usize| i < key.slots
                    && #[trigger] head.inner.head_tok@.gen_vacated.contains_key(i) implies
                    after_pub.contains(head.inner.head_tok@.gen_vacated[i].seen) by {
                    ThreadView::contains_trans(after_pub, before_pub, head.inner.head_tok@.gen_vacated[i].seen);
                };
                let tracked obs_out = MpHeadObservation { inner: head_read };
                let ghost obs_hint: Option<&MpCycleObserver> = match pub_hint {
                    Some((_, obs)) => Some(obs),
                    None => None,
                };
                session.close_consumer_call(self, head, Some(&obs_out), obs_hint, after_pub);
            }
            proof_with! { |= Tracked(Some(obs_out)) }
            step.item
        } else {
            proof! {
                session.close_consumer_call(self, head, None, None, view@);
            }
            proof_with! { |= Tracked(None) }
            step.item
        }
    }
}
