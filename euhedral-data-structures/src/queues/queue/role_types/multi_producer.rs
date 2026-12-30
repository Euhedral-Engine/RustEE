// verus: proven
//! Verified public multi-producer handle operations (`Producer<T, Multi, S>::{offer, fill}`)
//! and crate-internal head observation and sole-consumer progress steps under `MpLiveSession`.

#[cfg(verus_keep_ghost)]
pub mod session;

use super::{Multi, Producer, SlotStorage};
use crate::atomics::Leaving;
#[cfg(verus_keep_ghost)]
use crate::atomics::LeavingHandle;
use crate::queues::core::assembly::mp_reserve::Reservation;
pub(in crate::queues) use crate::queues::erased_queue_types::MpSinkAttachment;
#[cfg(verus_keep_ghost)]
use crate::queues::partitioned::OfferBudget;
use crate::queues::queue_utils::INCREMENT;
#[cfg(verus_keep_ghost)]
pub use session::{
    MP_TICKET_PERIOD, MpConsumerHead, MpCycleBudget, MpCycleObserver, MpDequeue, MpFillReceipt,
    MpHeadObservation, MpLiveSession, MpObserverShare, MpOfferReceipt,
};
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::LiveWitness;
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
            receipt@.full_observation().is_some() == result.is_err(),
            result.is_err() ==> session.refused_offer(&receipt@, observer),
            result.is_err() ==> (receipt@.full_observation() matches Some((tail, front)) && {
                &&& observer.floor() <= front
                &&& tail - front == session.window()
            }),
            match result {
                Ok(()) => {
                    &&& final(budget).remaining() == old(budget).remaining() - 2
                    &&& session.published_offer(&receipt@, item)
                    &&& 0 <= receipt@.slot_position()
                    &&& observer.floor() <= 2 * receipt@.slot_position()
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
                Some(r) => Some(r.borrow()),
                None => None,
            };
            let tracked mut witness: LiveWitness<T, S> = None;
            let tracked event;
            let tracked start_bound;
            let tracked end_read;
            let tracked refusal;
        }
        // SAFETY: a queue with multiple producers never uses the single-producer methods.
        let result = unsafe {
            proof_with! { Tracked(session.shared.borrow()), Tracked(ring), Tracked(&observer.inner),
            Tracked(&mut budget.inner), Tracked(&mut budget.permits), Tracked(&mut witness), Tracked(&mut *view)
            => (Tracked(event), Tracked(start_bound), Tracked(end_read), Tracked(refusal)) }
            self.core.mp_offer(item)
        };
        proof_decl! {
            let tracked receipt = session.close_offer_call(
                observer, budget, start_view, view@, event, start_bound, end_read, refusal, result, item,
            );
        }
        proof_with! { |= Tracked(receipt) }
        result
    }

    /// Disarms a single entry only once the reservation owns its slot.
    #[inline]
    #[verus_spec(result =>
        with Tracked(session): Tracked<&MpLiveSession<T, S>>,
            Tracked(observer): Tracked<&MpCycleObserver>,
            Tracked(budget): Tracked<&MpCycleBudget>, Tracked(funds): Tracked<&mut OfferBudget>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(handle): Tracked<LeavingHandle>
            -> out: Tracked<MpOfferReceipt<T, S>>
        requires
            session.matches_producer(self), !session.is_bounded(),
            session.owns_budget(budget), old(funds).bound(session, guard.id()), old(funds).remaining() >= 2,
            session.observer_ready(observer, old(view)@),
            guard.wf(), handle.id() == guard.handle_id(), handle@.0 == 1,
        ensures
            result == Ok(()),
            final(funds).bound(session, guard.id()),
            final(funds).remaining() == old(funds).remaining() - 2,
            final(view)@.contains(old(view)@),
            session.observer_ready(observer, final(view)@),
            session.published_offer(&out@, item),
            out@.started_at() == old(view)@, out@.completed_at() == final(view)@,
            out@.item() == Some(item), out@.slot_position() >= 0,
    )]
    pub(in crate::queues) fn offer_guarded(&self, item: T, guard: Leaving<'_>) -> Result<(), T> {
        proof_decl! {
            assert(INCREMENT == 2) by (compute);
            let ghost start = view@;
            self.bind_arc();
            funds.open(session, guard.id());
            session.open_producer_call(self, observer, budget, view@);
            let tracked ring = match &session.ring {
                Some(r) => Some(r.borrow()),
                None => None,
            };
            let tracked mut witness: LiveWitness<T, S> = None;
            let tracked shared = session.shared.borrow();
            let tracked batch;
            let tracked start_bound;
            let tracked end_read;
            let tracked refusal;
            let tracked mut handle = handle;
        }
        // SAFETY: The producer holds the multi-producer role on this partition.
        let reservation = unsafe {
            proof_with! {
                Tracked(shared), Tracked(ring), Tracked(&observer.inner), Tracked(None), Tracked(None),
                Tracked(&mut funds.units), Tracked(&mut witness), Tracked(&mut *view)
                => (Tracked(batch), Tracked(start_bound), Tracked(end_read), Tracked(refusal))
            }
            self.core.mp_reserve::<true>(INCREMENT)
        };
        proof_decl! {
            let tracked receipt;
        }
        let result = if let Reservation::Reserved { chunk, tail, .. } = reservation {
            proof_decl! {
                let ghost reserved = view@;
                let tracked event;
                let tracked entry;
            }
            proof_with! { Tracked(&mut handle) => Tracked(entry) }
            guard.keep();
            proof_decl! {
                funds.close(session, guard.id());
                let tracked payment = funds.credits.fund(
                    session, entry, create_open_invariant_credit(), create_open_invariant_credit(),
                );
            }
            // SAFETY: This successful reservation owns the slot through its non-unwinding release.
            let result = unsafe {
                proof_with! { Tracked(shared), Tracked(batch.tracked_unwrap()), Tracked(payment), Tracked(&mut *view) => Tracked(event) }
                self.core.mp_publish_offer(chunk, tail, item)
            };
            proof_decl! {
                ThreadView::contains_trans(view@, reserved, start);
                ThreadView::contains_trans(view@, reserved, shared.constant().base);
                if observer.inner.anchor.is_some() {
                    ThreadView::contains_trans(view@, reserved, observer.inner.anchor.unwrap().1@.0.observation().seen);
                }
                receipt = session.close_offer_call(
                    observer, budget, start, view@, Some(event), start_bound, end_read, refusal, result, item,
                );
            }
            result
        } else {
            proof! {
                assert(false);
                receipt = proof_from_false();
            }
            Err(item)
        };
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
            Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(window): Tracked<Option<&crate::queues::MpFillWindow>>,
            Tracked(local): Tracked<Option<&MpConsumerHead<T, S>>>
            -> receipt: Tracked<MpFillReceipt<T, S>>
        requires
            session.matches_producer(self),
            session.owns_budget(old(budget)),
            session.observer_ready(observer, old(view)@),
            local matches Some(head) ==> session.per_reservation(head) && window.is_none(),
            match window {
                Some(held) => session.can_limit_fill(self, held, old(view)@)
                    && held.needed(observer.floor()) <= old(budget).remaining(),
                None => local.is_some() || old(budget).remaining() >= (2 * old(items)@.len()) as nat,
            },
        ensures
            final(view)@.contains(old(view)@),
            receipt@.started_at() == old(view)@,
            receipt@.completed_at() == final(view)@,
            receipt@.count() == moved as nat,
            receipt@.full_observation().is_some() == (moved < old(items)@.len()),
            moved < old(items)@.len() ==> session.refused_fill(&receipt@, observer),
            moved < old(items)@.len() ==> (receipt@.full_observation() matches Some((tail, front)) && {
                &&& observer.floor() <= front
                &&& tail - front == session.window()
            }),
            session.observer_ready(observer, final(view)@),
            session.owns_budget(final(budget)),
            0 <= moved <= old(items)@.len(),
            window matches Some(held) ==> moved > 0 ==> 2 * receipt@.slot_position(moved as int - 1) + 2 <= held.limit(),
            window matches Some(held) ==> 2 * moved <= held.needed(observer.floor()),
            !session.is_bounded() ==> moved == old(items)@.len(),
            final(items)@ == old(items)@.skip(moved as int),
            MpFillReceipt::<T, S>::preserves_capacity(*old(items), *final(items)),
            final(budget).remaining() == if local.is_some() {
                old(budget).remaining() as int
            } else {
                old(budget).remaining() - (2 * moved) as nat
            },
            session.published_fill(&receipt@, moved as nat),
            forall |i: int| #[trigger] receipt@.has_index(i) <==> 0 <= i < moved,
            forall |i: int| 0 <= i < moved ==>
                #[trigger] session.published_fill_at(&receipt@, i, old(items)@[i]),
            forall |i: int| 0 <= i < moved ==>
                0 <= #[trigger] receipt@.slot_position(i) && observer.floor() <= 2 * receipt@.slot_position(i),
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
            if let Some(held) = window {
                session.open_fill_window(self, held, observer, view@);
                held.expose();
            }
            let tracked limits = match local {
                Some(head) => Some(session.open_reservation_limits(head)),
                None => None,
            };
            let ghost before_items = *items;
            let tracked ring = match &session.ring {
                Some(r) => Some(r.borrow()),
                None => None,
            };
            let tracked mut witness: LiveWitness<T, S> = None;
            let tracked events;
            let tracked start_bound;
            let tracked end_read;
            let tracked refusal;
        }
        // SAFETY: as for `offer`.
        let moved = unsafe {
            proof_with! { Tracked(session.shared.borrow()), Tracked(ring), Tracked(&observer.inner), Tracked(window),
            Tracked(limits), Tracked(&mut budget.inner), Tracked(&mut budget.permits), Tracked(&mut witness), Tracked(&mut *view)
            => (Tracked(events), Tracked(start_bound), Tracked(end_read), Tracked(refusal)) }
            self.core.mp_fill(items)
        };
        proof_decl! {
            let tracked receipt = session.close_fill_call(
                observer, budget, start_view, view@, events, start_bound, end_read, refusal,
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
            proof_with! { Tracked(session.shared.borrow()), Tracked(&observer.inner), Tracked(&witness), Tracked(&mut *view), Tracked(None)
            => (Tracked(head_read), _) }
            self.core.head_word().mp_read_head::<T, S>()
        };
        proof_decl! {
            let tracked obs = session.close_producer_head_call(observer, head_read, view@);
        }
        proof_with! { |= Tracked(obs) }
        ticket
    }

    /// Pushes one item through the erased multi-producer sink attachment carried on this handle.
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "called via SinkPush in Verus builds; native Sink calls offer"
    )]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>
        requires
            old(self).mp_sink_ready(old(view)@),
            old(self).mp_sink_budget() >= 2,
        ensures
            final(view)@.contains(old(view)@),
            final(self).mp_sink_ready(final(view)@),
            final(self).same_handle_as(old(self)),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).mp_sink_session() == old(self).mp_sink_session(),
            final(self).mp_sink_observer() == old(self).mp_sink_observer(),
            !old(self).mp_sink_session().is_bounded() ==> result.is_ok(),
            match result {
                Ok(()) => {
                    &&& final(self).mp_sink_refusal().is_none()
                    &&& final(self).mp_sink_budget() == (old(self).mp_sink_budget() - 2) as nat
                    &&& final(self).mp_sink_count() == old(self).mp_sink_count() + 1
                    &&& (forall |i: int| i != old(self).mp_sink_count() as int ==>
                        #[trigger] final(self).mp_sink_receipt_at(i) == old(self).mp_sink_receipt_at(i))
                    &&& final(self).mp_sink_receipt_at(old(self).mp_sink_count() as int) matches Some(r) && {
                        &&& old(self).mp_sink_session().published_offer(&r, item)
                        &&& r.item() == Some(item)
                        &&& r.started_at() == old(view)@
                        &&& r.completed_at() == final(view)@
                        &&& 0 <= r.slot_position()
                    }
                },
                Err(back) => {
                    &&& back == item
                    &&& old(self).mp_sink_session().is_bounded()
                    &&& final(self).mp_sink_refusal() matches Some(r) && {
                        &&& old(self).mp_sink_session().refused_offer(&r, &old(self).mp_sink_observer())
                        &&& !r.accepted() && r.item().is_none() && r.full_observation().is_some()
                        &&& r.started_at() == old(view)@
                        &&& r.completed_at() == final(view)@
                    }
                    &&& final(self).mp_sink_budget() == old(self).mp_sink_budget()
                    &&& final(self).mp_sink_count() == old(self).mp_sink_count()
                    &&& (forall |i: int| #[trigger] final(self).mp_sink_receipt_at(i)
                        == old(self).mp_sink_receipt_at(i))
                },
            },
        opens_invariants any
    )]
    pub(in crate::queues) fn push_mp_sink(&mut self, item: T) -> Result<(), T> {
        proof_decl! {
            let ghost orig_self = *self;
            let tracked att = self.mp_sink.borrow_mut().tracked_take();
            let tracked MpSinkAttachment {
                session,
                observer,
                mut budget,
                mut receipts,
                refusal: _,
                count,
            } = att;
            assert(self.arc() == orig_self.arc());
            session.matches_producer_by_arc(&orig_self, self);
            let tracked receipt;
        }
        let result = {
            proof_with! { Tracked(&session), Tracked(&observer), Tracked(&mut budget), Tracked(&mut *view) => Tracked(receipt) }
            self.offer(item)
        };
        proof_decl! {
            let tracked mut refusal = None;
            let ghost next_count = if result.is_ok() {
                receipts.tracked_insert(count as int, receipt);
                count + 1
            } else {
                refusal = Some(receipt);
                count
            };
            *self.mp_sink.borrow_mut() = Some(MpSinkAttachment {
                session,
                observer,
                budget,
                receipts,
                refusal,
                count: next_count,
            });
            self.bind_same_handle(&orig_self);
            self.bind_shared_handle();
            orig_self.bind_shared_handle();
            self.mp_sink_session().matches_producer_by_arc(&orig_self, self);
            assert(self.mp_sink_attached());
            assert(self.mp_sink_session().matches_producer(self));
            assert(self.mp_sink_session().observer_ready(&self.mp_sink_observer(), view@));
            assert(self.mp_sink_owns_budget());
            assert forall |i: int| #[trigger] self.mp_sink_receipt_at(i).is_some() <==> 0 <= i < next_count by {
                if i == count as int && result.is_ok() {
                    assert(self.mp_sink_receipt_at(i) == Some(receipt));
                } else {
                    assert(self.mp_sink_receipt_at(i) == orig_self.mp_sink_receipt_at(i));
                    assert(orig_self.mp_sink_receipt_at(i).is_some() <==> 0 <= i < count);
                }
            };
            assert forall |i: int| 0 <= i < next_count implies {
                let r = #[trigger] self.mp_sink_receipt_at(i).unwrap();
                &&& r.item() matches Some(v) && self.mp_sink_session().published_offer(&r, v)
                &&& 0 <= r.slot_position()
            } by {
                if i < count as int {
                    assert(self.mp_sink_receipt_at(i) == orig_self.mp_sink_receipt_at(i));
                    assert(orig_self.mp_sink_receipt_at(i).is_some());
                } else {
                    assert(i == count as int);
                    assert(result.is_ok());
                    assert(self.mp_sink_receipt_at(i) == Some(receipt));
                    assert(receipt.item() == Some(item));
                    assert(self.mp_sink_session().published_offer(&receipt, item));
                }
            };
        }
        result
    }
}

verus! {

impl<T, S: SlotStorage<T>> Producer<T, Multi, S> {
    /// Whether this multi-producer handle currently carries an attached live MP sink session.
    pub closed spec fn mp_sink_attached(&self) -> bool {
        self.mp_sink@.is_some()
    }

    /// The live MP session attached to this producer handle for [`Sink::push`].
    pub closed spec fn mp_sink_session(&self) -> MpLiveSession<T, S> {
        self.mp_sink@.unwrap().session
    }

    /// The cycle observer attached to this producer handle for [`Sink::push`].
    pub closed spec fn mp_sink_observer(&self) -> MpCycleObserver {
        self.mp_sink@.unwrap().observer
    }

    /// Remaining cycle budget attached to this producer handle for [`Sink::push`].
    pub closed spec fn mp_sink_budget(&self) -> nat {
        self.mp_sink@.unwrap().budget.remaining()
    }

    /// Number of accepted items published through [`Sink::push`] on this attachment.
    pub closed spec fn mp_sink_count(&self) -> nat {
        self.mp_sink@.unwrap().count
    }

    /// Publication receipt recorded for the `index`-th accepted [`Sink::push`] on this attachment.
    pub closed spec fn mp_sink_receipt_at(&self, index: int) -> Option<MpOfferReceipt<T, S>> {
        match self.mp_sink@ {
            Some(att) => {
                if att.receipts.contains_key(index) {
                    Some(att.receipts[index])
                } else {
                    None
                }
            }
            None => None,
        }
    }

    /// Receipt from the last sink push, when that push was refused.
    pub closed spec fn mp_sink_refusal(&self) -> Option<MpOfferReceipt<T, S>> {
        self.mp_sink@.unwrap().refusal
    }

    /// Compare two ordered pushes even when other producers reserved slots between them.
    pub proof fn mp_sink_order(
        tracked &self, tracked credit: vstd::invariant::OpenInvariantCredit, i: int, j: int, view: ThreadView,
    )
        requires
            self.mp_sink_ready(view),
            0 <= i < j < self.mp_sink_count(),
            self.mp_sink_receipt_at(j).unwrap().started_at().contains(self.mp_sink_receipt_at(i).unwrap().completed_at()),
        ensures
            self.mp_sink_receipt_at(i).unwrap().slot_position() < self.mp_sink_receipt_at(j).unwrap().slot_position(),
        opens_invariants [self.mp_sink_session().namespace()]
    {
        let tracked first = self.borrow_mp_sink_receipt(i);
        let tracked second = self.borrow_mp_sink_receipt(j);
        self.mp_sink.borrow().tracked_borrow().session.fifo_order_offer_offer(
            credit, first, first.item().unwrap(), second, second.item().unwrap(),
        );
    }

    /// Bound the actual refusal sample using the retained producer credits.
    pub proof fn mp_sink_refusal_bound(
        tracked &self, tracked credit: vstd::invariant::OpenInvariantCredit,
        tracked head: &MpConsumerHead<T, S>, view: ThreadView,
    )
        requires
            self.mp_sink_ready(view),
            self.mp_sink_session().consumer_head_ready(head, view),
            self.mp_sink_refusal() matches Some(r)
                && self.mp_sink_session().refused_offer(&r, &self.mp_sink_observer()),
        ensures
            self.mp_sink_refusal().unwrap().full_observation() matches Some((tail, front)) && {
                &&& self.mp_sink_observer().floor() <= front
                &&& tail - front == self.mp_sink_session().window()
                &&& tail <= head.cycle_floor()
                    + (MP_TICKET_PERIOD - 1 - self.mp_sink_session().window() - self.mp_sink_budget() as int)
            },
        opens_invariants [self.mp_sink_session().namespace()]
    {
        let tracked att = self.mp_sink.borrow().tracked_borrow();
        att.session.offer_refusal_bound(
            credit, head, &att.budget, att.refusal.tracked_borrow(), &att.observer, view,
        );
    }

    pub closed spec fn mp_sink_owns_budget(&self) -> bool {
        self.mp_sink@ matches Some(att) && att.session.owns_budget(&att.budget)
    }

    /// Whether this multi-producer handle is ready to accept [`Sink::push`] calls at `view`.
    pub open spec fn mp_sink_ready(&self, view: ThreadView) -> bool {
        &&& self.mp_sink_attached()
        &&& self.mp_sink_session().matches_producer(self)
        &&& self.mp_sink_session().observer_ready(&self.mp_sink_observer(), view)
        &&& self.mp_sink_owns_budget()
        &&& (forall |i: int| #[trigger] self.mp_sink_receipt_at(i).is_some() <==> 0 <= i < self.mp_sink_count())
        &&& (forall |i: int| 0 <= i < self.mp_sink_count() ==> {
            let r = #[trigger] self.mp_sink_receipt_at(i).unwrap();
            &&& r.item() matches Some(v) && self.mp_sink_session().published_offer(&r, v)
            &&& 0 <= r.slot_position()
        })
    }

    /// Preserves `mp_sink_ready` under a later thread view.
    pub proof fn mp_sink_ready_later(&self, before: ThreadView, after: ThreadView)
        requires
            self.mp_sink_ready(before),
            after.contains(before),
        ensures
            self.mp_sink_ready(after),
    {
        let att = self.mp_sink@.unwrap();
        att.session.observer_ready_monotonic(&att.observer, before, after);
    }

    /// A freshly constructed or cloned multi-producer handle has no sink attachment yet.
    pub proof fn shared_handle_has_no_mp_sink(&self)
        requires self.shared_handle(),
        ensures !self.mp_sink_attached(),
    {
        self.bind_shared_handle();
    }

    /// Attaches an [`MpLiveSession`], [`MpCycleObserver`], and [`MpCycleBudget`] to this handle
    /// so it can be used as a verified [`Sink`] (including with `drain_to` and `drain_to_inspect`).
    pub proof fn attach_mp_sink(
        tracked &mut self,
        tracked session: MpLiveSession<T, S>,
        tracked observer: MpCycleObserver,
        tracked budget: MpCycleBudget,
        view: ThreadView,
    )
        requires
            !old(self).mp_sink_attached(),
            session.matches_producer(old(self)),
            session.observer_ready(&observer, view),
            session.owns_budget(&budget),
        ensures
            final(self).queue_id() == old(self).queue_id(),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            final(self).mp_sink_attached(),
            final(self).mp_sink_ready(view),
            final(self).mp_sink_session() == session,
            final(self).mp_sink_observer() == observer,
            final(self).mp_sink_budget() == budget.remaining(),
            final(self).mp_sink_count() == 0,
            final(self).mp_sink_refusal().is_none(),
    {
        let ghost orig = *self;
        *self.mp_sink.borrow_mut() = Some(MpSinkAttachment {
            session,
            observer,
            budget,
            receipts: Map::tracked_empty(),
            refusal: None,
            count: 0,
        });
        session.matches_producer_by_arc(&orig, self);
    }

    /// Detaches the multi-producer sink state, returning the session, observer, remaining budget,
    /// and every [`MpOfferReceipt`] recorded by [`Sink::push`].
    pub proof fn detach_mp_sink(
        tracked &mut self,
    ) -> (tracked out: (
        MpLiveSession<T, S>,
        MpCycleObserver,
        MpCycleBudget,
        Map<int, MpOfferReceipt<T, S>>,
    ))
        requires
            old(self).mp_sink_attached(),
        ensures
            !final(self).mp_sink_attached(),
            final(self).queue_id() == old(self).queue_id(),
            final(self).requested_bounded_capacity() == old(self).requested_bounded_capacity(),
            out.0 == old(self).mp_sink_session(),
            out.0.matches_producer(old(self)) ==> out.0.matches_producer(final(self)),
            out.1 == old(self).mp_sink_observer(),
            out.2.remaining() == old(self).mp_sink_budget(),
            old(self).mp_sink_owns_budget() ==> out.0.owns_budget(&out.2),
            forall |i: int| #[trigger] out.3.contains_key(i) <==> old(self).mp_sink_receipt_at(i).is_some(),
            forall |i: int| old(self).mp_sink_receipt_at(i).is_some() ==>
                Some(#[trigger] out.3[i]) == old(self).mp_sink_receipt_at(i),
    {
        let ghost orig = *self;
        let tracked MpSinkAttachment {
            session,
            observer,
            budget,
            receipts,
            refusal: _,
            count: _,
        } = self.mp_sink.borrow_mut().tracked_take();
        if session.matches_producer(&orig) {
            session.matches_producer_by_arc(&orig, self);
        }
        (session, observer, budget, receipts)
    }

    /// Borrows the [`MpOfferReceipt`] recorded for the `index`-th accepted [`Sink::push`].
    pub proof fn borrow_mp_sink_receipt(
        tracked &self,
        index: int,
    ) -> (tracked receipt: &MpOfferReceipt<T, S>)
        requires
            self.mp_sink_receipt_at(index).is_some(),
        ensures
            Some(*receipt) == self.mp_sink_receipt_at(index),
    {
        self.mp_sink.borrow().tracked_borrow().receipts.tracked_borrow(index)
    }
}

} // verus!
