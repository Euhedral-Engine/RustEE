// verus: proven
use super::super::partition_traversal::PartitionEvent;
use super::drains::{PartitionedConsumer, no_stop};
#[cfg(verus_keep_ghost)]
use super::drains::{callbacks_ready, current};
use super::trusted::DispatchHistory;
#[cfg(verus_keep_ghost)]
use super::trusted::{CallbackHistory, Dispatch};
use super::trusted::{CallbackReceipt, drain_multi, drain_single, poll_multi, poll_single};
use super::{Consumer, Multi, Role, Single, SlotStorage};
use crate::queues::MpOfferReceipt;
use crate::queues::consumer_claim::{Checkout, McIdle};
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::drain_guard::Payment;
use crate::queues::{MpPublications, PartitionBatch, PartitionPoll};
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

pub type PollEvent<T, P> = (usize, P, Option<T>);
pub type CheckedDrain<P, C> = CallbackReceipt<C, Option<(usize, PartitionEvent<P>)>>;
type TargetedPoll<T, P, S> = (
    Option<T>, Ghost<Option<PollEvent<T, P>>>, Tracked<Option<PartitionPoll<T, S>>>,
);
type ScannedPoll<T, P, S> = (
    Option<T>, Ghost<Seq<PollEvent<T, P>>>, Tracked<Map<int, PartitionPoll<T, S>>>,
);
type ReservedPoll<T, S> = (
    Option<T>, Ghost<Option<PollEvent<T, Consumer<T, Multi, S>>>>,
    Tracked<Option<PartitionPoll<T, S>>>, Tracked<Option<Map<int, McIdle>>>,
);
type ReservedScan<T, S> = (
    Option<T>, Ghost<Seq<PollEvent<T, Consumer<T, Multi, S>>>>,
    Tracked<Map<int, PartitionPoll<T, S>>>, Tracked<Option<Map<int, McIdle>>>,
);
type TargetedDrain<T, S, P, C, F> = (
    Option<u64>, Tracked<CheckedDrain<P, (C, Option<F>)>>, Tracked<Option<PartitionBatch<T, S>>>,
);
type ReservedDrain<T, S, P, C, F> = (
    Option<u64>, Tracked<CheckedDrain<P, (C, Option<F>)>>, Tracked<Option<PartitionBatch<T, S>>>,
    Tracked<Option<Map<int, McIdle>>>,
);

pub open spec fn poll_effect<T, P>(observation: Option<PollEvent<T, P>>) -> Seq<Dispatch<P, T>> {
    match observation {
        Some((_, handle, item)) => seq![Dispatch::Poll {
            poll_handle: handle,
            poll_result: item,
        }],
        None => Seq::empty(),
    }
}

pub open spec fn poll_effects<T, P>(visits: Seq<PollEvent<T, P>>) -> Seq<Dispatch<P, T>> {
    visits.map_values(|visit: PollEvent<T, P>| Dispatch::Poll {
        poll_handle: visit.1,
        poll_result: visit.2,
    })
}

pub open spec fn selected_poll<T, P>(
    consumers: Seq<P>,
    index: usize,
    result: Option<T>,
    observation: Option<PollEvent<T, P>>,
) -> bool {
    if index < consumers.len() {
        observation == Some((index, consumers[index as int], result))
    } else {
        observation.is_none() && result.is_none()
    }
}

pub open spec fn first_poll<T, P>(
    consumers: Seq<P>,
    result: Option<T>,
    visits: Seq<PollEvent<T, P>>,
) -> bool {
    &&& visits.len() <= consumers.len()
    &&& forall|i: int| 0 <= i < visits.len() ==> {
        let visit = #[trigger] visits[i];
        &&& visit.0 == i
        &&& visit.1 == consumers[i]
        &&& visit.2 == if i + 1 == visits.len() { result } else { None }
    }
    &&& if result.is_some() { visits.len() > 0 } else { visits.len() == consumers.len() }
}

pub open spec fn drain_effect<P, T>(visit: Option<(usize, PartitionEvent<P>)>) -> Seq<Dispatch<P, T>> {
    match visit {
        Some((_, (handle, limit, count))) => seq![Dispatch::Drain {
            drain_handle: handle,
            drain_limit: limit,
            drain_count: count,
        }],
        None => Seq::empty(),
    }
}

pub open spec fn selected_drain<P>(
    consumers: Seq<P>,
    index: usize,
    limit: u64,
    result: Option<u64>,
    observation: Option<(usize, PartitionEvent<P>)>,
) -> bool {
    if index < consumers.len() {
        &&& result is Some
        &&& result.unwrap() <= limit
        &&& observation == Some((index, (consumers[index as int], limit, result.unwrap())))
    } else {
        observation.is_none() && result.is_none()
    }
}

pub open spec fn targeted_callback<C, V>(receipt: &CallbackReceipt<C, Option<V>>, supplied: C) -> bool {
    &&& receipt.initial() == supplied
    &&& receipt.handoffs().len() == if receipt.visits().is_some() { 1nat } else { 0nat }
    &&& receipt.visits().is_some() ==> receipt.handoffs()[0].0 == supplied
}

pub open spec fn same_predicate_mode<P, C, F>(receipt: &CheckedDrain<P, (C, Option<F>)>) -> bool {
    receipt.visits().is_some() ==> receipt.handoffs()[0].0.1.is_some()
        == receipt.handoffs()[0].1.1.is_some()
}

pub open spec fn entry<T, S: SlotStorage<T>>(
    fronts: Option<&Map<int, MpOfferReceipt<T, S>>>, i: int,
) -> Option<&MpOfferReceipt<T, S>> {
    if let Some(map) = fronts {
        if map.contains_key(i) { Some(&map[i]) } else { None }
    } else { None }
}

impl<T, C: Role, S: SlotStorage<T>> PartitionedConsumer<T, C, S> {
    pub open spec fn visible_entry(
        &self, i: int, front: Option<&MpOfferReceipt<T, S>>, view: ThreadView,
    ) -> bool {
        let handle = self.live_consumers()[i];
        front matches Some(offer) ==> {
            &&& offer.visible_to(&handle, view)
            &&& if C::MULTI { handle.mp_ready() } else { handle.mp_attached_at(self.checkout_view()) }
        }
    }

    pub open spec fn visible_entries(
        &self, fronts: Option<&Map<int, MpOfferReceipt<T, S>>>, view: ThreadView,
    ) -> bool {
        forall |i: int| 0 <= i < self.consumer_partitions().len()
            ==> self.visible_entry(i, #[trigger] entry(fronts, i), view)
    }

    pub open spec fn polled_partition(
        &self, next: &Self, i: int, item: Option<T>, before: ThreadView, after: ThreadView,
        front: Option<&MpOfferReceipt<T, S>>, receipt: Option<PartitionPoll<T, S>>,
    ) -> bool {
        &&& after.contains(before)
        &&& next.checkout_view().contains(self.checkout_view())
        &&& next.live_consumers().len() == self.live_consumers().len() == self.consumer_partitions().len()
        &&& forall |j: int| 0 <= j < self.live_consumers().len() && j != i ==>
            #[trigger] next.live_consumers()[j] == self.live_consumers()[j]
        &&& if 0 <= i < self.live_consumers().len() {
            &&& receipt matches Some(visit)
            &&& visit.before.contains(before)
            &&& visit.after == after
            &&& visit.observed(&self.live_consumers()[i], &next.live_consumers()[i], item, front)
            &&& (!C::MULTI ==> visit.before.contains(self.checkout_view()) && visit.after == next.checkout_view())
        } else {
            &&& receipt.is_none()
            &&& before == after
            &&& self.checkout_view() == next.checkout_view()
        }
    }

    pub open spec fn drained_partition(
        &self, next: &Self, i: int, limit: u64, result: Option<u64>, before: ThreadView, after: ThreadView,
        prefix: Option<MpPublications<T>>, batch: Option<PartitionBatch<T, S>>,
    ) -> bool {
        &&& after.contains(before)
        &&& next.checkout_view().contains(self.checkout_view())
        &&& next.live_consumers().len() == self.live_consumers().len() == self.consumer_partitions().len()
        &&& forall |j: int| 0 <= j < self.live_consumers().len() && j != i ==>
            #[trigger] next.live_consumers()[j] == self.live_consumers()[j]
        &&& if 0 <= i < self.live_consumers().len() {
            &&& batch matches Some(visit)
            &&& result matches Some(count)
            &&& visit.before.contains(before)
            &&& (C::MULTI ==> visit.before == before)
            &&& visit.after == after
            &&& visit.observed(&self.live_consumers()[i], &next.live_consumers()[i], limit, count, prefix)
            &&& (!C::MULTI ==> visit.before.contains(self.checkout_view()) && visit.after == next.checkout_view())
        } else {
            &&& batch.is_none()
            &&& before == after
            &&& self.checkout_view() == next.checkout_view()
        }
    }

    pub open spec fn polled_prefix(
        &self, next: &Self, visits: Seq<PollEvent<T, Consumer<T, C, S>>>,
        before: ThreadView, after: ThreadView, fronts: Option<&Map<int, MpOfferReceipt<T, S>>>,
        receipts: Map<int, PartitionPoll<T, S>>,
    ) -> bool {
        &&& after.contains(before)
        &&& next.checkout_view().contains(self.checkout_view())
        &&& next.live_consumers().len() == self.live_consumers().len() == self.consumer_partitions().len()
        &&& forall |j: int| visits.len() <= j < self.live_consumers().len() ==>
            #[trigger] next.live_consumers()[j] == self.live_consumers()[j]
        &&& forall |i: int| #[trigger] receipts.contains_key(i) == (0 <= i < visits.len())
        &&& forall |i: int| 0 <= i < visits.len() ==> {
            let visit = #[trigger] receipts[i];
            &&& visit.before.contains(before)
            &&& (i > 0 ==> visit.before.contains(receipts[i-1].after))
            &&& after.contains(visit.after)
            &&& visit.observed(&self.live_consumers()[i], &next.live_consumers()[i], visits[i].2, entry(fronts, i))
            &&& (!C::MULTI ==> visit.before.contains(self.checkout_view()))
        }
        &&& (visits.len() > 0 ==> receipts[visits.len()-1].after == after)
        &&& (!C::MULTI && visits.len() > 0 ==> next.checkout_view() == after)
    }
}

impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Single, S> {
    #[inline]
    fn poll_selected(
        &mut self,
        index: usize,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> ((result, observation, receipt): TargetedPoll<T, Consumer<T, Single, S>, S>)
        requires
            index < old(self).consumer_partitions().len() ==> old(self).visible_entry(index as int, front, old(view)@),
            old(self).checked_out(),
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
        ensures
            old(self).polled_partition(final(self), index as int, result, old(view)@, final(view)@, front, receipt@),
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + poll_effect(observation@),
            selected_poll(old(self).consumer_partitions(), index, result, observation@),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
    {
        proof {
            Single::requires_exclusive_ownership();
            self.consumer_view();
            self.expose_views();
        }
        if index >= self.consumers.len() {
            proof { ThreadView::contains_refl(self._views.1@@); }
            proof { ThreadView::contains_refl(view@); }
            return (None, Ghost(None), Tracked(None));
        }
        let ghost prior_consumers = self.consumers@;
        let ghost before_view = self._views.1@@;
        let ghost canonical = self._initial@[index as int];
        proof { assert(self.consumer_partitions().contains(canonical)); }
        proof {
            let tracked active = self._views.1.borrow_mut();
            *active = active.join(*view);
            let handle = &prior_consumers[index as int];
            if handle.spsc_attached_at(before_view) {
                handle.spsc_attached_later(before_view, active@);
            }
            if handle.mp_attached_at(before_view) {
                handle.mp_attached_later(before_view, active@);
            }
            if let Some(offer) = front {
                offer.visible_later(handle, view@, active@);
            }
        }
        let ghost entered = self._views.1@@;
        let (result, Ghost(polled), Tracked(receipt)) = poll_single(
            &mut self.consumers[index],
            Ghost(canonical),
            Tracked(self._views.1.borrow_mut()),
            Tracked(front),
            Tracked(&mut *history),
        );
        proof {
            self.consumer_view();
            self.expose_views();
            let after_view = self._views.1@@;
            ThreadView::contains_trans(after_view, entered, before_view);
            ThreadView::contains_trans(after_view, entered, view@);
            *view = *self._views.1.borrow();
            assert forall|i: int| 0 <= i < self.consumers@.len() implies {
                &&& (#[trigger] self.consumers@[i]).same_handle_as(&self._initial@[i])
                &&& self.consumers@[i].requested_bounded_capacity().is_none()
                &&& self._initial@[i].requested_bounded_capacity().is_none()
                &&& (Single::MULTI ==> self.consumers@[i] == self._initial@[i])
                &&& (!Single::MULTI ==> (self.consumers@[i].spsc_attached_at(after_view)
                    || self.consumers@[i].mp_attached_at(after_view)))
            } by {
                if i != index as int {
                    assert(self.consumers@[i] == prior_consumers[i]);
                    if self.consumers@[i].spsc_attached_at(before_view) {
                        self.consumers@[i].spsc_attached_later(before_view, after_view);
                    } else {
                        self.consumers@[i].mp_attached_later(before_view, after_view);
                    }
                }
            };
            assert forall|i: int|
                #![trigger self.consumer_partitions()[i]]
                #![trigger self.acquired_views().dom().contains(i)]
                0 <= i < self.consumer_partitions().len() implies
                self.acquired_views().dom().contains(i)
                    && self.checkout_view().contains(self.acquired_views()[i]@)
                    && (Single::MULTI ==> self.consumer_partitions()[i].shared_handle())
                    && (!Single::MULTI ==> self.consumer_partitions()[i].droppable(self.acquired_views()[i]@)) by {
                assert(old(self).consumer_partitions()[i] == self.consumer_partitions()[i]);
                ThreadView::contains_trans(after_view, before_view, self.acquired_views()[i]@);
            };
        }
        (result, Ghost(Some((index, polled.0, polled.1))), Tracked(Some(receipt)))
    }

    #[inline]
    fn poll_in_order(
        &mut self,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(fronts): Tracked<Option<&Map<int, MpOfferReceipt<T, S>>>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> ((result, visits, receipts): ScannedPoll<T, Consumer<T, Single, S>, S>)
        requires
            old(self).visible_entries(fronts, old(view)@),
            old(self).checked_out(),
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
        ensures
            old(self).polled_prefix(final(self), visits@, old(view)@, final(view)@, fronts, receipts@),
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + poll_effects(visits@),
            first_poll(old(self).consumer_partitions(), result, visits@),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
    {
        // Scanning appends the already proved visit without inspecting its internal protocol.
        hide(PartitionPoll::observed);
        proof {
            Single::requires_exclusive_ownership();
            self.consumer_view();
            self.expose_views();
            ThreadView::contains_refl(self._views.1@@);
        }
        proof {
            ThreadView::contains_refl(view@);
            ThreadView::contains_refl(self.checkout_view());
        }
        let tracked mut receipts = Map::<int, PartitionPoll<T, S>>::tracked_empty();
        let ghost prior = history.events();
        let ghost identity = self.dispatch_identity();
        let ghost configured = self.consumer_partitions();
        let ghost orig_view = self.checkout_view();
        let ghost mut visits = Seq::<PollEvent<T, Consumer<T, Single, S>>>::empty();
        let len = self.consumers.len();
        let mut index = 0;
        while index < len
            invariant
                self.checked_out(),
                old(self).visible_entries(fronts, old(view)@),
                old(self).polled_prefix(self, visits, old(view)@, view@, fronts, receipts),
                orig_view == old(self).checkout_view(),
                self.checkout_view().contains(orig_view),
                index == visits.len() <= len,
                len == configured.len(),
                self.dispatch_identity() == identity,
                identity == old(self).dispatch_identity(),
                history.matches(identity, configured),
                history.matches(old(history).identity(), old(history).handles()),
                prior == old(history).events(),
                history.events() == prior + poll_effects(visits),
                self.consumer_partitions() == configured,
                configured == old(self).consumer_partitions(),
                forall|i: int| 0 <= i < visits.len() ==> {
                    let visit = #[trigger] visits[i];
                    visit == (i as usize, configured[i], None)
                },
            decreases len - index,
        {
            proof { Single::requires_exclusive_ownership(); }
            let ghost prior_handles = self.live_consumers();
            let ghost prior_seen = view@;
            let ghost prior_checkout = self.checkout_view();
            let tracked front = if entry(fronts, index as int).is_some() {
                let tracked offer = fronts.tracked_unwrap().tracked_borrow(index as int);
                let handle = &prior_handles[index as int];
                offer.visible_later(handle, old(view)@, prior_seen);
                handle.mp_attached_later(old(self).checkout_view(), prior_checkout);
                Some(offer)
            } else {
                None
            };
            let (result, Ghost(observation), Tracked(receipt)) = self.poll_selected(
                index, Tracked(&mut *view), Tracked(front), Tracked(&mut *history),
            );
            proof {
                ThreadView::contains_trans(self.checkout_view(), prior_checkout, orig_view);
                let prior_visits = visits;
                let ghost prior_reads = receipts;
                receipts.tracked_insert(index as int, receipt.tracked_unwrap());
                visits = visits.push(observation.unwrap());
                assert(poll_effects(visits) =~= poll_effects(prior_visits) + poll_effect(observation));
                assert(history.events() =~= prior + poll_effects(visits));
                ThreadView::contains_refl(view@);
                ThreadView::contains_trans(view@, prior_seen, old(view)@);
                ThreadView::contains_trans(receipts[index as int].before, prior_seen, old(view)@);
                ThreadView::contains_trans(receipts[index as int].before, prior_checkout, old(self).checkout_view());
                assert forall |i: int| 0 <= i < prior_visits.len() implies
                    view@.contains(#[trigger] receipts[i].after) by {
                    ThreadView::contains_trans(view@, prior_seen, prior_reads[i].after);
                }
                assert(old(self).polled_prefix(self, visits, old(view)@, view@, fronts, receipts));
            }
            if result.is_some() {
                proof { assert(history.matches(old(history).identity(), old(history).handles())); }
                return (result, Ghost(visits), Tracked(receipts));
            }
            index += 1;
        }
        (None, Ghost(visits), Tracked(receipts))
    }

    pub open spec fn submitted_prefix(prefix: Option<&MpPublications<T>>) -> Option<MpPublications<T>> {
        if let Some(pubs) = prefix { Some(*pubs) } else { None }
    }

    #[inline]
    #[allow(clippy::too_many_arguments, reason = "the drain view, publication prefix and checkout rights are erased")]
    fn drain_target<C, F>(
        &mut self,
        index: usize,
        mut consume: C,
        mut stop: Option<F>,
        limit: u64,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(prefix): Tracked<Option<&MpPublications<T>>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> ((result, observation, batch): TargetedDrain<T, S, Consumer<T, Single, S>, C, F>)
        where C: FnMut(T), F: FnMut(&T) -> bool,
        requires
            old(self).checked_out(),
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
            limit > 0 && index < old(self).consumer_partitions().len() ==> callbacks_ready::<T, C, F>(consume, stop),
        ensures
            old(self).drained_partition(final(self), index as int, limit, result, old(view)@, final(view)@,
                Self::submitted_prefix(prefix), batch@),
            batch@ matches Some(visit) ==> visit.delivered(consume) && visit.tested(stop),
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + drain_effect(observation@.visits()),
            selected_drain(old(self).consumer_partitions(), index, limit, result, observation@.visits()),
            targeted_callback(&observation@, (consume, stop)),
            same_predicate_mode(&observation@),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
    {
        proof {
            Single::requires_exclusive_ownership();
            self.consumer_view();
            self.expose_views();
        }
        let tracked mut callbacks = CallbackHistory::start((consume, stop));
        if index >= self.consumers.len() {
            proof { ThreadView::contains_refl(self._views.1@@); }
            let tracked receipt = callbacks.finish(None);
            proof { ThreadView::contains_refl(view@); }
            return (None, Tracked(receipt), Tracked(None));
        }
        let ghost prior_consumers = self.consumers@;
        let ghost before_view = self._views.1@@;
        let ghost canonical = self._initial@[index as int];
        proof { assert(self.consumer_partitions().contains(canonical)); }
        proof {
            let tracked active = self._views.1.borrow_mut();
            *active = active.join(*view);
            let handle = &prior_consumers[index as int];
            if handle.spsc_attached_at(before_view) {
                handle.spsc_attached_later(before_view, active@);
            }
            if handle.mp_attached_at(before_view) {
                handle.mp_attached_later(before_view, active@);
            }
        }
        let ghost entered = self._views.1@@;
        let (count, Ghost(event), Tracked(batch)) = drain_single(
            &mut self.consumers[index],
            Ghost(canonical),
            &(), Tracked(&mut Payment { value: None }),
            &mut consume,
            &mut stop,
            limit,
            Tracked(self._views.1.borrow_mut()),
            Tracked(prefix), Tracked(&mut *history),
            Tracked(&mut callbacks),
        );
        let tracked receipt = callbacks.finish(Some((index, event)));
        proof {
            self.consumer_view();
            self.expose_views();
            let after_view = self._views.1@@;
            ThreadView::contains_trans(after_view, entered, before_view);
            ThreadView::contains_trans(after_view, entered, view@);
            *view = *self._views.1.borrow();
            assert forall|i: int| 0 <= i < self.consumers@.len() implies {
                &&& (#[trigger] self.consumers@[i]).same_handle_as(&self._initial@[i])
                &&& self.consumers@[i].requested_bounded_capacity().is_none()
                &&& self._initial@[i].requested_bounded_capacity().is_none()
                &&& (Single::MULTI ==> self.consumers@[i] == self._initial@[i])
                &&& (!Single::MULTI ==> (self.consumers@[i].spsc_attached_at(after_view)
                    || self.consumers@[i].mp_attached_at(after_view)))
            } by {
                if i != index as int {
                    assert(self.consumers@[i] == prior_consumers[i]);
                    if self.consumers@[i].spsc_attached_at(before_view) {
                        self.consumers@[i].spsc_attached_later(before_view, after_view);
                    } else {
                        self.consumers@[i].mp_attached_later(before_view, after_view);
                    }
                }
            };
            assert forall|i: int|
                #![trigger self.consumer_partitions()[i]]
                #![trigger self.acquired_views().dom().contains(i)]
                0 <= i < self.consumer_partitions().len() implies
                self.acquired_views().dom().contains(i)
                    && self.checkout_view().contains(self.acquired_views()[i]@)
                    && (Single::MULTI ==> self.consumer_partitions()[i].shared_handle())
                    && (!Single::MULTI ==> self.consumer_partitions()[i].droppable(self.acquired_views()[i]@)) by {
                assert(old(self).consumer_partitions()[i] == self.consumer_partitions()[i]);
                ThreadView::contains_trans(after_view, before_view, self.acquired_views()[i]@);
            };
        }
        (Some(count), Tracked(receipt), Tracked(Some(batch)))
    }
}

impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Multi, S> {
    /// Ordinary shared consumers use neither a reservation nor an explicit pass.
    pub open spec fn poll_access(
        &self, idle: Option<Map<int, McIdle>>, extra: Option<&Map<int, &Checkout>>,
    ) -> bool {
        &&& self.handles_ready()
        &&& if let Some(rights) = idle {
            extra.is_none() && self.reserved(rights)
        } else if let Some(passes) = extra {
            forall |i: int| 0 <= i < self.consumer_partitions().len() ==>
                passes.contains_key(i) && (#[trigger] self.consumer_partitions()[i]).permits_shared(Some(passes[i]))
        } else {
            self.checked_out()
        }
    }

    pub open spec fn returned_partition(
        &self, idle: Option<Map<int, McIdle>>, next: Option<Map<int, McIdle>>,
        extra: Option<&Map<int, &Checkout>>, i: int, item: Option<T>, receipt: Option<PartitionPoll<T, S>>,
    ) -> bool {
        &&& self.poll_access(next, extra)
        &&& next.is_some() == idle.is_some()
        &&& (idle matches Some(before) ==> {
            let after = next.unwrap();
            &&& forall |j: int| 0 <= j < self.consumer_partitions().len() && j != i ==>
                #[trigger] after[j] == before[j]
            &&& if 0 <= i < self.consumer_partitions().len() {
                &&& receipt matches Some(visit)
                &&& visit.read matches Some(read)
                &&& !read.busy() && read.position() == Some(before[i].published())
                &&& after[i].published() == before[i].published() + (if item.is_some() { 1int } else { 0int })
            } else { after == before }
        })
    }

    pub open spec fn returned_batch(
        &self, idle: Option<Map<int, McIdle>>, next: Option<Map<int, McIdle>>,
        extra: Option<&Map<int, &Checkout>>, i: int, batch: Option<PartitionBatch<T, S>>,
    ) -> bool {
        &&& self.poll_access(next, extra)
        &&& next.is_some() == idle.is_some()
        &&& (idle matches Some(before) ==> {
            let after = next.unwrap();
            &&& forall |j: int| 0 <= j < self.consumer_partitions().len() && j != i ==>
                #[trigger] after[j] == before[j]
            &&& if 0 <= i < self.consumer_partitions().len() {
                &&& batch matches Some(visit)
                &&& visit.reserved(&self.consumer_partitions()[i], before[i], after[i])
            } else { after == before }
        })
    }

    pub open spec fn returned_prefix(
        &self, idle: Option<Map<int, McIdle>>, next: Option<Map<int, McIdle>>,
        extra: Option<&Map<int, &Checkout>>, visits: Seq<PollEvent<T, Consumer<T, Multi, S>>>,
        receipts: Map<int, PartitionPoll<T, S>>,
    ) -> bool {
        &&& self.poll_access(next, extra)
        &&& next.is_some() == idle.is_some()
        &&& (idle matches Some(before) ==> {
            let after = next.unwrap();
            &&& forall |j: int| visits.len() <= j < self.consumer_partitions().len() ==>
                #[trigger] after[j] == before[j]
            &&& forall |i: int| 0 <= i < visits.len() ==> {
                &&& (#[trigger] receipts[i]).read matches Some(read)
                &&& !read.busy() && read.position() == Some(before[i].published())
                &&& after[i].published() == before[i].published()
                    + (if visits[i].2.is_some() { 1int } else { 0int })
            }
        })
    }

    /// A poll replaces the right of the visited partition only. Every later
    /// partition still has its starting right, even when this call wins.
    proof fn extend_returned_prefix(
        &self, idle: Option<Map<int, McIdle>>, prior: Option<Map<int, McIdle>>,
        next: Option<Map<int, McIdle>>, extra: Option<&Map<int, &Checkout>>,
        visits: Seq<PollEvent<T, Consumer<T, Multi, S>>>, receipts: Map<int, PartitionPoll<T, S>>,
        event: PollEvent<T, Consumer<T, Multi, S>>, receipt: PartitionPoll<T, S>,
    )
        requires
            visits.len() < self.consumer_partitions().len(),
            self.returned_prefix(idle, prior, extra, visits, receipts),
            self.returned_partition(prior, next, extra, visits.len() as int, event.2, Some(receipt)),
        ensures
            self.returned_prefix(idle, next, extra, visits.push(event),
                receipts.insert(visits.len() as int, receipt)),
    {
        if idle.is_some() {
            let i = visits.len() as int;
            assert(prior.unwrap()[i] == idle.unwrap()[i]);
            assert forall |j: int| 0 <= j < i implies
                #[trigger] next.unwrap()[j] == prior.unwrap()[j] by {};
        }
    }

    #[inline]
    fn poll_selected(
        &self,
        index: usize,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>,
        Tracked(extra): Tracked<Option<&Map<int, &Checkout>>>,
        Tracked(idle): Tracked<Option<Map<int, McIdle>>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    ) -> ((result, observation, receipt, next): ReservedPoll<T, S>)
        requires
            index < self.consumer_partitions().len() ==> self.visible_entry(index as int, front, old(view)@),
            self.poll_access(idle, extra),
            old(history).matches(self.dispatch_identity(), self.consumer_partitions()),
        ensures
            self.returned_partition(idle, next@, extra, index as int, result, receipt@),
            self.polled_partition(self, index as int, result, old(view)@, final(view)@, front, receipt@),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + poll_effect(observation@),
            selected_poll(self.consumer_partitions(), index, result, observation@),
    {
        proof {
            Multi::permits_shared_ownership();
            self.consumer_view();
        }
        if index >= self.consumers.len() {
            proof { ThreadView::contains_refl(view@); }
            return (None, Ghost(None), Tracked(None), Tracked(idle));
        }
        proof {
            assert(self.consumers@[index as int] == self.consumer_partitions()[index as int]);
            assert(self.consumer_partitions().contains(self.consumers@[index as int]));
        }
        proof { ThreadView::contains_refl(self.checkout_view()); }
        let tracked pass = if extra.is_some() {
            Some(*extra.tracked_unwrap().tracked_borrow(index as int))
        } else { None };
        let tracked mut rights = idle;
        let tracked token = if rights.is_some() {
            Some(rights.tracked_borrow_mut().tracked_remove(index as int))
        } else { None };
        let (result, Ghost(polled), Tracked(receipt), Tracked(returned)) = poll_multi(
            &self.consumers[index], Tracked(view), Tracked(front), Tracked(pass), Tracked(token), Tracked(&mut *history),
        );
        proof {
            if rights.is_some() {
                rights.tracked_borrow_mut().tracked_insert(index as int, returned.tracked_unwrap());
            }
        }
        (result, Ghost(Some((index, polled.0, polled.1))), Tracked(Some(receipt)), Tracked(rights))
    }

    /// The next read starts after every earlier read in this scan.
    /// Extending the history keeps each earlier visit and its original front.
    proof fn extend_polled_prefix(
        &self, visits: Seq<PollEvent<T, Consumer<T, Multi, S>>>,
        before: ThreadView, prior: ThreadView, after: ThreadView,
        fronts: Option<&Map<int, MpOfferReceipt<T, S>>>, receipts: Map<int, PartitionPoll<T, S>>,
        event: PollEvent<T, Consumer<T, Multi, S>>, receipt: PartitionPoll<T, S>,
    )
        requires
            visits.len() < self.consumer_partitions().len(),
            self.polled_prefix(self, visits, before, prior, fronts, receipts),
            self.polled_partition(self, visits.len() as int, event.2, prior, after,
                entry(fronts, visits.len() as int), Some(receipt)),
        ensures
            after.contains(before),
            self.polled_prefix(self, visits.push(event), before, after, fronts,
                receipts.insert(visits.len() as int, receipt)),
    {
        hide(PartitionPoll::observed);
        ThreadView::contains_refl(after);
        ThreadView::contains_trans(after, prior, before);
        ThreadView::contains_trans(receipt.before, prior, before);
        let extended = receipts.insert(visits.len() as int, receipt);
        assert forall |i: int| 0 <= i < visits.len() implies
            after.contains(#[trigger] extended[i].after) by {
            ThreadView::contains_trans(after, prior, receipts[i].after);
        }
    }

    #[inline]
    fn poll_in_order(
        &self,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(fronts): Tracked<Option<&Map<int, MpOfferReceipt<T, S>>>>,
        Tracked(extra): Tracked<Option<&Map<int, &Checkout>>>,
        Tracked(idle): Tracked<Option<Map<int, McIdle>>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    ) -> ((result, visits, receipts, next): ReservedScan<T, S>)
        requires
            self.visible_entries(fronts, old(view)@),
            self.poll_access(idle, extra),
            old(history).matches(self.dispatch_identity(), self.consumer_partitions()),
        ensures
            self.returned_prefix(idle, next@, extra, visits@, receipts@),
            self.polled_prefix(self, visits@, old(view)@, final(view)@, fronts, receipts@),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + poll_effects(visits@),
            first_poll(self.consumer_partitions(), result, visits@),
    {
        // Scanning appends the already proved visit without inspecting its internal protocol.
        hide(PartitionPoll::observed);
        hide(PartitionedConsumer::returned_prefix);
        hide(PartitionedConsumer::polled_prefix);
        proof {
            Multi::permits_shared_ownership();
            self.consumer_view();
        }
        proof {
            ThreadView::contains_refl(view@);
            ThreadView::contains_refl(self.checkout_view());
        }
        let tracked mut rights = idle;
        let tracked mut receipts = Map::<int, PartitionPoll<T, S>>::tracked_empty();
        let ghost prior = history.events();
        let ghost identity = self.dispatch_identity();
        let ghost configured = self.consumer_partitions();
        let ghost mut visits = Seq::<PollEvent<T, Consumer<T, Multi, S>>>::empty();
        proof {
            assert(self.polled_prefix(self, visits, old(view)@, view@, fronts, receipts)) by {
                reveal(PartitionedConsumer::polled_prefix);
            }
            assert(self.returned_prefix(idle, rights, extra, visits, receipts)) by {
                reveal(PartitionedConsumer::returned_prefix);
            }
        }
        let len = self.consumers.len();
        let mut index = 0;
        while index < len
            invariant
                self.returned_prefix(idle, rights, extra, visits, receipts),
                self.poll_access(rights, extra),
                self.visible_entries(fronts, old(view)@),
                view@.contains(old(view)@),
                self.polled_prefix(self, visits, old(view)@, view@, fronts, receipts),
                index == visits.len() <= len,
                len == configured.len(),
                self.dispatch_identity() == identity,
                history.matches(identity, configured),
                history.matches(old(history).identity(), old(history).handles()),
                prior == old(history).events(),
                history.events() == prior + poll_effects(visits),
                self.consumer_partitions() == configured,
                forall|i: int| 0 <= i < visits.len() ==> {
                    let visit = #[trigger] visits[i];
                    visit == (i as usize, configured[i], None)
                },
            decreases len - index,
        {
            let ghost prior_rights = rights;
            let ghost prior_handles = self.live_consumers();
            let ghost prior_seen = view@;
            let tracked front = if entry(fronts, index as int).is_some() {
                let tracked offer = fronts.tracked_unwrap().tracked_borrow(index as int);
                let handle = &prior_handles[index as int];
                offer.visible_later(handle, old(view)@, prior_seen);
                Some(offer)
            } else {
                None
            };
            let (result, Ghost(observation), Tracked(receipt), Tracked(next)) = self.poll_selected(
                index, Tracked(&mut *view), Tracked(front), Tracked(extra), Tracked(rights), Tracked(&mut *history),
            );
            proof {
                self.extend_polled_prefix(
                    visits, old(view)@, prior_seen, view@, fronts, receipts, observation.unwrap(), receipt.unwrap(),
                );
                self.extend_returned_prefix(
                    idle, prior_rights, next, extra, visits, receipts, observation.unwrap(), receipt.unwrap(),
                );
                rights = next;
                let prior_visits = visits;
                receipts.tracked_insert(index as int, receipt.tracked_unwrap());
                visits = visits.push(observation.unwrap());
                assert(poll_effects(visits) =~= poll_effects(prior_visits) + poll_effect(observation));
                assert(history.events() =~= prior + poll_effects(visits));
                assert(self.polled_prefix(self, visits, old(view)@, view@, fronts, receipts));
                assert(self.returned_prefix(idle, rights, extra, visits, receipts));
            }
            if result.is_some() {
                proof { assert(history.matches(old(history).identity(), old(history).handles())); }
                return (result, Ghost(visits), Tracked(receipts), Tracked(rights));
            }
            index += 1;
        }
        (None, Ghost(visits), Tracked(receipts), Tracked(rights))
    }

    pub open spec fn submitted_prefix(prefix: Option<MpPublications<T>>) -> Option<MpPublications<T>> {
        prefix
    }

    #[inline]
    #[allow(clippy::too_many_arguments, reason = "the drain view, publication prefix and checkout rights are erased")]
    fn drain_target<C, F>(
        &self,
        index: usize,
        mut consume: C,
        mut stop: Option<F>,
        limit: u64,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(prefix): Tracked<Option<MpPublications<T>>>,
        Tracked(extra): Tracked<Option<&Map<int, &Checkout>>>,
        Tracked(idle): Tracked<Option<Map<int, McIdle>>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    ) -> ((result, observation, batch, next): ReservedDrain<T, S, Consumer<T, Multi, S>, C, F>)
        where C: FnMut(T), F: FnMut(&T) -> bool,
        requires
            self.poll_access(idle, extra),
            old(history).matches(self.dispatch_identity(), self.consumer_partitions()),
            limit > 0 && index < self.consumer_partitions().len() ==> callbacks_ready::<T, C, F>(consume, stop),
        ensures
            self.drained_partition(self, index as int, limit, result, old(view)@, final(view)@,
                prefix, batch@),
            batch@ matches Some(visit) ==> visit.delivered(consume) && visit.tested(stop),
            self.returned_batch(idle, next@, extra, index as int, batch@),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + drain_effect(observation@.visits()),
            selected_drain(self.consumer_partitions(), index, limit, result, observation@.visits()),
            targeted_callback(&observation@, (consume, stop)),
            same_predicate_mode(&observation@),
    {
        proof {
            Multi::permits_shared_ownership();
            self.consumer_view();
        }
        let tracked mut callbacks = CallbackHistory::start((consume, stop));
        if index >= self.consumers.len() {
            let tracked receipt = callbacks.finish(None);
            proof {
                ThreadView::contains_refl(view@);
                ThreadView::contains_refl(self.checkout_view());
            }
            return (None, Tracked(receipt), Tracked(None), Tracked(idle));
        }
        proof {
            assert(self.consumers@[index as int] == self.consumer_partitions()[index as int]);
            assert(self.consumer_partitions().contains(self.consumers@[index as int]));
        }
        proof { ThreadView::contains_refl(self.checkout_view()); }
        let tracked pass = if extra.is_some() {
            Some(*extra.tracked_unwrap().tracked_borrow(index as int))
        } else { None };
        let tracked mut rights = idle;
        let tracked token = if rights.is_some() {
            Some(rights.tracked_borrow_mut().tracked_remove(index as int))
        } else { None };
        let (count, Ghost(event), Tracked(batch), Tracked(returned)) = drain_multi(
            &self.consumers[index],
            &mut consume,
            &mut stop,
            limit,
            false,
            Tracked(view), Tracked(pass), Tracked(token), Tracked(prefix),
            Tracked(&mut *history),
            Tracked(&mut callbacks),
        );
        let tracked receipt = callbacks.finish(Some((index, event)));
        proof {
            if rights.is_some() {
                rights.tracked_borrow_mut().tracked_insert(index as int, returned.tracked_unwrap());
            }
        }
        (Some(count), Tracked(receipt), Tracked(Some(batch)), Tracked(rights))
    }
}

} // verus!

macro_rules! partition_access {
    ($role:ty, $recv:ty, $initial:ident, $after:ident, $access:ident, $prefix:ty
        $(, $idle:ident : $right:ty, $extra:ident, $next:ident)?) => {
        #[verus_verify]
        impl<T, S: SlotStorage<T>> PartitionedConsumer<T, $role, S> {
            /// Removes the partition's first item if it is available. Returns `None` if the
            /// partition is absent, its front item is unavailable, or its consumer claim is refused.
            #[verus_spec(result =>
                with Tracked(view): Tracked<&mut ViewSeen>,
                    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>,
                    Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>
                    $(, Tracked($extra): Tracked<Option<&Map<int, &Checkout>>>,
                        Tracked($idle): Tracked<$right>)?
                -> out: (Ghost<Option<PollEvent<T, Consumer<T, $role, S>>>>, Tracked<Option<PartitionPoll<T, S>>> $(, Tracked<$right>)?)
                requires
                    partition >= $initial(self).consumer_partitions().len() ||
                        $initial(self).visible_entry(partition as int, front, old(view)@),
                    $initial(self).$access($($idle, $extra)?),
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                ensures
                    $($initial(self).returned_partition($idle, out.2@, $extra, partition as int, result, out.1@),)?
                    $initial(self).polled_partition($after(self), partition as int, result, old(view)@, final(view)@, front, out.1@),
                    !$initial(self).checked_out() || $after(self).checked_out(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + poll_effect(out.0@),
                    selected_poll($initial(self).consumer_partitions(), partition, result, out.0@),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                opens_invariants any
            )]
            #[inline]
            pub fn poll_partition(self: $recv, partition: usize) -> Option<T> {
                let (result, _observation, _read $(, $next)?) = verus_exec_expr!(self.poll_selected(
                    partition, Tracked(view), Tracked(front), $(Tracked($extra), Tracked($idle),)? Tracked(history),
                ));
                proof_with! { |= (_observation, _read $(, $next)?) }
                result
            }

            /// Polls partitions in order and returns the first item taken.
            #[verus_spec(result =>
                with Tracked(view): Tracked<&mut ViewSeen>,
                    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>,
                    Tracked(fronts): Tracked<Option<&Map<int, MpOfferReceipt<T, S>>>>
                    $(, Tracked($extra): Tracked<Option<&Map<int, &Checkout>>>,
                        Tracked($idle): Tracked<$right>)?
                -> out: (Ghost<Seq<PollEvent<T, Consumer<T, $role, S>>>>, Tracked<Map<int, PartitionPoll<T, S>>> $(, Tracked<$right>)?)
                requires
                    $initial(self).visible_entries(fronts, old(view)@),
                    $initial(self).$access($($idle, $extra)?),
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                ensures
                    $($initial(self).returned_prefix($idle, out.2@, $extra, out.0@, out.1@),)?
                    $initial(self).polled_prefix($after(self), out.0@, old(view)@, final(view)@, fronts, out.1@),
                    !$initial(self).checked_out() || $after(self).checked_out(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + poll_effects(out.0@),
                    first_poll($initial(self).consumer_partitions(), result, out.0@),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                opens_invariants any
            )]
            #[inline]
            pub fn poll(self: $recv) -> Option<T> {
                let (result, _visits, _reads $(, $next)?) = verus_exec_expr!(self.poll_in_order(
                    Tracked(view), Tracked(fronts), $(Tracked($extra), Tracked($idle),)? Tracked(history),
                ));
                proof_with! { |= (_visits, _reads $(, $next)?) }
                result
            }

            /// Hands up to `limit` items from the partition's available FIFO prefix to `consume`.
            /// Returns `None` for an absent partition. A present partition can return a short count
            /// if its front item is unavailable or its consumer claim is refused.
            #[verus_spec(result =>
                with Tracked(view): Tracked<&mut ViewSeen>,
                    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>,
                    Tracked(prefix): Tracked<$prefix>
                    $(, Tracked($extra): Tracked<Option<&Map<int, &Checkout>>>,
                        Tracked($idle): Tracked<$right>)?
                -> out: (Tracked<CheckedDrain<Consumer<T, $role, S>, C>>,
                    Tracked<Option<PartitionBatch<T, S>>> $(, Tracked<$right>)?)
                requires
                    $initial(self).$access($($idle, $extra)?),
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    limit == 0 || partition >= $initial(self).consumer_partitions().len() ||
                        (forall|value: T| #[trigger] call_requires(consume, (value,))),
                ensures
                    !$initial(self).checked_out() || $after(self).checked_out(),
                    $initial(self).drained_partition($after(self), partition as int, limit, result,
                        old(view)@, final(view)@, Self::submitted_prefix(prefix), out.1@),
                    $($initial(self).returned_batch($idle, out.2@, $extra, partition as int, out.1@),)?
                    out.1@.is_none() || out.1@.unwrap().delivered(consume) && out.1@.unwrap().stopped.is_none(),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effect(out.0@.visits()),
                    selected_drain($initial(self).consumer_partitions(), partition, limit, result, out.0@.visits()),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                    targeted_callback(&out.0@, consume),
                opens_invariants any
            )]
            #[inline]
            pub fn drain_partition<C: FnMut(T)>(self: $recv, partition: usize, consume: C, limit: u64)
                -> Option<u64>
            {
                let (result, _observation, _batch $(, $next)?) = verus_exec_expr!(self.drain_target(
                    partition, consume, no_stop(|_: &T| false), limit,
                    Tracked(view), Tracked(prefix), $(Tracked($extra), Tracked($idle),)? Tracked(history),
                ));
                proof_decl! { let tracked receipt = _observation.get().into_consumer(); }
                proof_with! { |= (Tracked(receipt), _batch $(, $next)?) }
                result
            }

            /// [`drain_partition`](Self::drain_partition) with a stop condition.
            #[verus_spec(result =>
                with Tracked(view): Tracked<&mut ViewSeen>,
                    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, $role, S>, T>>,
                    Tracked(prefix): Tracked<$prefix>
                    $(, Tracked($extra): Tracked<Option<&Map<int, &Checkout>>>,
                        Tracked($idle): Tracked<$right>)?
                -> out: (Tracked<CheckedDrain<Consumer<T, $role, S>, (C, Option<F>)>>,
                    Tracked<Option<PartitionBatch<T, S>>> $(, Tracked<$right>)?)
                requires
                    $initial(self).$access($($idle, $extra)?),
                    old(history).matches($initial(self).dispatch_identity(), $initial(self).consumer_partitions()),
                    limit == 0 || partition >= $initial(self).consumer_partitions().len() || callbacks_ready::<T, C, F>(consume, Some(stop)),
                ensures
                    !$initial(self).checked_out() || $after(self).checked_out(),
                    $initial(self).drained_partition($after(self), partition as int, limit, result,
                        old(view)@, final(view)@, Self::submitted_prefix(prefix), out.1@),
                    $($initial(self).returned_batch($idle, out.2@, $extra, partition as int, out.1@),)?
                    out.1@.is_none() || out.1@.unwrap().delivered(consume) && out.1@.unwrap().tested(Some(stop)),
                    $after(self).dispatch_identity() == $initial(self).dispatch_identity(),
                    final(history).matches(old(history).identity(), old(history).handles()),
                    final(history).events() == old(history).events() + drain_effect(out.0@.visits()),
                    selected_drain($initial(self).consumer_partitions(), partition, limit, result, out.0@.visits()),
                    targeted_callback(&out.0@, (consume, Some(stop))),
                    same_predicate_mode(&out.0@),
                    $after(self).consumer_partitions() == $initial(self).consumer_partitions(),
                opens_invariants any
            )]
            #[inline]
            pub fn drain_partition_while<C, F>(self: $recv, partition: usize, consume: C, stop: F, limit: u64)
                -> Option<u64>
                where C: FnMut(T), F: FnMut(&T) -> bool,
            {
                let (result, _observation, _batch $(, $next)?) = verus_exec_expr!(self.drain_target(
                    partition, consume, Some(stop), limit,
                    Tracked(view), Tracked(prefix), $(Tracked($extra), Tracked($idle),)? Tracked(history),
                ));
                proof_with! { |= (_observation, _batch $(, $next)?) }
                result
            }
        }
    };
}

partition_access!(
    Single,
    &mut Self,
    old,
    final,
    checked_out,
    Option<&MpPublications<T>>
);
partition_access!(Multi, &Self, current, current, poll_access, Option<MpPublications<T>>, idle: Option<Map<int, McIdle>>, extra, _next);
