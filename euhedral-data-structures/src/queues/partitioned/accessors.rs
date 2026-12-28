// verus: proven
use super::super::queue::consumer_claims::{ClearObservation, ClearReceipt, clear_all};
#[cfg(verus_keep_ghost)]
use super::super::queue::consumer_claims::{attempted_claims, clear_observed};
#[cfg(verus_keep_ghost)]
use super::super::verus::callback_identity;
use super::drains::PartitionedConsumer;
#[cfg(verus_keep_ghost)]
use super::drains::current;
#[cfg(verus_keep_ghost)]
use super::targeted::entry;
#[cfg(verus_keep_ghost)]
use super::trusted::Dispatch;
use super::trusted::{DispatchHistory, clear_single, peek_multi, peek_multi_once, peek_single};
use super::{Consumer, Multi, Role, Single, SlotStorage};
use crate::queues::consumer_claim::{Checkout, McIdle};
use crate::queues::{MpOfferReceipt, PartitionPeek};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {

broadcast use group_thread_view_axioms;

broadcast proof fn spsc_consumer_attached_later<T, S: SlotStorage<T>>(
    c: Consumer<T, Single, S>,
    before: ThreadView,
    after: ThreadView,
)
    requires
        #[trigger] c.spsc_attached_at(before),
        #[trigger] after.contains(before),
    ensures
        c.spsc_attached_at(after),
{
    c.spsc_attached_later(before, after);
}

broadcast proof fn mp_consumer_attached_later<T, S: SlotStorage<T>>(
    c: Consumer<T, Single, S>,
    before: ThreadView,
    after: ThreadView,
)
    requires
        #[trigger] c.mp_attached_at(before),
        #[trigger] after.contains(before),
    ensures
        c.mp_attached_at(after),
{
    c.mp_attached_later(before, after);
}

impl<T, C: Role, S: SlotStorage<T>> PartitionedConsumer<T, C, S> {
    /// Moves the held consumer handles out in partition order.
    pub fn into_partitions(self) -> (consumers: Vec<Consumer<T, C, S>>)
        ensures
            consumers@ == self.live_consumers(),
            self.checked_out() ==> {
                &&& consumers@.len() == self.consumer_partitions().len()
                &&& (C::MULTI ==> consumers@ == self.consumer_partitions())
                &&& forall|i: int| 0 <= i < consumers@.len() ==> {
                    &&& (#[trigger] consumers@[i]).same_handle_as(&self.consumer_partitions()[i])
                    &&& consumers@[i].requested_bounded_capacity().is_none()
                    &&& (!C::MULTI ==> (consumers@[i].spsc_attached_at(self.checkout_view())
                        || consumers@[i].mp_attached_at(self.checkout_view())))
                }
            },
    {
        proof {
            self.consumer_view();
            self.expose_views();
            if self.checked_out() && C::MULTI {
                assert(self.consumers@ =~= self.consumer_partitions());
            }
        }
        self.consumers
    }

    pub closed spec fn dispatch_identity(&self) -> Loc {
        self._identity@.id()
    }

    pub closed spec fn consumer_partitions(&self) -> Seq<Consumer<T, C, S>> {
        if C::MULTI { self.consumers@ } else { self._initial@ }
    }

    pub closed spec fn live_consumers(&self) -> Seq<Consumer<T, C, S>> {
        self.consumers@
    }

    pub closed spec fn live_consumers_ready(&self) -> bool {
        &&& self.consumers@.len() == self._initial@.len()
        &&& forall|i: int| 0 <= i < self.consumers@.len() ==> {
            &&& (#[trigger] self.consumers@[i]).same_handle_as(&self._initial@[i])
            &&& self.consumers@[i].requested_bounded_capacity().is_none()
            &&& self._initial@[i].requested_bounded_capacity().is_none()
            &&& (C::MULTI ==> self.consumers@[i] == self._initial@[i])
            &&& (!C::MULTI ==> (self.consumers@[i].spsc_attached_at(self._views.1@@)
                || self.consumers@[i].mp_attached_at(self._views.1@@)))
        }
    }

    pub proof fn shared_consumers(&self)
        requires C::MULTI,
        ensures self.live_consumers() == self.consumer_partitions(),
    {}

    pub(super) proof fn consumer_view(&self)
        ensures
            self.consumer_partitions() == if C::MULTI { self.consumers@ } else { self._initial@ },
            self.live_consumers() == self.consumers@,
            self.dispatch_identity() == self._identity@.id(),
            self.live_consumers_ready() == (
                self.consumers@.len() == self._initial@.len()
                && forall|i: int| 0 <= i < self.consumers@.len() ==> {
                    &&& (#[trigger] self.consumers@[i]).same_handle_as(&self._initial@[i])
                    &&& self.consumers@[i].requested_bounded_capacity().is_none()
                    &&& self._initial@[i].requested_bounded_capacity().is_none()
                    &&& (C::MULTI ==> self.consumers@[i] == self._initial@[i])
                    &&& (!C::MULTI ==> (self.consumers@[i].spsc_attached_at(self._views.1@@)
                        || self.consumers@[i].mp_attached_at(self._views.1@@)))
                }
            ),
    {}
}

pub type Lookup<P> = (usize, P, bool);
pub type ReadObservation<P, T> = Option<(P, Option<T>)>;
pub type ScanObservation<P, T> = (Seq<Lookup<P>>, ReadObservation<P, T>);
#[allow(dead_code, reason = "used in erased proof specifications")]
pub type CallbackIdentity = int;
#[allow(dead_code, reason = "used in erased proof specifications")]
pub type CallbackObservation<P, R> = Option<(P, CallbackIdentity, Option<R>)>;
type ExactCallbackObservation<P, F, R> = Option<(P, F, Option<R>)>;
type PeekVisit<T, S> = (PartitionPeek<T, S>, Ghost<ThreadView>);
type ReadResult<'a, T, P, S> = (
    Option<&'a T>, Ghost<ReadObservation<P, T>>, Tracked<Option<PartitionPeek<T, S>>>,
);
type ScanResult<'a, T, P, S> = (
    Option<&'a T>, Ghost<ScanObservation<P, T>>,
    Tracked<Map<int, PeekVisit<T, S>>>, Tracked<Option<PartitionPeek<T, S>>>,
);
type PeekAccess<'a, 'b> = (Option<&'a Map<int, &'b Checkout>>, Option<Map<int, McIdle>>);
type CallbackResult<T, S, P, F, R> = (
    Option<R>, Ghost<ExactCallbackObservation<P, F, R>>,
    Tracked<Option<PartitionPeek<T, S>>>, Tracked<Option<Map<int, McIdle>>>,
);
type LookupResult<T, P, S> = (
    Option<usize>, Ghost<Seq<Lookup<P>>>, Tracked<Map<int, PeekVisit<T, S>>>,
);
type CallbackLookupResult<T, S, R, P, F> = (
    Option<R>, Ghost<(Seq<Lookup<P>>, F)>,
    Tracked<Map<int, PeekVisit<T, S>>>, Tracked<Option<Map<int, McIdle>>>,
);
type SingleHistory<T, S> = DispatchHistory<Consumer<T, Single, S>, T>;
type MultiHistory<T, S> = DispatchHistory<Consumer<T, Multi, S>, T>;
type ClearedPartitions<P> = ((), Ghost<Seq<P>>);

pub open spec fn selected_consumer<P>(consumers: Seq<P>, index: usize, selected: Option<P>) -> bool {
    if index < consumers.len() {
        selected == Some(consumers[index as int])
    } else {
        selected.is_none()
    }
}

pub open spec fn selected_clear<P>(
    consumers: Seq<P>, index: usize, selected: Option<P>, cleared: bool, can_contend: bool,
) -> bool {
    &&& selected_consumer(consumers, index, selected)
    &&& cleared ==> selected.is_some()
    &&& !can_contend ==> cleared == selected.is_some()
}

pub open spec fn clear_effect<P, T>(selected: Option<P>, cleared: bool) -> Seq<Dispatch<P, T>> {
    match selected {
        Some(handle) => seq![Dispatch::Clear { clear_handle: handle, clear_done: cleared }],
        None => Seq::empty(),
    }
}

pub open spec fn clear_effects<P, T>(selected: Seq<P>) -> Seq<Dispatch<P, T>> {
    selected.map_values(|handle: P| Dispatch::Clear { clear_handle: handle, clear_done: true })
}

pub open spec fn peek_observed<T, P>(value: Option<&T>, observation: ReadObservation<P, T>) -> bool {
    match observation {
        Some((_, sampled)) => match value {
            Some(item) => sampled == Some(*item),
            None => sampled.is_none(),
        },
        None => value.is_none(),
    }
}

pub open spec fn peek_consumer<P, T>(observation: ReadObservation<P, T>) -> Option<P> {
    match observation {
        Some((selected, _)) => Some(selected),
        None => None,
    }
}

pub open spec fn peek_effect<P, T>(observation: ReadObservation<P, T>) -> Seq<Dispatch<P, T>> {
    match observation {
        Some((handle, value)) => seq![Dispatch::Peek {
            peek_handle: handle,
            peek_result: value,
        }],
        None => Seq::empty(),
    }
}

proof fn peek_append_frame<P, T>(
    initial: Seq<Dispatch<P, T>>,
    previous: Seq<Dispatch<P, T>>,
    added: Seq<Dispatch<P, T>>,
)
    requires initial.len() <= previous.len(), previous.take(initial.len() as int) == initial,
    ensures
        (previous + added).take(initial.len() as int) == initial,
        (previous + added).skip(initial.len() as int) == previous.skip(initial.len() as int) + added,
{
    assert(previous =~= initial + previous.skip(initial.len() as int));
    assert((previous + added).take(initial.len() as int) =~= initial);
    assert((previous + added).skip(initial.len() as int) =~= previous.skip(initial.len() as int) + added);
}

pub open spec fn lookup_effect<P, T>(event: Dispatch<P, T>, selected: P, found: bool) -> bool {
    match event {
        Dispatch::Peek { peek_handle, peek_result } =>
            peek_handle == selected && peek_result.is_some() == found,
        _ => false,
    }
}

pub open spec fn lookup_effects<P, T>(lookups: Seq<Lookup<P>>, actions: Seq<Dispatch<P, T>>) -> bool {
    &&& actions.len() == lookups.len()
    &&& forall|i: int| 0 <= i < lookups.len() ==>
        lookup_effect(#[trigger] actions[i], lookups[i].1, lookups[i].2)
}

pub open spec fn read_scan_effect<P, T>(
    lookups: Seq<Lookup<P>>,
    read: ReadObservation<P, T>,
    actions: Seq<Dispatch<P, T>>,
) -> bool {
    &&& lookup_effects(lookups, actions.take(lookups.len() as int))
    &&& actions == actions.take(lookups.len() as int) + peek_effect(read)
}

pub open spec fn callback_effect<P, T, R>(
    observed: CallbackObservation<P, R>,
    actions: Seq<Dispatch<P, T>>,
) -> bool {
    match observed {
        Some((selected, _, result)) =>
            actions.len() == 1 && lookup_effect(actions[0], selected, result.is_some()),
        None => actions.len() == 0,
    }
}

pub open spec fn first_match<P>(consumers: Seq<P>, lookups: Seq<Lookup<P>>, found: bool) -> bool {
    &&& lookups.len() <= consumers.len()
    &&& if found { lookups.len() > 0 } else { lookups.len() == consumers.len() }
    &&& forall|i: int| 0 <= i < lookups.len() ==> {
        let lookup = #[trigger] lookups[i];
        lookup == (i as usize, consumers[i], i + 1 == lookups.len() && found)
    }
}

pub open spec fn lookup_consumer<P, R>(observation: CallbackObservation<P, R>) -> Option<P> {
    match observation {
        Some((selected, _, _)) => Some(selected),
        None => None,
    }
}

pub open spec fn observed_callback<P, F, R>(
    observation: CallbackObservation<P, R>,
    look: F,
    value: Option<R>,
) -> bool {
    match observation {
        Some((_, callback, result)) => callback == callback_identity(look) && result == value,
        None => value.is_none(),
    }
}

spec fn erase_callback<P, F, R>(
    observation: ExactCallbackObservation<P, F, R>,
) -> CallbackObservation<P, R> {
    match observation {
        Some((selected, callback, result)) => Some((selected, callback_identity(callback), result)),
        None => None,
    }
}

impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Single, S> {
    /// Preserves the queue identity needed to reuse a read after the live cursor changes.
    pub proof fn same_partition_consumer(&self, prior: &Self, i: int)
        requires
            self.checked_out(),
            prior.checked_out(),
            self.consumer_partitions() == prior.consumer_partitions(),
            0 <= i < self.consumer_partitions().len(),
        ensures
            self.live_consumers()[i].same_handle_as(&prior.live_consumers()[i]),
    {
        Single::requires_exclusive_ownership();
        self.consumer_view();
        prior.consumer_view();
        let canonical = &self.consumer_partitions()[i];
        prior.live_consumers()[i].same_handle_sym(canonical);
        self.live_consumers()[i].same_handle_trans(canonical, &prior.live_consumers()[i]);
    }

    pub open spec fn peeked_partition(
        &self, next: &Self, i: int, item: Option<T>, before: ThreadView,
        front: Option<&MpOfferReceipt<T, S>>, receipt: Option<PartitionPeek<T, S>>,
    ) -> bool {
        &&& next.checkout_view().contains(self.checkout_view())
        &&& next.live_consumers().len() == self.live_consumers().len() == self.consumer_partitions().len()
        &&& forall |j: int| 0 <= j < self.live_consumers().len() && j != i ==>
            #[trigger] next.live_consumers()[j] == self.live_consumers()[j]
        &&& if 0 <= i < self.live_consumers().len() {
            &&& receipt matches Some(visit)
            &&& visit.before.contains(before)
            &&& visit.before.contains(self.checkout_view())
            &&& visit.item == item
            &&& visit.observed(&self.live_consumers()[i], next.checkout_view(), front)
            &&& visit.retained(&self.live_consumers()[i], &next.live_consumers()[i])
            &&& (self.live_consumers()[i].spsc_attached_at(visit.before)
                ==> next.live_consumers()[i].spsc_attached_at(next.checkout_view()))
            &&& (self.live_consumers()[i].mp_attached_at(visit.before)
                ==> next.live_consumers()[i].mp_attached_at(next.checkout_view()))
        } else {
            &&& receipt.is_none()
            &&& self.checkout_view() == next.checkout_view()
        }
    }

    pub open spec fn peeked_prefix(
        &self, next: &Self, lookups: Seq<Lookup<Consumer<T, Single, S>>>, before: ThreadView,
        fronts: Option<&Map<int, MpOfferReceipt<T, S>>>, visits: Map<int, PeekVisit<T, S>>,
    ) -> bool {
        &&& next.checkout_view().contains(self.checkout_view())
        &&& next.live_consumers().len() == self.live_consumers().len() == self.consumer_partitions().len()
        &&& forall |j: int| lookups.len() <= j < self.live_consumers().len() ==>
            #[trigger] next.live_consumers()[j] == self.live_consumers()[j]
        &&& forall |i: int| #[trigger] visits.contains_key(i) == (0 <= i < lookups.len())
        &&& forall |i: int| 0 <= i < lookups.len() ==> {
            let visit = (#[trigger] visits[i]).0;
            &&& visit.before.contains(before)
            &&& visit.before.contains(self.checkout_view())
            &&& (i > 0 ==> visit.before.contains(visits[i-1].1@))
            &&& next.checkout_view().contains(visits[i].1@)
            &&& visit.item.is_some() == lookups[i].2
            &&& visit.observed(&self.live_consumers()[i], visits[i].1@, entry(fronts, i))
            &&& visit.retained(&self.live_consumers()[i], &next.live_consumers()[i])
        }
    }

    /// The first successful lookup parks the front. The second read borrows that same item.
    pub open spec fn revisited(
        &self, next: &Self, i: int, item: Option<T>, first: PeekVisit<T, S>,
        borrowed: PartitionPeek<T, S>,
    ) -> bool {
        &&& item.is_some() && first.0.item == item && borrowed.item == item
        &&& borrowed.before.contains(first.1@)
        &&& next.checkout_view().contains(borrowed.before)
        &&& borrowed.empty.is_none()
        &&& (first.0.spsc matches Some(pk) ==> {
            &&& next.live_consumers()[i].spsc_attached_at(next.checkout_view())
            &&& borrowed.read.is_none()
            &&& borrowed.spsc matches Some(again)
            &&& again.registry() == pk.registry() && again.ticket() == pk.ticket()
            &&& item == Some(again.item())
            &&& next.checkout_view().contains(again.published_view())
        })
        &&& (first.0.read matches Some(read) ==> {
            &&& next.live_consumers()[i].mp_attached_at(next.checkout_view())
            &&& borrowed.spsc.is_none()
            &&& borrowed.read matches Some(again)
            &&& again.issued_for(&self.live_consumers()[i], borrowed.before, next.checkout_view())
            &&& again.position() == read.position() && again.item() == item
            &&& !again.busy() && !again.unavailable()
        })
    }

    // Establish the frame before lending the winner to the caller.
    proof fn repeat_winner(
        &self, held: &Self, i: int, lookups: Seq<Lookup<Consumer<T, Single, S>>>,
        before: ThreadView, fronts: Option<&Map<int, MpOfferReceipt<T, S>>>,
        visits: Map<int, PeekVisit<T, S>>,
    )
        requires
            0 <= i < self.consumer_partitions().len(),
            self.checked_out(),
            held.checked_out(),
            self.consumer_partitions() == held.consumer_partitions(),
            i + 1 == lookups.len(),
            lookups[i].2,
            self.peeked_prefix(held, lookups, before, fronts, visits),
            visits[i].1@ == held.checkout_view(),
            self.live_consumers()[i].spsc_attached_at(visits[i].0.before)
                ==> held.live_consumers()[i].spsc_attached_at(held.checkout_view()),
            self.live_consumers()[i].mp_attached_at(visits[i].0.before)
                ==> held.live_consumers()[i].mp_attached_at(held.checkout_view()),
        ensures
            forall |next: &Self, item: Option<T>, receipt: Option<PartitionPeek<T, S>>|
                #[trigger] held.peeked_partition(next, i, item, held.checkout_view(), None, receipt)
                ==> self.peeked_prefix(next, lookups, before, fronts, visits)
                    && self.revisited(next, i, item, visits[i], receipt.unwrap()),
    {
        Single::requires_exclusive_ownership();
        held.same_partition_consumer(self, i);
        let first = &visits[i].0;
        let parked = &held.live_consumers()[i];
        assert forall |next: &Self, item: Option<T>, receipt: Option<PartitionPeek<T, S>>|
            #[trigger] held.peeked_partition(next, i, item, held.checkout_view(), None, receipt)
            implies self.peeked_prefix(next, lookups, before, fronts, visits)
                && self.revisited(next, i, item, visits[i], receipt.unwrap()) by {
            let read = receipt.unwrap();
            if self.live_consumers()[i].spsc_attached_at(first.before) {
                parked.spsc_attached_later(held.checkout_view(), read.before);
            }
            if self.live_consumers()[i].mp_attached_at(first.before) {
                parked.mp_attached_later(held.checkout_view(), read.before);
                let original = &self.live_consumers()[i];
                parked.same_handle_sym(original);
                read.read.unwrap().same_consumer(parked, original, read.before, next.checkout_view());
            }
            assert(first.item == item);
            assert(self.revisited(next, i, item, visits[i], read));
            assert(first.retained(&self.live_consumers()[i], &next.live_consumers()[i]));
            ThreadView::contains_trans(next.checkout_view(), held.checkout_view(), self.checkout_view());
            assert forall |j: int| 0 <= j < lookups.len() implies
                next.checkout_view().contains(#[trigger] visits[j].1@) by {
                ThreadView::contains_trans(next.checkout_view(), held.checkout_view(), visits[j].1@);
            }
        }
    }

    spec fn partition_held_peek(&self, index: int) -> bool {
        &&& 0 <= index < self.consumers@.len()
        &&& (
            (self.consumers@[index].spsc_attached_at(self._views.1@@)
                && self.consumers@[index].spsc_held_peek())
            || (self.consumers@[index].mp_attached_at(self._views.1@@)
                && self.consumers@[index].mp_held_peek())
        )
    }

    #[inline]
    fn peek_selected<'a>(
        &'a mut self,
        partition: usize,
        Tracked(view): Tracked<&ViewSeen>,
        Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>,
        Tracked(history): Tracked<&mut SingleHistory<T, S>>,
    ) -> ((value, observation, receipt): ReadResult<'a, T, Consumer<T, Single, S>, S>)
        requires
            partition < old(self).consumer_partitions().len()
                ==> old(self).visible_entry(partition as int, front, view@),
            old(self).checked_out(),
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
        ensures
            old(self).peeked_partition(final(self), partition as int,
                match value { Some(v) => Some(*v), None => None }, view@, front, receipt@),
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + peek_effect(observation@),
            selected_consumer(old(self).consumer_partitions(), partition, peek_consumer(observation@)),
            peek_observed(value, observation@),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
            partition < old(self).consumer_partitions().len() ==> {
                &&& (old(self).partition_held_peek(partition as int) ==> value.is_some())
                &&& (value.is_some() ==> final(self).partition_held_peek(partition as int))
            },
    {
        broadcast use
            spsc_consumer_attached_later,
            mp_consumer_attached_later,
            PartitionedConsumer::acquired_views_spec,
            PartitionedConsumer::checkout_view_spec;
        proof {
            Single::requires_exclusive_ownership();
            self.consumer_view();
            self.expose_views();
        }
        if partition >= self.consumers.len() {
            proof { ThreadView::contains_refl(self._views.1@@); }
            return (None, Ghost(None), Tracked(None));
        }
        let ghost canonical = self._initial@[partition as int];
        proof { assert(self.consumer_partitions().contains(canonical)); }
        proof {
            let tracked active = self._views.1.borrow_mut();
            *active = active.join(*view);
            if let Some(offer) = front {
                offer.visible_later(&self.consumers@[partition as int], view@, active@);
            }
        }
        let (value, Ghost(observation), Tracked(receipt)) = peek_single(
            &mut self.consumers[partition],
            Ghost(canonical),
            Tracked(self._views.1.borrow_mut()),
            Tracked(front),
            Tracked(&mut *history),
        );
        (value, Ghost(Some(observation)), Tracked(Some(receipt)))
    }

    #[inline]
    fn peek_in_order<'a>(
        &'a mut self,
        Tracked(view): Tracked<&ViewSeen>,
        Tracked(fronts): Tracked<Option<&Map<int, MpOfferReceipt<T, S>>>>,
        Tracked(history): Tracked<&mut SingleHistory<T, S>>,
    ) -> ((value, observation, visits, borrowed): ScanResult<'a, T, Consumer<T, Single, S>, S>)
        requires
            old(self).visible_entries(fronts, view@),
            old(self).checked_out(),
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
        ensures
            old(self).peeked_prefix(final(self), observation@.0, view@, fronts, visits@),
            value.is_some() == observation@.1.is_some(),
            borrowed@.is_some() == value.is_some(),
            value matches Some(v) ==> {
                let i = observation@.0.len() - 1;
                old(self).revisited(final(self), i, Some(*v), visits@[i], borrowed@.unwrap())
            },
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            old(history).events().len() <= final(history).events().len(),
            final(history).events().take(old(history).events().len() as int) == old(history).events(),
            read_scan_effect(
                observation@.0,
                observation@.1,
                final(history).events().skip(old(history).events().len() as int),
            ),
            first_match(old(self).consumer_partitions(), observation@.0, observation@.1.is_some()),
            observation@.1 is Some ==> observation@.1.unwrap().0 == observation@.0.last().1,
            peek_observed(value, observation@.1),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
    {
        let ghost initial = history.events();
        proof { Single::requires_exclusive_ownership(); }
        let (found, Ghost(lookups), Tracked(visits)) = self.find_front(
            Tracked(view), Tracked(fronts), Tracked(&mut *history),
        );
        let ghost scanned = history.events();
        let Some(index) = found else {
            proof {
                let suffix = scanned.skip(initial.len() as int);
                assert(suffix.take(lookups.len() as int) =~= suffix);
                assert(suffix =~= suffix.take(lookups.len() as int)
                    + peek_effect(None::<(Consumer<T, Single, S>, Option<T>)>));
            }
            return (None, Ghost((lookups, None)), Tracked(visits), Tracked(None));
        };
        proof { old(self).repeat_winner(self, index as int, lookups, view@, fronts, visits); }
        let tracked seen = self.borrow_checkout_view();
        let (value, Ghost(observed), Tracked(borrowed)) = self.peek_selected(
            index, Tracked(&seen), Tracked(None), Tracked(&mut *history),
        );
        proof {
            peek_append_frame(initial, scanned, peek_effect(observed));
            let suffix = history.events().skip(initial.len() as int);
            assert(suffix.take(lookups.len() as int) =~= scanned.skip(initial.len() as int));
            assert(suffix =~= suffix.take(lookups.len() as int) + peek_effect(observed));
        }
        (value, Ghost((lookups, observed)), Tracked(visits), Tracked(borrowed))
    }

    #[inline]
    fn find_front(
        &mut self,
        Tracked(view): Tracked<&ViewSeen>,
        Tracked(fronts): Tracked<Option<&Map<int, MpOfferReceipt<T, S>>>>,
        Tracked(history): Tracked<&mut SingleHistory<T, S>>,
    ) -> ((found, lookups, visits): LookupResult<T, Consumer<T, Single, S>, S>)
        requires
            old(self).visible_entries(fronts, view@),
            old(self).checked_out(),
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
        ensures
            old(self).peeked_prefix(final(self), lookups@, view@, fronts, visits@),
            found matches Some(i) ==> {
                let visit = visits@[i as int].0;
                let prior = &old(self).live_consumers()[i as int];
                let next = &final(self).live_consumers()[i as int];
                &&& visits@[i as int].1@ == final(self).checkout_view()
                &&& (prior.spsc_attached_at(visit.before) ==> next.spsc_attached_at(final(self).checkout_view()))
                &&& (prior.mp_attached_at(visit.before) ==> next.mp_attached_at(final(self).checkout_view()))
            },
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            old(history).events().len() <= final(history).events().len(),
            final(history).events().take(old(history).events().len() as int) == old(history).events(),
            lookup_effects(lookups@, final(history).events().skip(old(history).events().len() as int)),
            first_match(old(self).consumer_partitions(), lookups@, found.is_some()),
            found is Some ==> found.unwrap() + 1 == lookups@.len()
                && final(self).partition_held_peek(found.unwrap() as int),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
    {
        hide(PartitionPeek::observed);
        let tracked mut visits = Map::<int, PeekVisit<T, S>>::tracked_empty();
        proof {
            Single::requires_exclusive_ownership();
            self.consumer_view();
            self.expose_views();
            ThreadView::contains_refl(self._views.1@@);
        }
        let ghost configured = self.consumer_partitions();
        let ghost initial = history.events();
        let ghost owner = self.dispatch_identity();
        let ghost orig_view = self.checkout_view();
        let ghost mut lookups = Seq::<Lookup<Consumer<T, Single, S>>>::empty();
        let mut index = 0;
        let len = self.consumers.len();
        while index < len
            invariant
                self.checked_out(),
                old(self).visible_entries(fronts, view@),
                old(self).peeked_prefix(self, lookups, view@, fronts, visits),
                index > 0 ==> visits[index-1].1@ == self.checkout_view(),
                orig_view == old(self).checkout_view(),
                self.checkout_view().contains(orig_view),
                configured.len() == len,
                initial == old(history).events(),
                owner == old(self).dispatch_identity(),
                self.dispatch_identity() == owner,
                history.matches(owner, configured),
                history.matches(old(history).identity(), old(history).handles()),
                history.events().take(initial.len() as int) == initial,
                initial.len() <= history.events().len(),
                lookup_effects(lookups, history.events().skip(initial.len() as int)),
                index == lookups.len() <= len,
                self.consumer_partitions() == configured,
                configured == old(self).consumer_partitions(),
                forall|i: int| 0 <= i < lookups.len() ==>
                    (#[trigger] lookups[i]) == (i as usize, configured[i], false),
            decreases len - index,
        {
            proof { Single::requires_exclusive_ownership(); }
            let ghost iter_view = self.checkout_view();
            let available = {
                let ghost before = history.events();
                let tracked front = if entry(fronts, index as int).is_some() {
                    self.live_consumers()[index as int].mp_attached_later(orig_view, iter_view);
                    Some(fronts.tracked_unwrap().tracked_borrow(index as int))
                } else {
                    None
                };
                let (value, Ghost(observed), Tracked(receipt)) = self.peek_selected(
                    index, Tracked(view), Tracked(front), Tracked(&mut *history),
                );
                let available = value.is_some();
                proof {
                    let ghost prior = visits;
                    visits.tracked_insert(index as int, (receipt.tracked_unwrap(), Ghost(self.checkout_view())));
                    ThreadView::contains_refl(self.checkout_view());
                    ThreadView::contains_trans(visits[index as int].0.before, iter_view, orig_view);
                    assert forall |i: int| 0 <= i < index implies
                        self.checkout_view().contains(#[trigger] visits[i].1@) by {
                        ThreadView::contains_trans(self.checkout_view(), iter_view, prior[i].1@);
                    }
                    lookups = lookups.push((index, observed.unwrap().0, available));
                    peek_append_frame(initial, before, peek_effect(observed));
                    let actions = history.events().skip(initial.len() as int);
                    assert(actions =~= before.skip(initial.len() as int) + peek_effect(observed));
                    assert(lookup_effect(actions.last(), observed.unwrap().0, available));
                    assert(lookup_effects(lookups, actions));
                }
                available
            };
            proof { ThreadView::contains_trans(self.checkout_view(), iter_view, orig_view); }
            if available {
                proof { assert(history.matches(old(history).identity(), old(history).handles())); }
                return (Some(index), Ghost(lookups), Tracked(visits));
            }
            index += 1;
        }
        (None, Ghost(lookups), Tracked(visits))
    }

    #[inline]
    fn clear_in_order(
        &mut self,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> ((_unit, cleared_partitions): ClearedPartitions<Consumer<T, Single, S>>)
        requires
            old(self).checked_out(),
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
        ensures
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + clear_effects(cleared_partitions@),
            cleared_partitions@ == old(self).consumer_partitions(),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
    {
        proof {
            Single::requires_exclusive_ownership();
            self.consumer_view();
            self.expose_views();
            ThreadView::contains_refl(self._views.1@@);
        }
        let ghost prior = history.events();
        let ghost owner = self.dispatch_identity();
        let ghost configured = self.consumer_partitions();
        let ghost orig_view = self.checkout_view();
        let ghost mut cleared = Seq::<Consumer<T, Single, S>>::empty();
        let len = self.consumers.len();
        let mut index = 0;
        while index < len
            invariant
                self.checked_out(),
                orig_view == old(self).checkout_view(),
                self.checkout_view().contains(orig_view),
                index <= len == configured.len(),
                self.consumers@.len() == len,
                prior == old(history).events(),
                owner == self.dispatch_identity(),
                owner == old(self).dispatch_identity(),
                history.matches(owner, configured),
                history.events() == prior + clear_effects(cleared),
                configured == old(self).consumer_partitions(),
                self.consumer_partitions() == configured,
                cleared == configured.take(index as int),
            decreases len - index,
        {
            proof {
                Single::requires_exclusive_ownership();
                self.consumer_view();
                self.expose_views();
            }
            let ghost prior_self = *self;
            let ghost prior_consumers = self.consumers@;
            let ghost before_view = self._views.1@@;
            let ghost canonical = configured[index as int];
            proof { assert(configured.contains(canonical)); }
            let (_cleared, Ghost(selected)) = clear_single(
                &mut self.consumers[index],
                Ghost(canonical),
                Tracked(self._views.1.borrow_mut()),
                Tracked(&mut *history),
            );
            proof {
                self.consumer_view();
                self.expose_views();
                let after_view = self._views.1@@;
                ThreadView::contains_trans(after_view, before_view, orig_view);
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
                    assert(prior_self.consumer_partitions()[i] == self.consumer_partitions()[i]);
                    ThreadView::contains_trans(after_view, before_view, self.acquired_views()[i]@);
                };
                assert(selected == configured[index as int]);
                let prior_cleared = cleared;
                cleared = cleared.push(selected);
                assert(clear_effects::<Consumer<T, Single, S>, T>(cleared)
                    =~= clear_effects(prior_cleared).push(Dispatch::Clear {
                        clear_handle: selected,
                        clear_done: true,
                    }));
                assert(history.events() =~= prior + clear_effects(cleared));
                assert(cleared =~= configured.take(index as int + 1));
            }
            index += 1;
        }
        proof { assert(cleared =~= configured); }
        ((), Ghost(cleared))
    }
}

impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Multi, S> {
    pub open spec fn shared_peek(
        &self, i: int, hit: bool, before: ThreadView, after: ThreadView,
        front: Option<&MpOfferReceipt<T, S>>, receipt: Option<PartitionPeek<T, S>>,
        idle: Option<Map<int, McIdle>>, next: Option<Map<int, McIdle>>,
        extra: Option<&Map<int, &Checkout>>,
    ) -> bool {
        &&& self.poll_access(next, extra)
        &&& next.is_some() == idle.is_some()
        &&& after.contains(before)
        &&& if 0 <= i < self.consumer_partitions().len() {
            &&& receipt matches Some(visit)
            &&& visit.before == before
            &&& visit.item.is_some() == hit
            &&& visit.observed(&self.consumer_partitions()[i], after, front)
            &&& (idle matches Some(rights) ==> {
                &&& visit.read.unwrap().position() == Some(rights[i].published())
                &&& next.unwrap()[i].published() == rights[i].published()
                &&& forall |j: int| 0 <= j < self.consumer_partitions().len() && j != i ==>
                    #[trigger] next.unwrap()[j] == rights[j]
            })
        } else {
            &&& receipt.is_none() && !hit
            &&& next == idle && after == before
        }
    }

    pub open spec fn shared_peek_prefix(
        &self, lookups: Seq<Lookup<Consumer<T, Multi, S>>>, before: ThreadView, after: ThreadView,
        fronts: Option<&Map<int, MpOfferReceipt<T, S>>>, visits: Map<int, PeekVisit<T, S>>,
        idle: Option<Map<int, McIdle>>, next: Option<Map<int, McIdle>>,
        extra: Option<&Map<int, &Checkout>>,
    ) -> bool {
        &&& self.poll_access(next, extra)
        &&& next.is_some() == idle.is_some()
        &&& after.contains(before)
        &&& (lookups.len() > 0 ==> visits[lookups.len()-1].1@ == after)
        &&& (idle matches Some(rights) ==> {
            &&& forall |j: int| lookups.len() <= j < self.consumer_partitions().len() ==>
                #[trigger] next.unwrap()[j] == rights[j]
        })
        &&& forall |i: int| #[trigger] visits.contains_key(i) == (0 <= i < lookups.len())
        &&& forall |i: int| 0 <= i < lookups.len() ==> {
            let visit = (#[trigger] visits[i]).0;
            &&& visit.before == if i > 0 { visits[i-1].1@ } else { before }
            &&& visit.before.contains(before)
            &&& after.contains(visits[i].1@)
            &&& visit.item.is_some() == lookups[i].2
            &&& visit.observed(&self.consumer_partitions()[i], visits[i].1@, entry(fronts, i))
            &&& (idle matches Some(rights) ==> {
                &&& visit.read.unwrap().position() == Some(rights[i].published())
                &&& next.unwrap()[i].published() == rights[i].published()
            })
        }
    }

    #[inline]
    fn look_selected<R, F: FnOnce(&T) -> R>(
        &self,
        partition: usize,
        look: F,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>,
        Tracked(access): Tracked<PeekAccess<'_, '_>>,
        Tracked(history): Tracked<&mut MultiHistory<T, S>>,
    ) -> ((value, observation, receipt, next): CallbackResult<T, S, Consumer<T, Multi, S>, F, R>)
        requires
            partition < self.consumer_partitions().len()
                ==> self.visible_entry(partition as int, front, old(view)@),
            self.poll_access(access.1, access.0),
            old(history).matches(self.dispatch_identity(), self.consumer_partitions()),
            partition < self.consumer_partitions().len() ==>
                forall|value: &T| #[trigger] call_requires(look, (value,)),
        ensures
            self.shared_peek(partition as int, value.is_some(), old(view)@, final(view)@,
                front, receipt@, access.1, next@, access.0),
            value matches Some(r) ==> (exists|v: &T| Some(*v) == receipt@.unwrap().item
                && #[trigger] call_ensures(look, (v,), r)),
            final(history).matches(self.dispatch_identity(), self.consumer_partitions()),
            old(history).events().len() <= final(history).events().len(),
            final(history).events().take(old(history).events().len() as int) == old(history).events(),
            callback_effect(
                erase_callback(observation@),
                final(history).events().skip(old(history).events().len() as int),
            ),
            selected_consumer(
                self.consumer_partitions(),
                partition,
                lookup_consumer(erase_callback(observation@)),
            ),
            match observation@ {
                Some((_, callback, result)) => callback == look && result == value,
                None => value.is_none(),
            },
            value matches Some(r) ==> (exists|v: &T| #[trigger] call_ensures(look, (v,), r)),
    {
        proof {
            Multi::permits_shared_ownership();
            self.consumer_view();
        }
        let tracked (extra, idle) = access;
        if partition >= self.consumers.len() {
            proof { ThreadView::contains_refl(view@); }
            return (None, Ghost(None), Tracked(None), Tracked(idle));
        }
        proof {
            assert(self.consumers@[partition as int] == self.consumer_partitions()[partition as int]);
            assert(self.consumer_partitions().contains(self.consumers@[partition as int]));
        }
        let ghost before = history.events();
        let tracked pass = if extra.is_some() {
            Some(*extra.tracked_unwrap().tracked_borrow(partition as int))
        } else { None };
        let tracked mut rights = idle;
        let tracked token = if rights.is_some() {
            Some(rights.tracked_borrow_mut().tracked_remove(partition as int))
        } else { None };
        let (value, Ghost(observed), Tracked(receipt), Tracked(returned)) = peek_multi(
            &self.consumers[partition], look, Tracked(&mut *view), Tracked(front),
            Tracked(pass), Tracked(token), Tracked(&mut *history),
        );
        proof {
            if rights.is_some() {
                rights.tracked_borrow_mut().tracked_insert(partition as int, returned.tracked_unwrap());
            }
            let read = receipt.item;
            assert(history.events().skip(before.len() as int)
                =~= seq![Dispatch::Peek { peek_handle: observed.0, peek_result: read }]);
            if value is Some {
                let ghost r = value->Some_0;
                let ghost item = read.unwrap();
                let ghost w = choose|v: &T| *v == item && #[trigger] call_ensures(look, (v,), r);
                assert(call_ensures(look, (w,), r));
            }
        }
        (value, Ghost(Some(observed)), Tracked(Some(receipt)), Tracked(rights))
    }

    #[inline]
    fn find_with<R, F: FnOnce(&T) -> R>(
        &self,
        look: F,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(fronts): Tracked<Option<&Map<int, MpOfferReceipt<T, S>>>>,
        Tracked(extra): Tracked<Option<&Map<int, &Checkout>>>,
        Tracked(idle): Tracked<Option<Map<int, McIdle>>>,
        Tracked(history): Tracked<&mut MultiHistory<T, S>>,
    ) -> ((value, observation, visits, next): CallbackLookupResult<T, S, R, Consumer<T, Multi, S>, F>)
        requires
            self.visible_entries(fronts, old(view)@),
            self.poll_access(idle, extra),
            old(history).matches(self.dispatch_identity(), self.consumer_partitions()),
            forall|value: &T| #[trigger] call_requires(look, (value,)),
        ensures
            self.shared_peek_prefix(observation@.0, old(view)@, final(view)@,
                fronts, visits@, idle, next@, extra),
            value matches Some(r) ==> (exists|v: &T| Some(*v) == visits@[observation@.0.len()-1].0.item
                && #[trigger] call_ensures(look, (v,), r)),
            final(history).matches(self.dispatch_identity(), self.consumer_partitions()),
            old(history).events().len() <= final(history).events().len(),
            final(history).events().take(old(history).events().len() as int) == old(history).events(),
            lookup_effects(observation@.0, final(history).events().skip(old(history).events().len() as int)),
            first_match(self.consumer_partitions(), observation@.0, value.is_some()),
            observation@.1 == look,
            value matches Some(r) ==> (exists|v: &T| #[trigger] call_ensures(look, (v,), r)),
    {
        proof {
            Multi::permits_shared_ownership();
            self.consumer_view();
            self.shared_consumers();
            assert(self.consumers@ =~= self.consumer_partitions());
        }
        proof { ThreadView::contains_refl(view@); }
        let tracked mut visits = Map::<int, PeekVisit<T, S>>::tracked_empty();
        let tracked mut rights = idle;
        let ghost configured = self.consumer_partitions();
        let ghost initial = history.events();
        let ghost mut lookups = Seq::<Lookup<Consumer<T, Multi, S>>>::empty();
        let mut callback = Some(look);
        let mut iter = self.consumers.as_slice().iter();
        loop
            invariant
                initial == old(history).events(),
                history.matches(self.dispatch_identity(), configured),
                history.events().take(initial.len() as int) == initial,
                initial.len() <= history.events().len(),
                lookup_effects(lookups, history.events().skip(initial.len() as int)),
                lookups.len() <= configured.len(),
                configured.len() <= usize::MAX,
                IteratorSpec::obeys_prophetic_iter_laws(&iter),
                IteratorSpec::remaining(&iter) == configured.skip(lookups.len() as int).as_ref(),
                self.consumer_partitions() == configured,
                self.consumers@ == configured,
                self.visible_entries(fronts, old(view)@),
                self.shared_peek_prefix(lookups, old(view)@, view@, fronts, visits, idle, rights, extra),
                lookups.len() == 0 ==> view@ == old(view)@,
                self.live_consumers() == configured,
                Multi::MULTI,
                callback == Some(look),
                forall|value: &T| #[trigger] call_requires(look, (value,)),
                forall|i: int| 0 <= i < lookups.len() ==>
                    (#[trigger] lookups[i]) == (i as usize, configured[i], false),
            ensures
                lookups.len() == configured.len(),
            decreases configured.len() - lookups.len(),
        {
            let ghost rem_seq = configured.skip(lookups.len() as int);
            let Some(consumer) = iter.next() else {
                proof {
                    assert(rem_seq.len() == 0);
                    assert(lookups.len() == configured.len());
                }
                break;
            };
            let ghost index = lookups.len() as usize;
            proof {
                assert(rem_seq.len() > 0);
                rem_seq.lemma_as_ref_index(0);
                assert(*consumer == configured[index as int]);
                assert(configured.contains(*consumer));
                assert(rem_seq.as_ref().drop_first()
                    =~= configured.skip(lookups.len() as int + 1).as_ref());
            }
            let ghost before = history.events();
            let ghost start = view@;
            let tracked front = if entry(fronts, index as int).is_some() {
                let tracked offer = fronts.tracked_unwrap().tracked_borrow(index as int);
                offer.visible_later(consumer, old(view)@, start);
                Some(offer)
            } else { None };
            let tracked pass = if extra.is_some() {
                Some(*extra.tracked_unwrap().tracked_borrow(index as int))
            } else { None };
            let tracked token = if rights.is_some() {
                Some(rights.tracked_borrow_mut().tracked_remove(index as int))
            } else { None };
            let (value, Ghost(observed), Tracked(receipt), Tracked(returned)) = peek_multi_once(
                consumer, &mut callback, Tracked(&mut *view), Tracked(front),
                Tracked(pass), Tracked(token), Tracked(&mut *history),
            );
            proof {
                if rights.is_some() {
                    rights.tracked_borrow_mut().tracked_insert(index as int, returned.tracked_unwrap());
                }
                let read = receipt.item;
                let ghost prior = visits;
                visits.tracked_insert(index as int, (receipt, Ghost(view@)));
                ThreadView::contains_refl(view@);
                ThreadView::contains_trans(view@, start, old(view)@);
                assert forall |i: int| 0 <= i < index implies
                    view@.contains(#[trigger] visits[i].1@) by {
                    ThreadView::contains_trans(view@, start, prior[i].1@);
                }
                lookups = lookups.push((index, observed.0, value.is_some()));
                assert(self.shared_peek_prefix(lookups, old(view)@, view@, fronts, visits, idle, rights, extra));
                let added = seq![Dispatch::Peek { peek_handle: observed.0, peek_result: read }];
                assert(history.events() =~= before + added);
                peek_append_frame(initial, before, added);
                let actions = history.events().skip(initial.len() as int);
                assert(actions =~= before.skip(initial.len() as int).push(
                    Dispatch::Peek { peek_handle: observed.0, peek_result: read },
                ));
                assert(lookup_effect(actions.last(), observed.0, value.is_some()));
                assert(lookup_effects(lookups, actions));
                if value is Some {
                    let ghost r = value->Some_0;
                    let ghost item = read.unwrap();
                    let ghost w = choose|v: &T| *v == item && #[trigger] call_ensures(look, (v,), r);
                    assert(call_ensures(look, (w,), r));
                }
            }
            if value.is_some() {
                return (value, Ghost((lookups, observed.1)), Tracked(visits), Tracked(rights));
            }
        }
        (None, Ghost((lookups, look)), Tracked(visits), Tracked(rights))
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Single, S> {
    /// Drains the available FIFO prefix of each partition.
    #[verus_spec(
        with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>
        -> observed: Ghost<Seq<Consumer<T, Single, S>>>
        requires
            old(self).checked_out(),
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
        ensures
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + clear_effects(observed@),
            observed@ == old(self).consumer_partitions(),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
        opens_invariants any
    )]
    #[inline]
    pub fn clear(&mut self) {
        let (unit, _observed) = verus_exec_expr!(self.clear_in_order(Tracked(history)));
        proof_with! { |= _observed }
        unit
    }

    /// Borrows the partition's first item if it has been published.
    #[verus_spec(value =>
        with Tracked(view): Tracked<&ViewSeen>, Tracked(history): Tracked<&mut SingleHistory<T, S>>,
            Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>
        -> out: (Ghost<ReadObservation<Consumer<T, Single, S>, T>>, Tracked<Option<PartitionPeek<T, S>>>)
        requires
            partition < old(self).consumer_partitions().len()
                ==> old(self).visible_entry(partition as int, front, view@),
            old(self).checked_out(),
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
        ensures
            old(self).peeked_partition(final(self), partition as int,
                match value { Some(v) => Some(*v), None => None }, view@, front, out.1@),
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + peek_effect(out.0@),
            selected_consumer(old(self).consumer_partitions(), partition, peek_consumer(out.0@)),
            peek_observed(value, out.0@),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
        opens_invariants any
    )]
    #[inline]
    pub fn peek_partition(&mut self, partition: usize) -> Option<&T> {
        let (value, _observation, _receipt) = verus_exec_expr!(self.peek_selected(
            partition,
            Tracked(view),
            Tracked(front),
            Tracked(history)
        ));
        proof_with! { |= (_observation, _receipt) }
        value
    }

    /// Borrows the published front item of the first partition that exposes one during the scan.
    #[verus_spec(value =>
        with Tracked(view): Tracked<&ViewSeen>, Tracked(history): Tracked<&mut SingleHistory<T, S>>,
            Tracked(fronts): Tracked<Option<&Map<int, MpOfferReceipt<T, S>>>>
        -> out: (Ghost<ScanObservation<Consumer<T, Single, S>, T>>,
            Tracked<Map<int, PeekVisit<T, S>>>, Tracked<Option<PartitionPeek<T, S>>>)
        requires
            old(self).visible_entries(fronts, view@),
            old(self).checked_out(),
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
        ensures
            old(self).peeked_prefix(final(self), out.0@.0, view@, fronts, out.1@),
            value.is_some() == out.0@.1.is_some(),
            out.2@.is_some() == value.is_some(),
            value matches Some(v) ==> {
                let i = out.0@.0.len() - 1;
                old(self).revisited(final(self), i, Some(*v), out.1@[i], out.2@.unwrap())
            },
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(history).matches(old(history).identity(), old(history).handles()),
            old(history).events().len() <= final(history).events().len(),
            final(history).events().take(old(history).events().len() as int) == old(history).events(),
            read_scan_effect(out.0@.0, out.0@.1, final(history).events().skip(old(history).events().len() as int)),
            first_match(old(self).consumer_partitions(), out.0@.0, out.0@.1.is_some()),
            out.0@.1 is Some ==> out.0@.1.unwrap().0 == out.0@.0.last().1,
            peek_observed(value, out.0@.1),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
        opens_invariants any
    )]
    #[inline]
    pub fn peek(&mut self) -> Option<&T> {
        let (value, _observation, _visits, _borrowed) =
            verus_exec_expr!(self.peek_in_order(Tracked(view), Tracked(fronts), Tracked(history)));
        proof_with! { |= (_observation, _visits, _borrowed) }
        value
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Multi, S> {
    /// Runs `look` on the partition's front item if it can claim the consumer and the item is available.
    #[verus_spec(value =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(history): Tracked<&mut MultiHistory<T, S>>,
            Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>,
            Tracked(extra): Tracked<Option<&Map<int, &Checkout>>>,
            Tracked(idle): Tracked<Option<Map<int, McIdle>>>
        -> out: (Ghost<CallbackObservation<Consumer<T, Multi, S>, R>>,
            Tracked<Option<PartitionPeek<T, S>>>, Tracked<Option<Map<int, McIdle>>>)
        requires
            partition < self.consumer_partitions().len()
                ==> self.visible_entry(partition as int, front, old(view)@),
            self.poll_access(idle, extra),
            old(history).matches(self.dispatch_identity(), self.consumer_partitions()),
            partition < self.consumer_partitions().len() ==>
                forall|value: &T| #[trigger] call_requires(look, (value,)),
        ensures
            self.shared_peek(partition as int, value.is_some(), old(view)@, final(view)@,
                front, out.1@, idle, out.2@, extra),
            value matches Some(r) ==> (exists|v: &T| Some(*v) == out.1@.unwrap().item
                && #[trigger] call_ensures(look, (v,), r)),
            final(history).matches(self.dispatch_identity(), self.consumer_partitions()),
            old(history).events().len() <= final(history).events().len(),
            final(history).events().take(old(history).events().len() as int) == old(history).events(),
            callback_effect(out.0@, final(history).events().skip(old(history).events().len() as int)),
            selected_consumer(self.consumer_partitions(), partition, lookup_consumer(out.0@)),
            observed_callback(out.0@, look, value),
            value matches Some(r) ==> (exists|v: &T| #[trigger] call_ensures(look, (v,), r)),
        opens_invariants any
    )]
    #[inline]
    pub fn peek_partition_with<R>(
        &self,
        partition: usize,
        look: impl FnOnce(&T) -> R,
    ) -> Option<R> {
        let (value, _observation, _receipts, _next) = verus_exec_expr!(self.look_selected(
            partition,
            look,
            Tracked(view),
            Tracked(front),
            Tracked((extra, idle)),
            Tracked(history)
        ));
        proof_decl! {
            let ghost observation = erase_callback(_observation@);
        }
        proof_with! { |= (Ghost(observation), _receipts, _next) }
        value
    }

    /// Scans partitions and runs `look` on the first available front item it can claim.
    #[verus_spec(value =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(history): Tracked<&mut MultiHistory<T, S>>,
            Tracked(fronts): Tracked<Option<&Map<int, MpOfferReceipt<T, S>>>>,
            Tracked(extra): Tracked<Option<&Map<int, &Checkout>>>,
            Tracked(idle): Tracked<Option<Map<int, McIdle>>>
        -> out: (Ghost<(Seq<Lookup<Consumer<T, Multi, S>>>, CallbackIdentity)>,
            Tracked<Map<int, PeekVisit<T, S>>>, Tracked<Option<Map<int, McIdle>>>)
        requires
            self.visible_entries(fronts, old(view)@),
            self.poll_access(idle, extra),
            old(history).matches(self.dispatch_identity(), self.consumer_partitions()),
            forall|value: &T| #[trigger] call_requires(look, (value,)),
        ensures
            self.shared_peek_prefix(out.0@.0, old(view)@, final(view)@,
                fronts, out.1@, idle, out.2@, extra),
            value matches Some(r) ==> (exists|v: &T| Some(*v) == out.1@[out.0@.0.len()-1].0.item
                && #[trigger] call_ensures(look, (v,), r)),
            final(history).matches(self.dispatch_identity(), self.consumer_partitions()),
            old(history).events().len() <= final(history).events().len(),
            final(history).events().take(old(history).events().len() as int) == old(history).events(),
            lookup_effects(out.0@.0, final(history).events().skip(old(history).events().len() as int)),
            first_match(self.consumer_partitions(), out.0@.0, value.is_some()),
            out.0@.1 == callback_identity(look),
            value matches Some(r) ==> (exists|v: &T| #[trigger] call_ensures(look, (v,), r)),
        opens_invariants any
    )]
    #[inline]
    pub fn peek_with<R>(&self, look: impl FnOnce(&T) -> R) -> Option<R> {
        let (value, _observation, _receipts, _next) = verus_exec_expr!(self.find_with(
            look,
            Tracked(view),
            Tracked(fronts),
            Tracked(extra),
            Tracked(idle),
            Tracked(history)
        ));
        proof_decl! {
            let ghost observation = (_observation@.0, callback_identity(_observation@.1));
        }
        proof_with! { |= (Ghost(observation), _receipts, _next) }
        value
    }

    /// Drains the available FIFO prefix of each partition or returns false if a claim is refused.
    /// The receipt backs the result: the finished drain of every partition, or the refusal of
    /// the claim flag of the partition the attempts stopped at.
    #[verus_spec(result =>
        with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>
        -> evidence: (Ghost<ClearObservation<Consumer<T, Multi, S>>>, Tracked<ClearReceipt<T, S>>)
        requires
            self.checked_out(),
            old(history).matches(self.dispatch_identity(), self.consumer_partitions()),
        ensures
            final(history).matches(self.dispatch_identity(), self.consumer_partitions()),
            final(history).events() == old(history).events().push(Dispatch::ClearAll {
                clear_attempts: evidence.0@.0,
                clear_drained: evidence.0@.1,
                clear_released: evidence.0@.2,
                clear_all_done: result,
            }),
            result ==> attempted_claims(self.consumer_partitions(), self.consumer_partitions().len() as usize, evidence.0@.0),
            result ==> evidence.0@.1 == self.consumer_partitions() && evidence.0@.2 == self.consumer_partitions(),
            !result ==> evidence.0@.1.len() == 0,
            !result ==> evidence.0@.2 == self.consumer_partitions().take(evidence.0@.0.len() as int - 1),
            !result ==> 0 < evidence.0@.0.len() <= self.consumer_partitions().len(),
            !result ==> attempted_claims(self.consumer_partitions(), (evidence.0@.0.len() - 1) as usize, evidence.0@.0),
            evidence.1@.backs_all(self.consumer_partitions(), result, evidence.0@),
        opens_invariants any
    )]
    pub fn clear(&self) -> bool {
        proof! {
            Multi::permits_shared_ownership();
            self.consumer_view();
            assert(self.consumers@ =~= self.consumer_partitions());
        }
        let (result, _observed, _receipt) = verus_exec_expr!(clear_partition_set(
            self.consumers.as_slice(),
            Tracked(history)
        ));
        proof_with! { |= (_observed, _receipt) }
        result
    }
}

type SetCleared<T, S> = (
    bool,
    Ghost<ClearObservation<Consumer<T, Multi, S>>>,
    Tracked<ClearReceipt<T, S>>,
);

verus! {

/// Clears every partition in turn and records the clear in the history.
#[inline]
fn clear_partition_set<T, S: SlotStorage<T>>(
    consumers: &[Consumer<T, Multi, S>],
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
) -> ((cleared, observation, receipt): SetCleared<T, S>)
    requires
        old(history).handles() == consumers@,
        forall |i: int| 0 <= i < consumers@.len() ==> (#[trigger] consumers@[i]).permits_shared(None),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::ClearAll {
            clear_attempts: observation@.0,
            clear_drained: observation@.1,
            clear_released: observation@.2,
            clear_all_done: cleared,
        }),
        clear_observed(consumers@, cleared, observation@),
        receipt@.backs_all(consumers@, cleared, observation@),
{
    let ghost target = (history.identity(), history.events().len(), true);
    let (cleared, Ghost(actions), Tracked(mut receipt)) = clear_all(consumers, Ghost(Some(target)), Tracked(None));
    proof { history.append_clear_all(cleared, actions, &mut receipt); }
    (cleared, Ghost(actions), Tracked(receipt))
}

type SelectedClear<T, S> = (bool, Ghost<Option<Consumer<T, Multi, S>>>, Tracked<Option<ClearReceipt<T, S>>>);
type SingleSelected<T, S> = (bool, Ghost<Option<Consumer<T, Single, S>>>);
type SingleCleared<T, S> = (bool, Ghost<Consumer<T, Multi, S>>, Tracked<ClearReceipt<T, S>>);

/// Clears one consumer and records the clear in the history.
#[inline]
fn clear_multi<T, S: SlotStorage<T>>(
    consumer: &Consumer<T, Multi, S>,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
) -> ((cleared, observation, receipt): SingleCleared<T, S>)
    requires consumer.permits_shared(None), old(history).handles().contains(*consumer),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Clear {
            clear_handle: *consumer,
            clear_done: cleared,
        }),
        observation@ == *consumer,
        receipt@.backs(*consumer, cleared),
{
    let ghost target = (history.identity(), history.events().len(), false);
    let (cleared, _observed, Tracked(mut receipt)) = consumer.clear_single_for(Ghost(Some(target)), Tracked(None));
    proof { history.append_clear(*consumer, cleared, &mut receipt); }
    (cleared, Ghost(*consumer), Tracked(receipt))
}

impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Multi, S> {
    #[inline]
    fn clear_selected(
        &self,
        partition: usize,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    ) -> ((cleared, observation, receipt): SelectedClear<T, S>)
        requires
            self.checked_out(),
            old(history).matches(current(self).dispatch_identity(), current(self).consumer_partitions()),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + clear_effect(observation@, cleared),
            selected_clear(current(self).consumer_partitions(), partition, observation@, cleared, true),
            observation@ matches Some(selected) ==> receipt@ matches Some(backing) && backing.backs(selected, cleared),
    {
        proof {
            Multi::permits_shared_ownership();
            self.consumer_view();
        }
        if partition >= self.consumers.len() {
            return (false, Ghost(None), Tracked(None));
        }
        proof {
            assert(self.consumers@[partition as int] == self.consumer_partitions()[partition as int]);
            assert(self.consumer_partitions().contains(self.consumers@[partition as int]));
        }
        let (cleared, Ghost(selected), Tracked(receipt)) = clear_multi(
            &self.consumers[partition],
            Tracked(&mut *history),
        );
        (cleared, Ghost(Some(selected)), Tracked(Some(receipt)))
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Multi, S> {
    /// Drains the partition's available FIFO prefix, or returns false if absent or busy. The
    /// receipt of a present partition backs the result with the partition's own claim.
    #[verus_spec(cleared =>
        with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>
        -> evidence: (Ghost<Option<Consumer<T, Multi, S>>>, Tracked<Option<ClearReceipt<T, S>>>)
        requires
            self.checked_out(),
            old(history).matches(current(self).dispatch_identity(), current(self).consumer_partitions()),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + clear_effect(evidence.0@, cleared),
            selected_clear(current(self).consumer_partitions(), partition, evidence.0@, cleared, true),
            evidence.0@ matches Some(selected) ==> evidence.1@ matches Some(backing) && backing.backs(selected, cleared),
        opens_invariants any
    )]
    #[inline]
    pub fn clear_partition(&self, partition: usize) -> bool {
        let (cleared, _observation, _receipt) =
            verus_exec_expr!(self.clear_selected(partition, Tracked(history)));
        proof_with! { |= (_observation, _receipt) }
        cleared
    }
}

verus! {

impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Single, S> {
    #[inline]
    fn clear_selected(
        &mut self,
        partition: usize,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> ((cleared, observation): SingleSelected<T, S>)
        requires
            old(self).checked_out(),
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
        ensures
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(self).checkout_view().contains(old(self).checkout_view()),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + clear_effect(observation@, cleared),
            selected_clear(old(self).consumer_partitions(), partition, observation@, cleared, false),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
    {
        proof {
            Single::requires_exclusive_ownership();
            self.consumer_view();
            self.expose_views();
        }
        if partition >= self.consumers.len() {
            proof { ThreadView::contains_refl(self._views.1@@); }
            return (false, Ghost(None));
        }
        let ghost prior_consumers = self.consumers@;
        let ghost before_view = self._views.1@@;
        let ghost canonical = self._initial@[partition as int];
        proof { assert(self.consumer_partitions().contains(canonical)); }
        let (cleared, Ghost(selected)) = clear_single(
            &mut self.consumers[partition],
            Ghost(canonical),
            Tracked(self._views.1.borrow_mut()),
            Tracked(&mut *history),
        );
        proof {
            self.consumer_view();
            self.expose_views();
            let after_view = self._views.1@@;
            assert forall|i: int| 0 <= i < self.consumers@.len() implies {
                &&& (#[trigger] self.consumers@[i]).same_handle_as(&self._initial@[i])
                &&& self.consumers@[i].requested_bounded_capacity().is_none()
                &&& self._initial@[i].requested_bounded_capacity().is_none()
                &&& (Single::MULTI ==> self.consumers@[i] == self._initial@[i])
                &&& (!Single::MULTI ==> (self.consumers@[i].spsc_attached_at(after_view)
                    || self.consumers@[i].mp_attached_at(after_view)))
            } by {
                if i != partition as int {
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
        (cleared, Ghost(Some(selected)))
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Single, S> {
    /// Drains the partition's available FIFO prefix, or returns false if absent or busy.
    #[verus_spec(cleared =>
        with Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>
        -> observation: Ghost<Option<Consumer<T, Single, S>>>
        requires
            old(self).checked_out(),
            old(history).matches(old(self).dispatch_identity(), old(self).consumer_partitions()),
        ensures
            final(self).checked_out(),
            final(self).dispatch_identity() == old(self).dispatch_identity(),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events() + clear_effect(observation@, cleared),
            selected_clear(old(self).consumer_partitions(), partition, observation@, cleared, false),
            final(self).consumer_partitions() == old(self).consumer_partitions(),
        opens_invariants any
    )]
    #[inline]
    pub fn clear_partition(&mut self, partition: usize) -> bool {
        let (cleared, _observation) =
            verus_exec_expr!(self.clear_selected(partition, Tracked(history)));
        proof_with! { |= _observation }
        cleared
    }
}
