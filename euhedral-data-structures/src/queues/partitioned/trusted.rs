// verus: proven
//! Verified dispatch histories, callback traces, multi-producer partition sessions,
//! and concurrent queue adapters used by the partitioned queue wrappers.

use super::super::partition_traversal::PartitionEvent;
#[cfg(verus_keep_ghost)]
use super::super::queue::consumer_claims::{ClearObservation, ClearReceipt, clear_observed};
#[cfg(verus_keep_ghost)]
use super::super::queue::role_types::{MpCycleBudget, MpCycleObserver, MpLiveSession, SpscEnqueue};
#[cfg(verus_keep_ghost)]
use super::drains::callbacks_ready;
#[cfg(verus_keep_ghost)]
use super::layout::DispatchIssuer;
use super::{Consumer, Multi, Producer, Queue, Role, Single, SlotStorage};
use crate::queues::MpOfferReceipt;
use crate::queues::consumer_claim::{Checkout, McIdle};
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::drain_guard;
use crate::queues::core::assembly::drain_guard::{DrainGuard, Payment};
use crate::queues::erased_queue_types::{IdleSize, SizeObservation};
use crate::queues::queue::consumer_claims::Known;
use crate::queues::{MpPublications, PartitionBatch, PartitionPeek, PartitionPoll, SingleClear};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
use vstd::resource::frac::FracGhost;

verus! {

broadcast use group_thread_view_axioms;

#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(T)]
#[allow(dead_code, reason = "dispatch events exist only in proofs")]
pub ghost enum Dispatch<H, T> {
    Seed { seed: u64 },
    Offer { offer_handle: H, offer_item: T, offer_result: Result<(), T> },
    Poll { poll_handle: H, poll_result: Option<T> },
    Clear { clear_handle: H, clear_done: bool },
    ClearAll {
        clear_attempts: Seq<(H, bool)>,
        clear_drained: Seq<H>,
        clear_released: Seq<H>,
        clear_all_done: bool,
    },
    Drain { drain_handle: H, drain_limit: u64, drain_count: u64 },
    Peek { peek_handle: H, peek_result: Option<T> },
}

#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(T)]
pub tracked struct DispatchHistory<H, T> {
    tracked _identity: FracGhost<()>,
    ghost _handles: Seq<H>,
    ghost _events: Seq<Dispatch<H, T>>,
}

impl<H, T> DispatchHistory<H, T> {
    pub closed spec fn owner(&self) -> FracGhost<()> {
        self._identity
    }

    pub open spec fn identity(&self) -> Loc {
        self.owner().id()
    }

    pub closed spec fn handles(&self) -> Seq<H> {
        self._handles
    }

    pub closed spec fn events(&self) -> Seq<Dispatch<H, T>> {
        self._events
    }

    pub open spec fn matches(&self, receiver: Loc, handles: Seq<H>) -> bool {
        self.identity() == receiver && self.handles() == handles
    }

    pub(super) proof fn issue(tracked _issuer: DispatchIssuer, handles: Seq<H>) -> (tracked history: Self)
        ensures history.handles() == handles, history.events().len() == 0,
    {
        Self { _identity: FracGhost::new(()), _handles: handles, _events: Seq::empty() }
    }

    proof fn append(tracked &mut self, event: Dispatch<H, T>)
        ensures
            final(self).matches(old(self).identity(), old(self).handles()),
            final(self).events() == old(self).events().push(event),
    {
        self._events = self._events.push(event);
    }

    pub(super) proof fn append_offer(tracked &mut self, handle: H, item: T, result: Result<(), T>)
        requires old(self).handles().contains(handle),
        ensures
            final(self).matches(old(self).identity(), old(self).handles()),
            final(self).events() == old(self).events().push(Dispatch::Offer {
                offer_handle: handle, offer_item: item, offer_result: result,
            }),
    {
        self.append(Dispatch::Offer { offer_handle: handle, offer_item: item, offer_result: result });
    }

    pub(super) proof fn append_seed(tracked &mut self, seed: u64)
        ensures
            final(self).matches(old(self).identity(), old(self).handles()),
            final(self).events() == old(self).events().push(Dispatch::Seed { seed }),
    {
        self.append(Dispatch::Seed { seed });
    }
}

impl<T, S: SlotStorage<T>> DispatchHistory<Consumer<T, Multi, S>, T> {
    /// Records a clear of `consumer`, which the receipt of its claim backs.
    pub(super) proof fn append_clear(
        tracked &mut self, consumer: Consumer<T, Multi, S>, cleared: bool, tracked receipt: &mut ClearReceipt<T, S>,
    )
        requires
            old(self).handles().contains(consumer),
            old(receipt).pending((old(self).identity(), old(self).events().len(), false)),
            old(receipt).backs(consumer, cleared),
        ensures
            final(self).matches(old(self).identity(), old(self).handles()),
            final(self).events() == old(self).events().push(Dispatch::Clear {
                clear_handle: consumer,
                clear_done: cleared,
            }),
            final(receipt).backs(consumer, cleared),
            final(receipt).batches() == old(receipt).batches(),
            final(receipt).releases() == old(receipt).releases(),
            final(receipt).refused_queue() == old(receipt).refused_queue(),
            forall|target| !(#[trigger] final(receipt).pending(target)),
    {
        receipt.record((self.identity(), self.events().len(), false));
        self.append(Dispatch::Clear { clear_handle: consumer, clear_done: cleared });
    }

    /// Records a clear of every handle, which the receipt of its claims backs.
    pub(super) proof fn append_clear_all(
        tracked &mut self, cleared: bool, observed: ClearObservation<Consumer<T, Multi, S>>,
        tracked receipt: &mut ClearReceipt<T, S>,
    )
        requires
            clear_observed(old(self).handles(), cleared, observed),
            old(receipt).pending((old(self).identity(), old(self).events().len(), true)),
            old(receipt).backs_all(old(self).handles(), cleared, observed),
        ensures
            final(self).matches(old(self).identity(), old(self).handles()),
            final(self).events() == old(self).events().push(Dispatch::ClearAll {
                clear_attempts: observed.0,
                clear_drained: observed.1,
                clear_released: observed.2,
                clear_all_done: cleared,
            }),
            final(receipt).backs_all(old(self).handles(), cleared, observed),
            final(receipt).batches() == old(receipt).batches(),
            final(receipt).releases() == old(receipt).releases(),
            final(receipt).refused_queue() == old(receipt).refused_queue(),
            forall|target| !(#[trigger] final(receipt).pending(target)),
    {
        receipt.record((self.identity(), self.events().len(), true));
        self.append(Dispatch::ClearAll {
            clear_attempts: observed.0,
            clear_drained: observed.1,
            clear_released: observed.2,
            clear_all_done: cleared,
        });
    }
}

#[verifier::reject_recursive_types(C)]
pub tracked struct CallbackHistory<C> {
    tracked _identity: FracGhost<()>,
    ghost _initial: C,
    ghost _handoffs: Seq<(C, C)>,
}

#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(V)]
pub tracked struct CallbackReceipt<C, V> {
    tracked _history: CallbackHistory<C>,
    ghost _visits: V,
}

impl<C, V> CallbackReceipt<C, V> {
    pub closed spec fn visits(&self) -> V {
        self._visits
    }

    pub closed spec fn initial(&self) -> C {
        self._history.initial()
    }

    pub closed spec fn handoffs(&self) -> Seq<(C, C)> {
        self._history.handoffs()
    }
}

pub open spec fn consume_handoffs<C, F>(states: Seq<((C, F), (C, F))>) -> Seq<(C, C)> {
    states.map_values(|state: ((C, F), (C, F))| (state.0.0, state.1.0))
}

impl<C, F, V> CallbackReceipt<(C, F), V> {
    pub(super) proof fn into_consumer(tracked self) -> (tracked receipt: CallbackReceipt<C, V>)
        ensures
            receipt.initial() == self.initial().0,
            receipt.visits() == self.visits(),
            receipt.handoffs() == consume_handoffs(self.handoffs()),
            receipt.handoffs().len() == self.handoffs().len(),
    {
        CallbackReceipt {
            _history: CallbackHistory {
                _identity: self._history._identity,
                _initial: self._history._initial.0,
                _handoffs: consume_handoffs(self._history._handoffs),
            },
            _visits: self._visits,
        }
    }
}

impl<C> CallbackHistory<C> {
    pub closed spec fn identity(&self) -> Loc {
        self._identity.id()
    }

    pub closed spec fn initial(&self) -> C {
        self._initial
    }

    pub closed spec fn handoffs(&self) -> Seq<(C, C)> {
        self._handoffs
    }

    pub open spec fn current(&self) -> C {
        if self.handoffs().len() == 0 { self.initial() } else { self.handoffs().last().1 }
    }

    pub(super) proof fn start(initial: C) -> (tracked history: Self)
        ensures history.initial() == initial, history.handoffs().len() == 0,
    {
        Self { _identity: FracGhost::new(()), _initial: initial, _handoffs: Seq::empty() }
    }

    pub(super) proof fn finish<V>(tracked self, visits: V) -> (tracked receipt: CallbackReceipt<C, V>)
        ensures receipt.visits() == visits,
            receipt.initial() == self.initial(), receipt.handoffs() == self.handoffs(),
    {
        CallbackReceipt { _history: self, _visits: visits }
    }

    proof fn append(tracked &mut self, after: C)
        ensures
            final(self).identity() == old(self).identity(),
            final(self).initial() == old(self).initial(),
            final(self).handoffs() == old(self).handoffs().push((old(self).current(), after)),
    {
        self._handoffs = self._handoffs.push((self.current(), after));
    }
}

type ObservedDrain<T, P, S> = (u64, Ghost<PartitionEvent<P>>, Tracked<PartitionBatch<T, S>>);
type SharedDrain<T, P, S> = (
    u64, Ghost<PartitionEvent<P>>, Tracked<PartitionBatch<T, S>>, Tracked<Option<McIdle>>,
);
type SharedPoll<T, S> = (
    Option<T>, Ghost<(Consumer<T, Multi, S>, Option<T>)>, Tracked<PartitionPoll<T, S>>,
    Tracked<Option<McIdle>>,
);
type ObservedPoll<T, P, S> = (Option<T>, Ghost<(P, Option<T>)>, Tracked<PartitionPoll<T, S>>);
pub(super) type ObservedOffer<T, P> = (Result<(), T>, Ghost<(P, T, Result<(), T>)>);
type QueueSample<R, Q> = (R, Ghost<(Q, R)>, Ghost<SizeObservation>);
type BorrowedPeek<'a, T, P, S> = (
    Option<&'a T>, Ghost<(P, Option<T>)>, Tracked<PartitionPeek<T, S>>,
);
type CallbackPeek<T, S, R, F, P> = (
    Option<R>, Ghost<(P, F, Option<R>)>, Tracked<PartitionPeek<T, S>>, Tracked<Option<McIdle>>,
);
type ObservedClear<T, S> = (bool, Ghost<Consumer<T, Single, S>>, Tracked<SingleClear<T, S>>);

struct PartitionBridge;

trait PartitionOps {
    #[allow(
        clippy::too_many_arguments,
        reason = "erased proof parameters accompany the consumer drain arguments"
    )]
    fn drain_single_op<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool, D: DrainGuard>(
        consumer: &mut Consumer<T, Single, S>,
        canonical: Ghost<Consumer<T, Single, S>>,
        guard: &D,
        Tracked(payment): Tracked<&mut Payment>,
        consume: &mut C,
        stop: &mut Option<F>,
        limit: u64,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(prefix): Tracked<Option<&MpPublications<T>>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
        Tracked(callbacks): Tracked<&mut CallbackHistory<(C, Option<F>)>>,
    ) -> ((count, observation, batch): ObservedDrain<T, Consumer<T, Single, S>, S>)
        requires
            drain_guard::ready(guard, *old(payment), &*old(consumer).arc(), old(consumer).mp_consumed()),
            old(consumer).spsc_attached_at(old(view)@) || old(consumer).mp_attached_at(old(view)@),
            old(consumer).same_handle_as(&canonical@),
            limit == 0 || callbacks_ready::<T, C, F>(*old(consume), *old(stop)),
            old(callbacks).current() == (*old(consume), *old(stop)),
            old(history).handles().contains(canonical@),
        ensures
            drain_guard::ready(guard, *final(payment), &*final(consumer).arc(), final(consumer).mp_consumed()),
            drain_guard::added(*old(payment), *final(payment), count as int),
            batch@.before == old(view)@,
            batch@.after == final(view)@,
            batch@.delivered(*old(consume)),
            batch@.tested(*old(stop)),
            batch@.observed(old(consumer), final(consumer), limit, count,
            if prefix.is_some() { Some(*prefix.unwrap()) } else { None }),
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events().push(Dispatch::Drain {
                drain_handle: canonical@,
                drain_limit: limit,
                drain_count: count,
            }),
            observation@ == (canonical@, limit, count),
            final(callbacks).identity() == old(callbacks).identity(),
            final(callbacks).initial() == old(callbacks).initial(),
            final(callbacks).handoffs() == old(callbacks).handoffs().push(
                ((*old(consume), *old(stop)), (*final(consume), *final(stop)))),
            final(consumer).same_handle_as(old(consumer)),
            final(consumer).same_handle_as(&canonical@),
            final(consumer).requested_bounded_capacity() == old(consumer).requested_bounded_capacity(),
            final(consumer).droppable(final(view)@),
            final(view)@.contains(old(view)@),
            old(consumer).spsc_attached_at(old(view)@) ==> final(consumer).spsc_attached_at(final(view)@),
            old(consumer).mp_attached_at(old(view)@) ==> final(consumer).mp_attached_at(final(view)@),
            *final(consume) == *old(consume),
            *final(stop) == *old(stop),
            count <= limit,
            final(stop).is_some() == old(stop).is_some(),
            limit == 0 || callbacks_ready::<T, C, F>(*final(consume), *final(stop)),
        opens_invariants any;

    #[allow(clippy::too_many_arguments, reason = "the drain view, publication prefix and checkout rights are erased")]
    fn drain_multi_op<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool>(
        consumer: &Consumer<T, Multi, S>,
        consume: &mut C,
        stop: &mut Option<F>,
        limit: u64,
        has_next_partition: bool,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(extra): Tracked<Option<&Checkout>>,
        Tracked(idle): Tracked<Option<McIdle>>,
        Tracked(prefix): Tracked<Option<MpPublications<T>>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
        Tracked(callbacks): Tracked<&mut CallbackHistory<(C, Option<F>)>>,
    ) -> ((count, observation, batch, returned): SharedDrain<T, Consumer<T, Multi, S>, S>)
        requires
            consumer.spsc_ready() || consumer.mp_ready(),
            idle matches Some(token) ==> consumer.reserved_consumption(token),
            idle.is_none() ==> consumer.permits_shared(extra),
            limit == 0 || callbacks_ready::<T, C, F>(*old(consume), *old(stop)),
            old(callbacks).current() == (*old(consume), *old(stop)),
            old(history).handles().contains(*consumer),
        ensures
            batch@.before == old(view)@,
            batch@.after == final(view)@,
            batch@.delivered(*old(consume)),
            batch@.tested(*old(stop)),
            batch@.observed(consumer, consumer, limit, count, prefix),
            final(view)@.contains(old(view)@),
            returned@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& consumer.reserved_consumption(returned@.unwrap())
                &&& returned@.unwrap().published() == token.published() + count as int
                &&& (consumer.mp_ready() ==> forall |i: int| 0 <= i < count as int ==>
                    (#[trigger] batch@.mp[i]).position() == token.published() + i)
                &&& (consumer.spsc_ready() ==> forall |i: int| 0 <= i < count as int ==>
                    (#[trigger] batch@.spsc[i]).ticket() == token.published() + i)
                &&& (batch@.miss matches Some(read) ==> read.position() == Some(returned@.unwrap().published()))
                &&& (batch@.stop matches Some(read) ==> read.position() == Some(returned@.unwrap().published()))
            },
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events().push(Dispatch::Drain {
                drain_handle: *consumer,
                drain_limit: limit,
                drain_count: count,
            }),
            observation@ == (*consumer, limit, count),
            final(callbacks).identity() == old(callbacks).identity(),
            final(callbacks).initial() == old(callbacks).initial(),
            final(callbacks).handoffs() == old(callbacks).handoffs().push(
                ((*old(consume), *old(stop)), (*final(consume), *final(stop)))),
            *final(consume) == *old(consume),
            *final(stop) == *old(stop),
            count <= limit,
            final(stop).is_some() == old(stop).is_some(),
            limit == 0 || callbacks_ready::<T, C, F>(*final(consume), *final(stop)),
        opens_invariants any;

    fn poll_single_op<T, S: SlotStorage<T>>(
        consumer: &mut Consumer<T, Single, S>,
        canonical: Ghost<Consumer<T, Single, S>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> ((result, observation, receipt): ObservedPoll<T, Consumer<T, Single, S>, S>)
        requires
            old(consumer).spsc_attached_at(old(view)@) || old(consumer).mp_attached_at(old(view)@),
            old(consumer).same_handle_as(&canonical@),
            old(history).handles().contains(canonical@),
            front matches Some(offer) ==> old(consumer).mp_attached_at(old(view)@)
                && offer.visible_to(old(consumer), old(view)@),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events().push(Dispatch::Poll {
                poll_handle: canonical@,
                poll_result: result,
            }),
            observation@ == (canonical@, result),
            receipt@.before == old(view)@,
            receipt@.after == final(view)@,
            receipt@.observed(old(consumer), final(consumer), result, front),
            final(consumer).same_handle_as(old(consumer)),
            final(consumer).same_handle_as(&canonical@),
            final(consumer).requested_bounded_capacity() == old(consumer).requested_bounded_capacity(),
            final(consumer).droppable(final(view)@),
            final(view)@.contains(old(view)@),
            old(consumer).spsc_attached_at(old(view)@) ==> final(consumer).spsc_attached_at(final(view)@),
            old(consumer).mp_attached_at(old(view)@) ==> final(consumer).mp_attached_at(final(view)@),
        opens_invariants any;

    fn poll_multi_op<T, S: SlotStorage<T>>(
        consumer: &Consumer<T, Multi, S>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>,
        Tracked(extra): Tracked<Option<&Checkout>>,
        Tracked(idle): Tracked<Option<McIdle>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    ) -> ((result, observation, receipt, next): SharedPoll<T, S>)
        requires
            consumer.spsc_ready() || consumer.mp_ready(),
            front matches Some(offer) ==> consumer.mp_ready() && offer.visible_to(consumer, old(view)@),
            idle.is_none() ==> consumer.permits_shared(extra),
            idle matches Some(token) ==> consumer.reserved_consumption(token),
            old(history).handles().contains(*consumer),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events().push(Dispatch::Poll {
                poll_handle: *consumer,
                poll_result: result,
            }),
            observation@ == (*consumer, result),
            receipt@.before == old(view)@,
            receipt@.after == final(view)@,
            receipt@.observed(consumer, consumer, result, front),
            next@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& next@ matches Some(returned)
                &&& consumer.reserved_consumption(returned)
                &&& receipt@.read.unwrap().position() == Some(token.published())
                &&& returned.published() == token.published() + (if result.is_some() { 1int } else { 0int })
            },
        opens_invariants any;

    fn queue_size_op<T, P: Role, C: Role, S: SlotStorage<T>>(
        queue: &Queue<T, P, C, S>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(bound): Tracked<Option<&IdleSize>>,
    ) -> ((size, observation, sample): QueueSample<u64, Queue<T, P, C, S>>)
        requires
            queue.spsc_ready() || queue.mp_ready(),
            bound matches Some(idle) ==> queue.size_ready(*idle, old(view)@),
        ensures
            observation@ == (*queue, size),
            queue.sampled_size(sample@, old(view)@, final(view)@),
            final(view)@.contains(old(view)@),
            size == sample@.count(),
            bound matches Some(idle) ==> {
                &&& sample@.positions(*idle)
                &&& sample@.in_range(idle.count()) ==> sample@.count() == idle.count()
            },
            !sample@.is_bounded() ==> sample@.window() == 2 * (queue.configured_ring_slots() as int - 1),
            sample@.is_bounded() == queue.requested_bounded_capacity().is_some(),
            bound matches Some(idle) ==> sample@.is_bounded() ==> sample@.in_range(idle.count()),
            size < (1u64 << 63),
        opens_invariants any
        no_unwind;

    fn queue_is_empty_op<T, P: Role, C: Role, S: SlotStorage<T>>(
        queue: &Queue<T, P, C, S>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(bound): Tracked<Option<&IdleSize>>,
    ) -> ((empty, observation, sample): QueueSample<bool, Queue<T, P, C, S>>)
        requires
            queue.spsc_ready() || queue.mp_ready(),
            bound matches Some(idle) ==> queue.size_ready(*idle, old(view)@),
        ensures
            observation@ == (*queue, empty),
            queue.sampled_size(sample@, old(view)@, final(view)@),
            final(view)@.contains(old(view)@),
            empty == (sample@.count() == 0),
            bound matches Some(idle) ==> {
                &&& sample@.positions(*idle)
                &&& sample@.in_range(idle.count()) ==> sample@.count() == idle.count()
            },
            !sample@.is_bounded() ==> sample@.window() == 2 * (queue.configured_ring_slots() as int - 1),
            sample@.is_bounded() == queue.requested_bounded_capacity().is_some(),
            bound matches Some(idle) ==> sample@.is_bounded() ==> sample@.in_range(idle.count()),
        opens_invariants any
        no_unwind;

    fn peek_single_op<'a, T, S: SlotStorage<T>>(
        consumer: &'a mut Consumer<T, Single, S>,
        canonical: Ghost<Consumer<T, Single, S>>,
        Tracked(view): Tracked<&'a mut ViewSeen>,
        Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> ((value, observation, receipt): BorrowedPeek<'a, T, Consumer<T, Single, S>, S>)
        requires
            old(consumer).spsc_attached_at(old(view)@) || old(consumer).mp_attached_at(old(view)@),
            front matches Some(offer) ==> old(consumer).mp_attached_at(old(view)@)
                && offer.visible_to(old(consumer), old(view)@),
            old(consumer).same_handle_as(&canonical@),
            old(history).handles().contains(canonical@),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events().push(Dispatch::Peek {
                peek_handle: canonical@,
                peek_result: observation@.1,
            }),
            observation@.0 == canonical@,
            observation@.1.is_some() == value.is_some(),
            value is Some ==> observation@.1.unwrap() == *value.unwrap(),
            receipt@.before == old(view)@,
            receipt@.item == observation@.1,
            receipt@.observed(old(consumer), final(view)@, front),
            receipt@.retained(old(consumer), final(consumer)),
            final(consumer).same_handle_as(old(consumer)),
            final(consumer).same_handle_as(&canonical@),
            final(consumer).requested_bounded_capacity() == old(consumer).requested_bounded_capacity(),
            final(consumer).droppable(final(view)@),
            final(view)@.contains(old(view)@),
            old(consumer).spsc_attached_at(old(view)@) ==> {
                &&& final(consumer).spsc_attached_at(final(view)@)
                &&& (old(consumer).spsc_held_peek() ==> value.is_some())
                &&& final(consumer).spsc_held_peek() == value.is_some()
            },
            old(consumer).mp_attached_at(old(view)@) ==> {
                &&& final(consumer).mp_attached_at(final(view)@)
                &&& (old(consumer).mp_held_peek() ==> value.is_some())
                &&& final(consumer).mp_held_peek() == value.is_some()
            },
        opens_invariants any;

    fn peek_multi_op<T, S: SlotStorage<T>, R, F: FnOnce(&T) -> R>(
        consumer: &Consumer<T, Multi, S>,
        look: F,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>,
        Tracked(extra): Tracked<Option<&Checkout>>,
        Tracked(idle): Tracked<Option<McIdle>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    ) -> ((value, observation, receipt, next): CallbackPeek<T, S, R, F, Consumer<T, Multi, S>>)
        requires
            consumer.spsc_ready() || consumer.mp_ready(),
            idle matches Some(token) ==> consumer.reserved_consumption(token),
            idle.is_none() ==> consumer.permits_shared(extra),
            front matches Some(offer) ==> consumer.mp_ready() && offer.visible_to(consumer, old(view)@),
            old(history).handles().contains(*consumer),
            forall|value: &T| #[trigger] call_requires(look, (value,)),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events().push(Dispatch::Peek {
                peek_handle: *consumer,
                peek_result: receipt@.item,
            }),
            receipt@.before == old(view)@,
            receipt@.observed(consumer, final(view)@, front),
            receipt@.item.is_some() == value.is_some(),
            value matches Some(r) ==> (exists|v: &T| Some(*v) == receipt@.item
                && #[trigger] call_ensures(look, (v,), r)),
            next@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& next@ matches Some(returned)
                &&& consumer.reserved_consumption(returned)
                &&& returned.published() == token.published()
                &&& receipt@.read.unwrap().position() == Some(token.published())
            },
            observation@ == (*consumer, look, value),
        opens_invariants any;

    fn peek_multi_once_op<T, S: SlotStorage<T>, R, F: FnOnce(&T) -> R>(
        consumer: &Consumer<T, Multi, S>,
        look: &mut Option<F>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>,
        Tracked(extra): Tracked<Option<&Checkout>>,
        Tracked(idle): Tracked<Option<McIdle>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    ) -> ((value, observation, receipt, next): CallbackPeek<T, S, R, F, Consumer<T, Multi, S>>)
        requires
            consumer.spsc_ready() || consumer.mp_ready(),
            idle matches Some(token) ==> consumer.reserved_consumption(token),
            idle.is_none() ==> consumer.permits_shared(extra),
            front matches Some(offer) ==> consumer.mp_ready() && offer.visible_to(consumer, old(view)@),
            old(look).is_some(),
            old(history).handles().contains(*consumer),
            forall|value: &T| #[trigger] call_requires(old(look).unwrap(), (value,)),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events().push(Dispatch::Peek {
                peek_handle: *consumer,
                peek_result: receipt@.item,
            }),
            receipt@.before == old(view)@,
            receipt@.observed(consumer, final(view)@, front),
            receipt@.item.is_some() == value.is_some(),
            value matches Some(r) ==> (exists|v: &T| Some(*v) == receipt@.item
                && #[trigger] call_ensures(old(look).unwrap(), (v,), r)),
            next@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& next@ matches Some(returned)
                &&& consumer.reserved_consumption(returned)
                &&& returned.published() == token.published()
                &&& receipt@.read.unwrap().position() == Some(token.published())
            },
            observation@ == (*consumer, old(look).unwrap(), value),
            value.is_some() ==> final(look).is_none(),
            value.is_none() ==> *final(look) == *old(look),
        opens_invariants any;

    fn clear_single_op<T, S: SlotStorage<T>>(
        consumer: &mut Consumer<T, Single, S>,
        canonical: Ghost<Consumer<T, Single, S>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(start): Tracked<ViewSeen>,
        Tracked(known): Tracked<Known<'_, T>>,
        Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> ((cleared, observation, receipt): ObservedClear<T, S>)
        requires
            old(consumer).spsc_attached_at(old(view)@) || old(consumer).mp_attached_at(old(view)@),
            old(consumer).same_handle_as(&canonical@),
            old(history).handles().contains(canonical@),
        ensures
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events().push(Dispatch::Clear {
                clear_handle: canonical@,
                clear_done: cleared,
            }),
            cleared,
            observation@ == canonical@,
            receipt@.before.contains(start@), receipt@.before.contains(old(view)@),
            receipt@.after == final(view)@, receipt@.observed(old(consumer), final(consumer), known),
            final(consumer).same_handle_as(old(consumer)),
            final(consumer).same_handle_as(&canonical@),
            final(consumer).requested_bounded_capacity() == old(consumer).requested_bounded_capacity(),
            final(consumer).droppable(final(view)@),
            final(view)@.contains(old(view)@),
            old(consumer).spsc_attached_at(old(view)@) ==> final(consumer).spsc_attached_at(final(view)@),
            old(consumer).mp_attached_at(old(view)@) ==> final(consumer).mp_attached_at(final(view)@),
        opens_invariants any;
}

#[inline]
#[allow(clippy::too_many_arguments, reason = "erased proof parameters vanish in native code")]
pub(super) fn drain_single<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool, D: DrainGuard>(
    consumer: &mut Consumer<T, Single, S>,
    canonical: Ghost<Consumer<T, Single, S>>,
    guard: &D,
    Tracked(payment): Tracked<&mut Payment>,
    consume: &mut C,
    stop: &mut Option<F>,
    limit: u64,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(prefix): Tracked<Option<&MpPublications<T>>>,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    Tracked(callbacks): Tracked<&mut CallbackHistory<(C, Option<F>)>>,
) -> ((count, observation, batch): ObservedDrain<T, Consumer<T, Single, S>, S>)
    requires
        drain_guard::ready(guard, *old(payment), &*old(consumer).arc(), old(consumer).mp_consumed()),
        old(consumer).spsc_attached_at(old(view)@) || old(consumer).mp_attached_at(old(view)@),
        old(consumer).same_handle_as(&canonical@),
        limit == 0 || callbacks_ready::<T, C, F>(*old(consume), *old(stop)),
        old(callbacks).current() == (*old(consume), *old(stop)),
        old(history).handles().contains(canonical@),
    ensures
        drain_guard::ready(guard, *final(payment), &*final(consumer).arc(), final(consumer).mp_consumed()),
        drain_guard::added(*old(payment), *final(payment), count as int),
        batch@.before == old(view)@,
        batch@.after == final(view)@,
        batch@.delivered(*old(consume)),
        batch@.tested(*old(stop)),
        batch@.observed(old(consumer), final(consumer), limit, count,
            if prefix.is_some() { Some(*prefix.unwrap()) } else { None }),
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Drain {
            drain_handle: canonical@,
            drain_limit: limit,
            drain_count: count,
        }),
        observation@ == (canonical@, limit, count),
        final(callbacks).identity() == old(callbacks).identity(),
        final(callbacks).initial() == old(callbacks).initial(),
        final(callbacks).handoffs() == old(callbacks).handoffs().push(
            ((*old(consume), *old(stop)), (*final(consume), *final(stop)))),
        final(consumer).same_handle_as(old(consumer)),
        final(consumer).same_handle_as(&canonical@),
        final(consumer).requested_bounded_capacity() == old(consumer).requested_bounded_capacity(),
        final(consumer).droppable(final(view)@),
        final(view)@.contains(old(view)@),
        old(consumer).spsc_attached_at(old(view)@) ==> final(consumer).spsc_attached_at(final(view)@),
        old(consumer).mp_attached_at(old(view)@) ==> final(consumer).mp_attached_at(final(view)@),
        *final(consume) == *old(consume),
        *final(stop) == *old(stop),
        count <= limit,
        final(stop).is_some() == old(stop).is_some(),
        limit == 0 || callbacks_ready::<T, C, F>(*final(consume), *final(stop)),
{
    PartitionBridge::drain_single_op(
        consumer, canonical, guard, Tracked(payment), consume, stop, limit, Tracked(view), Tracked(prefix), Tracked(history), Tracked(callbacks),
    )
}

#[inline]
#[allow(clippy::too_many_arguments, reason = "the drain view, publication prefix and checkout rights are erased")]
pub(super) fn drain_multi<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool>(
    consumer: &Consumer<T, Multi, S>,
    consume: &mut C,
    stop: &mut Option<F>,
    limit: u64,
    has_next_partition: bool,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(extra): Tracked<Option<&Checkout>>,
    Tracked(idle): Tracked<Option<McIdle>>,
    Tracked(prefix): Tracked<Option<MpPublications<T>>>,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    Tracked(callbacks): Tracked<&mut CallbackHistory<(C, Option<F>)>>,
) -> ((count, observation, batch, returned): SharedDrain<T, Consumer<T, Multi, S>, S>)
    requires
        consumer.spsc_ready() || consumer.mp_ready(),
        idle matches Some(token) ==> consumer.reserved_consumption(token),
        idle.is_none() ==> consumer.permits_shared(extra),
        limit == 0 || callbacks_ready::<T, C, F>(*old(consume), *old(stop)),
        old(callbacks).current() == (*old(consume), *old(stop)),
        old(history).handles().contains(*consumer),
    ensures
        batch@.before == old(view)@,
        batch@.after == final(view)@,
        batch@.delivered(*old(consume)),
        batch@.tested(*old(stop)),
        batch@.observed(consumer, consumer, limit, count, prefix),
        final(view)@.contains(old(view)@),
        returned@.is_some() == idle.is_some(),
        idle matches Some(token) ==> {
            &&& consumer.reserved_consumption(returned@.unwrap())
            &&& returned@.unwrap().published() == token.published() + count as int
            &&& (consumer.mp_ready() ==> forall |i: int| 0 <= i < count as int ==>
                (#[trigger] batch@.mp[i]).position() == token.published() + i)
            &&& (consumer.spsc_ready() ==> forall |i: int| 0 <= i < count as int ==>
                (#[trigger] batch@.spsc[i]).ticket() == token.published() + i)
            &&& (batch@.miss matches Some(read) ==> read.position() == Some(returned@.unwrap().published()))
            &&& (batch@.stop matches Some(read) ==> read.position() == Some(returned@.unwrap().published()))
        },
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Drain {
            drain_handle: *consumer,
            drain_limit: limit,
            drain_count: count,
        }),
        observation@ == (*consumer, limit, count),
        final(callbacks).identity() == old(callbacks).identity(),
        final(callbacks).initial() == old(callbacks).initial(),
        final(callbacks).handoffs() == old(callbacks).handoffs().push(
            ((*old(consume), *old(stop)), (*final(consume), *final(stop)))),
        *final(consume) == *old(consume),
        *final(stop) == *old(stop),
        count <= limit,
        final(stop).is_some() == old(stop).is_some(),
        limit == 0 || callbacks_ready::<T, C, F>(*final(consume), *final(stop)),
{
    PartitionBridge::drain_multi_op(
        consumer, consume, stop, limit, has_next_partition,
        Tracked(view), Tracked(extra), Tracked(idle), Tracked(prefix), Tracked(history), Tracked(callbacks),
    )
}

#[inline]
pub(super) fn poll_single<T, S: SlotStorage<T>>(
    consumer: &mut Consumer<T, Single, S>,
    canonical: Ghost<Consumer<T, Single, S>>,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
) -> ((result, observation, receipt): ObservedPoll<T, Consumer<T, Single, S>, S>)
    requires
        old(consumer).spsc_attached_at(old(view)@) || old(consumer).mp_attached_at(old(view)@),
        old(consumer).same_handle_as(&canonical@),
        old(history).handles().contains(canonical@),
        front matches Some(offer) ==> old(consumer).mp_attached_at(old(view)@)
            && offer.visible_to(old(consumer), old(view)@),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Poll {
            poll_handle: canonical@,
            poll_result: result,
        }),
        observation@ == (canonical@, result),
        receipt@.before == old(view)@,
        receipt@.after == final(view)@,
        receipt@.observed(old(consumer), final(consumer), result, front),
        final(consumer).same_handle_as(old(consumer)),
        final(consumer).same_handle_as(&canonical@),
        final(consumer).requested_bounded_capacity() == old(consumer).requested_bounded_capacity(),
        final(consumer).droppable(final(view)@),
        final(view)@.contains(old(view)@),
        old(consumer).spsc_attached_at(old(view)@) ==> final(consumer).spsc_attached_at(final(view)@),
        old(consumer).mp_attached_at(old(view)@) ==> final(consumer).mp_attached_at(final(view)@),
{
    PartitionBridge::poll_single_op(consumer, canonical, Tracked(view), Tracked(front), Tracked(history))
}

#[inline]
pub(super) fn poll_multi<T, S: SlotStorage<T>>(
    consumer: &Consumer<T, Multi, S>,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>,
    Tracked(extra): Tracked<Option<&Checkout>>,
    Tracked(idle): Tracked<Option<McIdle>>,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
) -> ((result, observation, receipt, next): SharedPoll<T, S>)
    requires
        consumer.spsc_ready() || consumer.mp_ready(),
        front matches Some(offer) ==> consumer.mp_ready() && offer.visible_to(consumer, old(view)@),
        idle.is_none() ==> consumer.permits_shared(extra),
        idle matches Some(token) ==> consumer.reserved_consumption(token),
        old(history).handles().contains(*consumer),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Poll {
            poll_handle: *consumer,
            poll_result: result,
        }),
        observation@ == (*consumer, result),
        receipt@.before == old(view)@,
        receipt@.after == final(view)@,
        receipt@.observed(consumer, consumer, result, front),
        next@.is_some() == idle.is_some(),
        idle matches Some(token) ==> {
            &&& next@ matches Some(returned)
            &&& consumer.reserved_consumption(returned)
            &&& receipt@.read.unwrap().position() == Some(token.published())
            &&& returned.published() == token.published() + (if result.is_some() { 1int } else { 0int })
        },
{
    PartitionBridge::poll_multi_op(consumer, Tracked(view), Tracked(front), Tracked(extra), Tracked(idle), Tracked(history))
}

#[inline]
pub(super) fn queue_size<T, P: Role, C: Role, S: SlotStorage<T>>(
    queue: &Queue<T, P, C, S>,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(bound): Tracked<Option<&IdleSize>>,
) -> ((size, observation, sample): QueueSample<u64, Queue<T, P, C, S>>)
    requires
        queue.spsc_ready() || queue.mp_ready(),
        bound matches Some(idle) ==> queue.size_ready(*idle, old(view)@),
    ensures
        observation@ == (*queue, size),
        queue.sampled_size(sample@, old(view)@, final(view)@),
        final(view)@.contains(old(view)@),
        size == sample@.count(),
        bound matches Some(idle) ==> {
            &&& sample@.positions(*idle)
            &&& sample@.in_range(idle.count()) ==> sample@.count() == idle.count()
        },
        !sample@.is_bounded() ==> sample@.window() == 2 * (queue.configured_ring_slots() as int - 1),
        sample@.is_bounded() == queue.requested_bounded_capacity().is_some(),
        bound matches Some(idle) ==> sample@.is_bounded() ==> sample@.in_range(idle.count()),
        size < (1u64 << 63),
{
    PartitionBridge::queue_size_op(queue, Tracked(view), Tracked(bound))
}

#[inline]
pub(super) fn queue_is_empty<T, P: Role, C: Role, S: SlotStorage<T>>(
    queue: &Queue<T, P, C, S>,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(bound): Tracked<Option<&IdleSize>>,
) -> ((empty, observation, sample): QueueSample<bool, Queue<T, P, C, S>>)
    requires
        queue.spsc_ready() || queue.mp_ready(),
        bound matches Some(idle) ==> queue.size_ready(*idle, old(view)@),
    ensures
        observation@ == (*queue, empty),
        queue.sampled_size(sample@, old(view)@, final(view)@),
        final(view)@.contains(old(view)@),
        empty == (sample@.count() == 0),
        bound matches Some(idle) ==> {
            &&& sample@.positions(*idle)
            &&& sample@.in_range(idle.count()) ==> sample@.count() == idle.count()
        },
        !sample@.is_bounded() ==> sample@.window() == 2 * (queue.configured_ring_slots() as int - 1),
        sample@.is_bounded() == queue.requested_bounded_capacity().is_some(),
        bound matches Some(idle) ==> sample@.is_bounded() ==> sample@.in_range(idle.count()),
{
    PartitionBridge::queue_is_empty_op(queue, Tracked(view), Tracked(bound))
}

#[inline]
pub(super) fn peek_single<'a, T, S: SlotStorage<T>>(
    consumer: &'a mut Consumer<T, Single, S>,
    canonical: Ghost<Consumer<T, Single, S>>,
    Tracked(view): Tracked<&'a mut ViewSeen>,
    Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
) -> ((value, observation, receipt): BorrowedPeek<'a, T, Consumer<T, Single, S>, S>)
    requires
        old(consumer).spsc_attached_at(old(view)@) || old(consumer).mp_attached_at(old(view)@),
        front matches Some(offer) ==> old(consumer).mp_attached_at(old(view)@)
            && offer.visible_to(old(consumer), old(view)@),
        old(consumer).same_handle_as(&canonical@),
        old(history).handles().contains(canonical@),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Peek {
            peek_handle: canonical@,
            peek_result: observation@.1,
        }),
        observation@.0 == canonical@,
        observation@.1.is_some() == value.is_some(),
        value is Some ==> observation@.1.unwrap() == *value.unwrap(),
        receipt@.before == old(view)@,
        receipt@.item == observation@.1,
        receipt@.observed(old(consumer), final(view)@, front),
        receipt@.retained(old(consumer), final(consumer)),
        final(consumer).same_handle_as(old(consumer)),
        final(consumer).same_handle_as(&canonical@),
        final(consumer).requested_bounded_capacity() == old(consumer).requested_bounded_capacity(),
        final(consumer).droppable(final(view)@),
        final(view)@.contains(old(view)@),
        old(consumer).spsc_attached_at(old(view)@) ==> {
            &&& final(consumer).spsc_attached_at(final(view)@)
            &&& (old(consumer).spsc_held_peek() ==> value.is_some())
            &&& final(consumer).spsc_held_peek() == value.is_some()
        },
        old(consumer).mp_attached_at(old(view)@) ==> {
            &&& final(consumer).mp_attached_at(final(view)@)
            &&& (old(consumer).mp_held_peek() ==> value.is_some())
            &&& final(consumer).mp_held_peek() == value.is_some()
        },
{
    PartitionBridge::peek_single_op(consumer, canonical, Tracked(view), Tracked(front), Tracked(history))
}

#[inline]
pub(super) fn peek_multi<T, S: SlotStorage<T>, R, F: FnOnce(&T) -> R>(
    consumer: &Consumer<T, Multi, S>,
    look: F,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>,
    Tracked(extra): Tracked<Option<&Checkout>>,
    Tracked(idle): Tracked<Option<McIdle>>,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
) -> ((value, observation, receipt, next): CallbackPeek<T, S, R, F, Consumer<T, Multi, S>>)
    requires
        consumer.spsc_ready() || consumer.mp_ready(),
        idle matches Some(token) ==> consumer.reserved_consumption(token),
        idle.is_none() ==> consumer.permits_shared(extra),
        front matches Some(offer) ==> consumer.mp_ready() && offer.visible_to(consumer, old(view)@),
        old(history).handles().contains(*consumer),
        forall|value: &T| #[trigger] call_requires(look, (value,)),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Peek {
            peek_handle: *consumer,
            peek_result: receipt@.item,
        }),
        receipt@.before == old(view)@,
        receipt@.observed(consumer, final(view)@, front),
        receipt@.item.is_some() == value.is_some(),
        value matches Some(r) ==> (exists|v: &T| Some(*v) == receipt@.item
            && #[trigger] call_ensures(look, (v,), r)),
        next@.is_some() == idle.is_some(),
        idle matches Some(token) ==> {
            &&& next@ matches Some(returned)
            &&& consumer.reserved_consumption(returned)
            &&& returned.published() == token.published()
            &&& receipt@.read.unwrap().position() == Some(token.published())
        },
        observation@ == (*consumer, look, value),
{
    PartitionBridge::peek_multi_op(
        consumer, look, Tracked(view), Tracked(front), Tracked(extra), Tracked(idle), Tracked(history),
    )
}

#[inline]
pub(super) fn peek_multi_once<T, S: SlotStorage<T>, R, F: FnOnce(&T) -> R>(
    consumer: &Consumer<T, Multi, S>,
    look: &mut Option<F>,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>,
    Tracked(extra): Tracked<Option<&Checkout>>,
    Tracked(idle): Tracked<Option<McIdle>>,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
) -> ((value, observation, receipt, next): CallbackPeek<T, S, R, F, Consumer<T, Multi, S>>)
    requires
        consumer.spsc_ready() || consumer.mp_ready(),
        idle matches Some(token) ==> consumer.reserved_consumption(token),
        idle.is_none() ==> consumer.permits_shared(extra),
        front matches Some(offer) ==> consumer.mp_ready() && offer.visible_to(consumer, old(view)@),
        old(look).is_some(),
        old(history).handles().contains(*consumer),
        forall|value: &T| #[trigger] call_requires(old(look).unwrap(), (value,)),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Peek {
            peek_handle: *consumer,
            peek_result: receipt@.item,
        }),
        receipt@.before == old(view)@,
        receipt@.observed(consumer, final(view)@, front),
        receipt@.item.is_some() == value.is_some(),
        value matches Some(r) ==> (exists|v: &T| Some(*v) == receipt@.item
            && #[trigger] call_ensures(old(look).unwrap(), (v,), r)),
        next@.is_some() == idle.is_some(),
        idle matches Some(token) ==> {
            &&& next@ matches Some(returned)
            &&& consumer.reserved_consumption(returned)
            &&& returned.published() == token.published()
            &&& receipt@.read.unwrap().position() == Some(token.published())
        },
        observation@ == (*consumer, old(look).unwrap(), value),
        value.is_some() ==> final(look).is_none(),
        value.is_none() ==> *final(look) == *old(look),
{
    PartitionBridge::peek_multi_once_op(
        consumer, look, Tracked(view), Tracked(front), Tracked(extra), Tracked(idle), Tracked(history),
    )
}

#[inline]
pub(super) fn clear_single<T, S: SlotStorage<T>>(
    consumer: &mut Consumer<T, Single, S>,
    canonical: Ghost<Consumer<T, Single, S>>,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(start): Tracked<ViewSeen>,
    Tracked(known): Tracked<Known<'_, T>>,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
) -> ((cleared, observation, receipt): ObservedClear<T, S>)
    requires
        old(consumer).spsc_attached_at(old(view)@) || old(consumer).mp_attached_at(old(view)@),
        old(consumer).same_handle_as(&canonical@),
        old(history).handles().contains(canonical@),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Clear {
            clear_handle: canonical@,
            clear_done: cleared,
        }),
        cleared,
        observation@ == canonical@,
        receipt@.before.contains(start@), receipt@.before.contains(old(view)@),
        receipt@.after == final(view)@, receipt@.observed(old(consumer), final(consumer), known),
        final(consumer).same_handle_as(old(consumer)),
        final(consumer).same_handle_as(&canonical@),
        final(consumer).requested_bounded_capacity() == old(consumer).requested_bounded_capacity(),
        final(consumer).droppable(final(view)@),
        final(view)@.contains(old(view)@),
        old(consumer).spsc_attached_at(old(view)@) ==> final(consumer).spsc_attached_at(final(view)@),
        old(consumer).mp_attached_at(old(view)@) ==> final(consumer).mp_attached_at(final(view)@),
{
    PartitionBridge::clear_single_op(
        consumer, canonical, Tracked(view), Tracked(start), Tracked(known), Tracked(history),
    )
}

broadcast proof fn consumer_same_handle_trans<T, S: SlotStorage<T>>(
    a: Consumer<T, Single, S>,
    b: Consumer<T, Single, S>,
    c: Consumer<T, Single, S>,
)
    requires
        #[trigger] a.same_handle_as(&b),
        #[trigger] b.same_handle_as(&c),
    ensures
        a.same_handle_as(&c),
{
    a.same_handle_trans(&b, &c);
}

} // verus!

#[verus_verify]
impl PartitionOps for PartitionBridge {
    #[inline(always)]
    fn drain_single_op<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool, D: DrainGuard>(
        consumer: &mut Consumer<T, Single, S>,
        _canonical: Ghost<Consumer<T, Single, S>>,
        guard: &D,
        _payment: Tracked<&mut Payment>,
        consume: &mut C,
        stop: &mut Option<F>,
        limit: u64,
        _view: Tracked<&mut ViewSeen>,
        _prefix: Tracked<Option<&MpPublications<T>>>,
        _history: Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
        _callbacks: Tracked<&mut CallbackHistory<(C, Option<F>)>>,
    ) -> ObservedDrain<T, Consumer<T, Single, S>, S> {
        proof_decl! {
            let tracked view = _view.get();
            let tracked history = _history.get();
            let tracked callbacks = _callbacks.get();
            let ghost before = view@;
            let tracked _spsc_deqs;
            let tracked miss;
            let tracked rejected;
            let ghost items: Seq<T>;
            let ghost stopped: Option<T>;
            let tracked _empty;
            let tracked _mp_deqs;
            let tracked _mp_head;
        }
        let count = match stop.as_mut() {
            Some(predicate) => {
                proof_decl! { let ghost _trace; }
                let delivered = {
                    proof_with! {
                        Tracked(&mut *view), _prefix, _payment => (Tracked(_spsc_deqs), Ghost(_trace), Tracked(_empty), Tracked(_mp_deqs), Tracked(_mp_head), Tracked(miss), Tracked(rejected))
                    }
                    consumer.drain_while_mut(guard, consume, predicate, limit)
                };
                proof! {
                    items = _trace.deliveries.map_values(|step: (C, T, C)| step.1);
                    stopped = if _trace.checked.len() > delivered { Some(_trace.checked[delivered as int].1) } else { None };
                    assert forall |i: int| 0 <= i < delivered implies
                        #[trigger] call_ensures(*old(consume), (items[i],), ()) by {
                        assert(_trace.deliveries[i].1 == items[i]);
                    }
                    assert forall |i: int| 0 <= i < delivered implies {
                        let item = #[trigger] items[i];
                        exists |v: &T| *v == item && #[trigger] call_ensures(old(stop).unwrap(), (v,), false)
                    } by {
                        assert(_trace.checked[i].1 == items[i]);
                    }
                }
                delivered
            }
            None => {
                proof_decl! { let ghost _trace; }
                let mut never_stop =
                    verus_exec_expr! { |_x: &T| -> (res: bool) ensures !res { false } };
                let delivered = {
                    proof_with! {
                        Tracked(&mut *view), _prefix, _payment => (Tracked(_spsc_deqs), Ghost(_trace), Tracked(_empty), Tracked(_mp_deqs), Tracked(_mp_head), Tracked(miss), Tracked(rejected))
                    }
                    consumer.drain_while_mut(guard, consume, &mut never_stop, limit)
                };
                proof! {
                    items = _trace.deliveries.map_values(|step: (C, T, C)| step.1);
                    stopped = if _trace.checked.len() > delivered { Some(_trace.checked[delivered as int].1) } else { None };
                    assert forall |i: int| 0 <= i < delivered implies
                        #[trigger] call_ensures(*old(consume), (items[i],), ()) by {
                        assert(_trace.deliveries[i].1 == items[i]);
                    }
                    if stopped.is_some() {
                        let checked = _trace.checked[delivered as int];
                        let v = choose |v: &T| *v == checked.1 && #[trigger] call_ensures(checked.0, (v,), true);
                        assert(false);
                    }
                }
                delivered
            }
        };
        proof_decl! {
            Single::requires_exclusive_ownership();
            let tracked held = if stopped.is_some() && old(consumer).spsc_attached_at(before) {
                Some(consumer.retained_spsc_front(view@))
            } else { None };
            let tracked batch = PartitionBatch {
                before, after: view@, items, stopped, spsc: _spsc_deqs, mp: _mp_deqs,
                head: _mp_head, empty: _empty, held, miss, stop: rejected,
            };
            consumer.same_handle_trans(old(consumer), &_canonical@);
            history.append(Dispatch::Drain {
                drain_handle: _canonical@,
                drain_limit: limit,
                drain_count: count,
            });
            callbacks.append((*consume, *stop));
        }
        (
            count,
            verus_exec_expr! { Ghost((_canonical@, limit, count)) },
            verus_exec_expr! { Tracked(batch) },
        )
    }

    #[inline(always)]
    fn drain_multi_op<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool>(
        consumer: &Consumer<T, Multi, S>,
        consume: &mut C,
        stop: &mut Option<F>,
        limit: u64,
        has_next_partition: bool,
        _view: Tracked<&mut ViewSeen>,
        _extra: Tracked<Option<&Checkout>>,
        _idle: Tracked<Option<McIdle>>,
        _prefix: Tracked<Option<MpPublications<T>>>,
        _history: Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
        _callbacks: Tracked<&mut CallbackHistory<(C, Option<F>)>>,
    ) -> SharedDrain<T, Consumer<T, Multi, S>, S> {
        proof_decl! {
            let tracked view = _view.get();
            let tracked history = _history.get();
            let tracked callbacks = _callbacks.get();
            let ghost before = view@;
            let tracked _spsc_deqs;
            let tracked miss;
            let tracked rejected;
            let tracked _mp_deqs;
            let tracked _mp_head;
            let ghost _items;
            let ghost _stopped;
            let tracked returned;
        }
        let count = match stop.as_mut() {
            Some(predicate) => {
                proof_with! {
                    Tracked(&mut *view), _extra, _idle, _prefix => (Tracked(_spsc_deqs), Tracked(_mp_deqs), Tracked(_mp_head), Ghost(_items), Ghost(_stopped), Tracked(returned), Tracked(miss), Tracked(rejected))
                }
                consumer.drain_while_mut(consume, predicate, limit, has_next_partition)
            }
            None => {
                let mut never_stop =
                    verus_exec_expr! { |_x: &T| -> (res: bool) ensures !res { false } };
                let delivered = {
                    proof_with! {
                        Tracked(&mut *view), _extra, _idle, _prefix => (Tracked(_spsc_deqs), Tracked(_mp_deqs), Tracked(_mp_head), Ghost(_items), Ghost(_stopped), Tracked(returned), Tracked(miss), Tracked(rejected))
                    }
                    consumer.drain_while_mut(consume, &mut never_stop, limit, has_next_partition)
                };
                proof! {
                    if _stopped.is_some() {
                        let item = _stopped.unwrap();
                        let witness = choose |v: &T| *v == item && #[trigger] call_ensures(never_stop, (v,), true);
                        assert(false);
                    }
                }
                delivered
            }
        };
        proof_decl! {
            Multi::permits_shared_ownership();
            let tracked batch = PartitionBatch {
                before, after: view@, items: _items, stopped: _stopped, spsc: _spsc_deqs, mp: _mp_deqs,
                head: _mp_head, empty: None, held: None, miss, stop: rejected,
            };
            if let Some(test) = *old(stop) {
                assert forall |j: int| 0 <= j < batch.items.len() implies {
                    let item = #[trigger] batch.items[j];
                    exists |v: &T| *v == item && #[trigger] call_ensures(test, (v,), false)
                } by {
                    let value = _items[j];
                    assert(call_ensures(test, (&value,), false));
                }
                if let Some(item) = batch.stopped {
                    assert(exists |v: &T| *v == item && #[trigger] call_ensures(test, (v,), true));
                }
            } else {
                assert(batch.stopped.is_none());
            }
            assert(batch.tested(*old(stop)));
            history.append(Dispatch::Drain {
                drain_handle: *consumer,
                drain_limit: limit,
                drain_count: count,
            });
            callbacks.append((*consume, *stop));
        }
        (
            count,
            verus_exec_expr! { Ghost((*consumer, limit, count)) },
            verus_exec_expr! { Tracked(batch) },
            verus_exec_expr! { Tracked(returned) },
        )
    }

    #[inline(always)]
    fn poll_single_op<T, S: SlotStorage<T>>(
        consumer: &mut Consumer<T, Single, S>,
        _canonical: Ghost<Consumer<T, Single, S>>,
        _view: Tracked<&mut ViewSeen>,
        _front: Tracked<Option<&MpOfferReceipt<T, S>>>,
        _history: Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> ObservedPoll<T, Consumer<T, Single, S>, S> {
        proof_decl! {
            let tracked view = _view.get();
            let ghost before = view@;
            let tracked read;
            let tracked history = _history.get();
            let tracked _spsc_deq;
            let tracked _spsc_empty;
            let tracked _mp_deq;
            let tracked _mp_head;
        }
        let result = {
            proof_with! { Tracked(&mut *view), _front => (Tracked(_spsc_deq), Tracked(_spsc_empty), Tracked(_mp_deq), Tracked(_mp_head), Tracked(read)) }
            consumer.poll()
        };
        proof_decl! {
            Single::requires_exclusive_ownership();
            ThreadView::contains_refl(before);
            ThreadView::contains_refl(view@);
            consumer.same_handle_trans(old(consumer), &_canonical@);
            history.append(Dispatch::Poll {
                poll_handle: _canonical@,
                poll_result: result,
            });
            let tracked receipt = PartitionPoll {
                before, after: view@, spsc: _spsc_deq, empty: _spsc_empty,
                mp: _mp_deq, head: _mp_head, read,
            };
        }
        (
            result,
            verus_exec_expr! { Ghost((_canonical@, result)) },
            verus_exec_expr! { Tracked(receipt) },
        )
    }

    #[inline(always)]
    fn poll_multi_op<T, S: SlotStorage<T>>(
        consumer: &Consumer<T, Multi, S>,
        _view: Tracked<&mut ViewSeen>,
        _front: Tracked<Option<&MpOfferReceipt<T, S>>>,
        _extra: Tracked<Option<&Checkout>>,
        _idle: Tracked<Option<McIdle>>,
        _history: Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    ) -> SharedPoll<T, S> {
        proof_decl! {
            let tracked view = _view.get();
            let ghost before = view@;
            let tracked read;
            let tracked next;
            let tracked history = _history.get();
            let tracked _spsc_deq;
            let tracked _mp_deq;
            let tracked _mp_head;
        }
        let result = {
            proof_with! { Tracked(&mut *view), _extra, _idle, _front => (Tracked(_spsc_deq), Tracked(_mp_deq), Tracked(_mp_head), Tracked(next), Tracked(read)) }
            consumer.poll()
        };
        proof_decl! {
            Multi::permits_shared_ownership();
            ThreadView::contains_refl(before);
            ThreadView::contains_refl(view@);
            history.append(Dispatch::Poll {
                poll_handle: *consumer,
                poll_result: result,
            });
            let tracked receipt = PartitionPoll {
                before, after: view@, spsc: _spsc_deq, empty: None,
                mp: _mp_deq, head: _mp_head, read: Some(read),
            };
        }
        (
            result,
            verus_exec_expr! { Ghost((*consumer, result)) },
            verus_exec_expr! { Tracked(receipt) },
            verus_exec_expr! { Tracked(next) },
        )
    }

    #[inline(always)]
    fn queue_size_op<T, P: Role, C: Role, S: SlotStorage<T>>(
        queue: &Queue<T, P, C, S>,
        _view: Tracked<&mut ViewSeen>,
        _bound: Tracked<Option<&IdleSize>>,
    ) -> QueueSample<u64, Queue<T, P, C, S>> {
        proof_decl! {
            let tracked view = _view.get();
            let ghost sample;
        }
        let size = {
            proof_with! { Tracked(view), _bound => Ghost(sample) }
            queue.size_long()
        };
        (
            size,
            verus_exec_expr! { Ghost((*queue, size)) },
            verus_exec_expr! { Ghost(sample) },
        )
    }

    #[inline(always)]
    fn queue_is_empty_op<T, P: Role, C: Role, S: SlotStorage<T>>(
        queue: &Queue<T, P, C, S>,
        _view: Tracked<&mut ViewSeen>,
        _bound: Tracked<Option<&IdleSize>>,
    ) -> QueueSample<bool, Queue<T, P, C, S>> {
        proof_decl! {
            let tracked view = _view.get();
            let ghost sample;
        }
        let empty = {
            proof_with! { Tracked(view), _bound => Ghost(sample) }
            queue.is_empty()
        };
        (
            empty,
            verus_exec_expr! { Ghost((*queue, empty)) },
            verus_exec_expr! { Ghost(sample) },
        )
    }

    #[inline(always)]
    fn peek_single_op<'a, T, S: SlotStorage<T>>(
        consumer: &'a mut Consumer<T, Single, S>,
        _canonical: Ghost<Consumer<T, Single, S>>,
        _view: Tracked<&'a mut ViewSeen>,
        _front: Tracked<Option<&MpOfferReceipt<T, S>>>,
        _history: Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> BorrowedPeek<'a, T, Consumer<T, Single, S>, S> {
        proof_decl! {
            broadcast use consumer_same_handle_trans;
            Single::requires_exclusive_ownership();
            let tracked view: &'a mut ViewSeen = _view.get();
            let tracked history = _history.get();
            let ghost before = view@;
            let tracked read;
            let tracked pk;
            let tracked _empty;
        }
        let value = {
            proof_with! { Tracked(&mut *view), _front => (Tracked(pk), Tracked(_empty), Tracked(read)) }
            consumer.peek()
        };
        proof_decl! {
            let ghost observed = match value {
                Some(item) => Some(*item),
                None => None,
            };
            let tracked spsc = if pk.is_some() {
                Some(pk.tracked_unwrap().into_observation())
            } else {
                None
            };
            let tracked receipt = PartitionPeek {
                before, item: observed, spsc, empty: _empty, read,
            };
            history.append(Dispatch::Peek {
                peek_handle: _canonical@,
                peek_result: observed,
            });
        }
        (
            value,
            verus_exec_expr! { Ghost((_canonical@, observed)) },
            verus_exec_expr! { Tracked(receipt) },
        )
    }

    #[inline(always)]
    fn peek_multi_op<T, S: SlotStorage<T>, R, F: FnOnce(&T) -> R>(
        consumer: &Consumer<T, Multi, S>,
        look: F,
        _view: Tracked<&mut ViewSeen>,
        _front: Tracked<Option<&MpOfferReceipt<T, S>>>,
        _extra: Tracked<Option<&Checkout>>,
        _idle: Tracked<Option<McIdle>>,
        _history: Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    ) -> CallbackPeek<T, S, R, F, Consumer<T, Multi, S>> {
        proof_decl! {
            let ghost supplied = look;
            Multi::permits_shared_ownership();
            let tracked view = _view.get();
            let ghost before = view@;
            let tracked next;
            let tracked sample;
            let tracked history = _history.get();
            let ghost read;
        }
        let value = {
            proof_with! {
                Tracked(&mut *view), _extra, _idle, _front => (Ghost(read), Tracked(next), Tracked(sample))
            }
            consumer.peek_with(look)
        };
        proof_decl! {
            let tracked receipt = PartitionPeek {
                before, item: read, spsc: None, empty: None, read: Some(sample),
            };
            history.append(Dispatch::Peek {
                peek_handle: *consumer,
                peek_result: read,
            });
            if value is Some {
                let ghost r = value->Some_0;
                let ghost item = read.unwrap();
                let ghost w = choose|v: &T| *v == item && #[trigger] call_ensures(supplied, (v,), r);
                assert(*w == item && call_ensures(supplied, (w,), r));
            }
        }
        (
            value,
            verus_exec_expr! { Ghost((*consumer, supplied, value)) },
            verus_exec_expr! { Tracked(receipt) },
            verus_exec_expr! { Tracked(next) },
        )
    }

    #[inline(always)]
    fn peek_multi_once_op<T, S: SlotStorage<T>, R, F: FnOnce(&T) -> R>(
        consumer: &Consumer<T, Multi, S>,
        look: &mut Option<F>,
        _view: Tracked<&mut ViewSeen>,
        _front: Tracked<Option<&MpOfferReceipt<T, S>>>,
        _extra: Tracked<Option<&Checkout>>,
        _idle: Tracked<Option<McIdle>>,
        _history: Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    ) -> CallbackPeek<T, S, R, F, Consumer<T, Multi, S>> {
        proof_decl! {
            let ghost supplied = look.unwrap();
            Multi::permits_shared_ownership();
            let tracked view = _view.get();
            let ghost before = view@;
            let tracked next;
            let tracked sample;
            let tracked history = _history.get();
            let ghost read;
        }
        let callback = look.take().unwrap();
        let outcome = {
            proof_with! {
                Tracked(&mut *view), _extra, _idle, _front => (Ghost(read), Tracked(next), Tracked(sample))
            }
            consumer.peek_with_inner(callback)
        };
        let value = if outcome.is_ok() {
            outcome.ok()
        } else {
            *look = outcome.err();
            None
        };
        proof_decl! {
            let tracked receipt = PartitionPeek {
                before, item: read, spsc: None, empty: None, read: Some(sample),
            };
            history.append(Dispatch::Peek {
                peek_handle: *consumer,
                peek_result: read,
            });
            if value is Some {
                let ghost r = value->Some_0;
                let ghost item = read.unwrap();
                let ghost w = choose|v: &T| *v == item && #[trigger] call_ensures(supplied, (v,), r);
                assert(*w == item && call_ensures(supplied, (w,), r));
            }
        }
        (
            value,
            verus_exec_expr! { Ghost((*consumer, supplied, value)) },
            verus_exec_expr! { Tracked(receipt) },
            verus_exec_expr! { Tracked(next) },
        )
    }

    #[inline(always)]
    fn clear_single_op<T, S: SlotStorage<T>>(
        consumer: &mut Consumer<T, Single, S>,
        _canonical: Ghost<Consumer<T, Single, S>>,
        _view: Tracked<&mut ViewSeen>,
        _start: Tracked<ViewSeen>,
        _known: Tracked<Known<'_, T>>,
        _history: Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    ) -> ObservedClear<T, S> {
        proof_decl! {
            let tracked view = _view.get();
            let tracked history = _history.get();
            let ghost earlier = view@;
            *view = view.join(_start.get());
            if consumer.spsc_attached_at(earlier) {
                consumer.spsc_attached_later(earlier, view@);
            }
            if consumer.mp_attached_at(earlier) {
                consumer.mp_attached_later(earlier, view@);
            }
            let tracked batch;
        }
        {
            proof_with! { Tracked(&mut *view), _known => Tracked(batch) }
            consumer.clear();
        }
        proof! {
            ThreadView::contains_trans(view@, batch.before, earlier);
            consumer.same_handle_trans(old(consumer), &_canonical@);
            history.append(Dispatch::Clear {
                clear_handle: _canonical@,
                clear_done: true,
            });
        }
        (
            true,
            verus_exec_expr! { Ghost(_canonical@) },
            verus_exec_expr! { Tracked(batch) },
        )
    }
}

#[verus_verify]
#[inline]
#[verus_spec(out =>
    with Ghost(canonical): Ghost<Producer<T, Single, S>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(history): Tracked<&mut DispatchHistory<Producer<T, Single, S>, T>>
        -> receipt: Tracked<Option<SpscEnqueue<T, S>>>
    requires
        old(producer).spsc_attached_at(old(view)@),
        old(producer).same_handle_as(&canonical),
        old(history).handles().contains(canonical),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Offer {
            offer_handle: canonical,
            offer_item: item,
            offer_result: out.0,
        }),
        out.1@ == (canonical, item, out.0),
        final(producer).same_handle_as(old(producer)),
        final(producer).same_handle_as(&canonical),
        final(producer).requested_bounded_capacity() == old(producer).requested_bounded_capacity(),
        final(producer).spsc_registry() == old(producer).spsc_registry(),
        final(producer).spsc_attached_at(final(view)@),
        final(producer).droppable(final(view)@),
        final(view)@.contains(old(view)@),
        old(producer).requested_bounded_capacity().is_none() ==> out.0 == Ok(()),
        out.0.is_ok() == receipt@.is_some(),
        out.0 matches Ok(()) ==> {
            &&& final(producer).spsc_ticket() == old(producer).spsc_ticket() + 1
            &&& (forall |t: int| t != old(producer).spsc_ticket() ==>
                #[trigger] final(producer).enqueued_ticket(t) == old(producer).enqueued_ticket(t))
            &&& final(producer).enqueued_ticket(old(producer).spsc_ticket()) matches Some(stored)
                && stored.registry() == old(producer).spsc_registry()
                && stored.ticket() == old(producer).spsc_ticket()
                && stored.item() == item
                && final(view)@.contains(stored.published_view())
            &&& receipt@ matches Some(enq)
                && enq.registry() == old(producer).spsc_registry()
                && enq.ticket() == old(producer).spsc_ticket()
                && enq.item() == item
                && final(view)@.contains(enq.published_view())
        },
        out.0 matches Err(refused) ==> refused == item,
    opens_invariants any
)]
pub(super) fn offer_single<T, S: SlotStorage<T>>(
    producer: &mut Producer<T, Single, S>,
    item: T,
) -> ObservedOffer<T, Producer<T, Single, S>> {
    proof_decl! {
        let ghost supplied = item;
        let tracked receipt;
    }
    let result = {
        proof_with! { Tracked(view) => Tracked(receipt) }
        producer.offer(item)
    };
    proof! {
        producer.same_handle_trans(old(producer), &canonical);
        history.append(Dispatch::Offer {
            offer_handle: canonical,
            offer_item: supplied,
            offer_result: result,
        });
    }
    proof_with! { |= Tracked(receipt) }
    (
        result,
        verus_exec_expr! { Ghost((canonical, supplied, result)) },
    )
}

#[verus_verify]
#[inline]
#[verus_spec(out =>
    with Tracked(session): Tracked<&MpLiveSession<T, S>>,
        Tracked(observer): Tracked<&MpCycleObserver>,
        Tracked(budget): Tracked<&mut MpCycleBudget>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(history): Tracked<&mut DispatchHistory<Producer<T, Multi, S>, T>>
        -> receipt: Tracked<MpOfferReceipt<T, S>>
    requires
        old(history).handles().contains(*producer),
        session.matches_producer(producer),
        session.owns_budget(old(budget)),
        session.observer_ready(observer, old(view)@),
        old(budget).remaining() >= 2,
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Offer {
            offer_handle: *producer,
            offer_item: item,
            offer_result: out.0,
        }),
        out.1@ == (*producer, item, out.0),
        final(view)@.contains(old(view)@),
        session.observer_ready(observer, final(view)@),
        session.owns_budget(final(budget)),
        !session.is_bounded() ==> out.0 == Ok::<(), T>(()),
        receipt@.accepted() == out.0.is_ok(),
        receipt@.started_at() == old(view)@,
        receipt@.completed_at() == final(view)@,
        match out.0 {
            Ok(()) => {
                &&& final(budget).remaining() == old(budget).remaining() - 2
                &&& session.published_offer(&receipt@, item)
                &&& 0 <= receipt@.slot_position()
                &&& receipt@.item() == Some(item)
            }
            Err(refused) => {
                &&& session.is_bounded()
                &&& refused == item
                &&& final(budget).remaining() == old(budget).remaining()
                &&& receipt@.item().is_none()
            }
        },
    opens_invariants any
)]
pub(super) fn offer_multi<T, S: SlotStorage<T>>(
    producer: &Producer<T, Multi, S>,
    item: T,
) -> ObservedOffer<T, Producer<T, Multi, S>> {
    proof_decl! {
        let ghost selected = *producer;
        let ghost supplied = item;
        let tracked receipt;
    }
    let result = {
        proof_with! { Tracked(session), Tracked(observer), Tracked(budget), Tracked(view) => Tracked(receipt) }
        producer.offer(item)
    };
    proof! {
        history.append(Dispatch::Offer {
            offer_handle: selected,
            offer_item: supplied,
            offer_result: result,
        });
    }
    proof_with! { |= Tracked(receipt) }
    (
        result,
        verus_exec_expr! { Ghost((selected, supplied, result)) },
    )
}
