// verus: trusted
//! Concurrent queue operations used by the verified partition wrappers.

#[cfg(verus_keep_ghost)]
use super::super::chunk::sealed::Sealed as SlotSealed;
use super::super::partition_traversal::PartitionEvent;
#[cfg(verus_keep_ghost)]
use super::super::queue::consumer_claims::attempted_claims;
use super::super::queue::consumer_claims::{ClearObservation, clear_all, singleton};
#[cfg(verus_keep_ghost)]
use super::super::queue::sealed::Sealed as QueueSealed;
#[cfg(verus_keep_ghost)]
use super::TaggedSlot;
#[cfg(verus_keep_ghost)]
use super::drains::callbacks_ready;
#[cfg(verus_keep_ghost)]
use super::layout::DispatchIssuer;
use super::{Consumer, Multi, Producer, Queue, Role, Single, SlotStorage};
use crate::atomics::thread_random;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
use vstd::resource::frac::FracGhost;

verus! {

#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(T)]
#[allow(dead_code, reason = "dispatch events exist only in proofs")]
pub ghost enum Dispatch<H, T> {
    Seed(u64),
    Offer(H, T, Result<(), T>),
    Poll(H, Option<T>),
    Clear(H, bool),
    ClearAll(Seq<(H, bool)>, Seq<H>, Seq<H>, bool),
    Drain(H, u64, u64),
    Peek(H, Option<T>),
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
}

#[cfg(verus_keep_ghost)]
#[verifier::external_trait_specification]
pub trait ExQueueSealed {
    type ExternalTraitSpecificationFor: QueueSealed;
}

#[cfg(verus_keep_ghost)]
#[verifier::external_trait_specification]
pub trait ExSlotSealed {
    type ExternalTraitSpecificationFor: SlotSealed;
}

#[cfg(verus_keep_ghost)]
#[verifier::external_trait_specification]
pub trait ExRole: QueueSealed {
    type ExternalTraitSpecificationFor: Role;
}

#[cfg(verus_keep_ghost)]
#[verifier::external_trait_specification]
pub trait ExSlotStorage<T>: SlotSealed + Sized {
    type ExternalTraitSpecificationFor: SlotStorage<T>;
}

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSingle(Single);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExMulti(Multi);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(S)]
pub struct ExConsumer<T, C: Role, S: SlotStorage<T>>(Consumer<T, C, S>);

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

type ObservedDrain<P> = (u64, Ghost<PartitionEvent<P>>);
type ObservedPoll<T, P> = (Option<T>, Ghost<(P, Option<T>)>);

#[verifier::external_body]
#[inline]
pub(super) fn drain_single<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool>(
    consumer: &mut Consumer<T, Single, S>,
    consume: &mut C,
    stop: &mut Option<F>,
    limit: u64,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
    Tracked(callbacks): Tracked<&mut CallbackHistory<(C, Option<F>)>>,
) -> ((count, observation): ObservedDrain<Consumer<T, Single, S>>)
    requires
        limit == 0 || callbacks_ready::<T, C, F>(*old(consume), *old(stop)),
        old(callbacks).current() == (*old(consume), *old(stop)),
        old(history).handles().contains(*old(consumer)),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Drain(*old(consumer), limit, count)),
        observation@ == (*old(consumer), limit, count),
        final(callbacks).identity() == old(callbacks).identity(),
        final(callbacks).initial() == old(callbacks).initial(),
        final(callbacks).handoffs() == old(callbacks).handoffs().push(
            ((*old(consume), *old(stop)), (*final(consume), *final(stop)))),
        *final(consumer) == *old(consumer),
        count <= limit,
        final(stop).is_some() == old(stop).is_some(),
        limit == 0 || callbacks_ready::<T, C, F>(*final(consume), *final(stop)),
{
    let ghost selected = *consumer;
    let count = match stop.as_mut() {
        Some(predicate) => consumer.drain_while(consume, predicate, limit),
        None => consumer.drain(consume, limit),
    };
    proof {
        history.append(Dispatch::Drain(selected, limit, count));
        callbacks.append((*consume, *stop));
    }
    (count, Ghost((selected, limit, count)))
}

#[verifier::external_body]
#[inline]
pub(super) fn drain_multi<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool>(
    consumer: &Consumer<T, Multi, S>,
    consume: &mut C,
    stop: &mut Option<F>,
    limit: u64,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
    Tracked(callbacks): Tracked<&mut CallbackHistory<(C, Option<F>)>>,
) -> ((count, observation): ObservedDrain<Consumer<T, Multi, S>>)
    requires
        limit == 0 || callbacks_ready::<T, C, F>(*old(consume), *old(stop)),
        old(callbacks).current() == (*old(consume), *old(stop)),
        old(history).handles().contains(*consumer),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Drain(*consumer, limit, count)),
        observation@ == (*consumer, limit, count),
        final(callbacks).identity() == old(callbacks).identity(),
        final(callbacks).initial() == old(callbacks).initial(),
        final(callbacks).handoffs() == old(callbacks).handoffs().push(
            ((*old(consume), *old(stop)), (*final(consume), *final(stop)))),
        count <= limit,
        final(stop).is_some() == old(stop).is_some(),
        limit == 0 || callbacks_ready::<T, C, F>(*final(consume), *final(stop)),
{
    let ghost selected = *consumer;
    let count = match stop.as_mut() {
        Some(predicate) => consumer.drain_while(consume, predicate, limit),
        None => consumer.drain(consume, limit),
    };
    proof {
        history.append(Dispatch::Drain(selected, limit, count));
        callbacks.append((*consume, *stop));
    }
    (count, Ghost((selected, limit, count)))
}

#[verifier::external_body]
#[inline]
pub(super) fn poll_single<T, S: SlotStorage<T>>(
    consumer: &mut Consumer<T, Single, S>,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
) -> ((result, observation): ObservedPoll<T, Consumer<T, Single, S>>)
    requires old(history).handles().contains(*old(consumer)),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Poll(*old(consumer), result)),
        observation@ == (*old(consumer), result),
        *final(consumer) == *old(consumer),
{
    let ghost selected = *consumer;
    let result = consumer.poll();
    proof { history.append(Dispatch::Poll(selected, result)); }
    (result, Ghost((selected, result)))
}

#[verifier::external_body]
#[inline]
pub(super) fn poll_multi<T, S: SlotStorage<T>>(
    consumer: &Consumer<T, Multi, S>,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
) -> ((result, observation): ObservedPoll<T, Consumer<T, Multi, S>>)
    requires old(history).handles().contains(*consumer),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Poll(*consumer, result)), observation@ == (*consumer, result),
{
    let result = consumer.poll();
    proof { history.append(Dispatch::Poll(*consumer, result)); }
    (result, Ghost((*consumer, result)))
}

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct ExTaggedSlot<T>(TaggedSlot<T>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(S)]
pub struct ExProducer<T, P: Role, S: SlotStorage<T>>(Producer<T, P, S>);

#[verifier::external_body]
#[inline]
pub(super) fn partition_seed<H, T>(
    Tracked(history): Tracked<&mut DispatchHistory<H, T>>,
) -> (seed: u64)
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Seed(seed)),
{
    let seed = thread_random::next_u64();
    proof { history.append(Dispatch::Seed(seed)); }
    seed
}

type ObservedOffer<T, P> = (Result<(), T>, Ghost<(P, T, Result<(), T>)>);

#[verifier::external_body]
#[inline]
pub(super) fn offer_single<T, S: SlotStorage<T>>(
    producer: &mut Producer<T, Single, S>,
    item: T,
    Tracked(history): Tracked<&mut DispatchHistory<Producer<T, Single, S>, T>>,
)
    -> ((result, observation): ObservedOffer<T, Producer<T, Single, S>>)
    requires old(history).handles().contains(*old(producer)),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Offer(*old(producer), item, result)),
        observation@ == (*old(producer), item, result),
        *final(producer) == *old(producer),
        result matches Err(refused) ==> refused == item,
{
    let ghost selected = *producer;
    let ghost supplied = item;
    let result = producer.offer(item);
    proof { history.append(Dispatch::Offer(selected, supplied, result)); }
    (result, Ghost((selected, supplied, result)))
}

#[verifier::external_body]
#[inline]
pub(super) fn offer_multi<T, S: SlotStorage<T>>(
    producer: &Producer<T, Multi, S>,
    item: T,
    Tracked(history): Tracked<&mut DispatchHistory<Producer<T, Multi, S>, T>>,
)
    -> ((result, observation): ObservedOffer<T, Producer<T, Multi, S>>)
    requires old(history).handles().contains(*producer),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Offer(*producer, item, result)),
        observation@ == (*producer, item, result),
        result matches Err(refused) ==> refused == item,
{
    let ghost selected = *producer;
    let ghost supplied = item;
    let result = producer.offer(item);
    proof { history.append(Dispatch::Offer(selected, supplied, result)); }
    (result, Ghost((selected, supplied, result)))
}

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(S)]
pub struct ExQueue<T, P: Role, C: Role, S: SlotStorage<T>>(Queue<T, P, C, S>);

pub uninterp spec fn producer_queue<T, P: Role, C: Role, S: SlotStorage<T>>(
    producer: Producer<T, P, S>,
) -> Queue<T, P, C, S>;

pub uninterp spec fn consumer_queue<T, P: Role, C: Role, S: SlotStorage<T>>(
    consumer: Consumer<T, C, S>,
) -> Queue<T, P, C, S>;

#[verifier::external_body]
#[inline]
pub(super) fn make_producer<T, P: Role, C: Role, S: SlotStorage<T>>(
    queue: &Queue<T, P, C, S>,
) -> (producer: Option<Producer<T, P, S>>)
    ensures
        producer.is_some() ==> producer_queue(producer.unwrap()) == *queue,
{
    queue.try_issue_producer()
}

#[verifier::external_body]
#[inline]
pub(super) fn make_consumer<T, P: Role, C: Role, S: SlotStorage<T>>(
    queue: &Queue<T, P, C, S>,
) -> (consumer: Option<Consumer<T, C, S>>)
    ensures
        consumer.is_some() ==> consumer_queue(consumer.unwrap()) == *queue,
{
    queue.try_issue_consumer()
}

#[verifier::external_body]
#[inline]
pub(super) fn make_multi_producer<T, C: Role, S: SlotStorage<T>>(
    queue: &Queue<T, Multi, C, S>,
) -> (producer: Producer<T, Multi, S>)
    ensures producer_queue(producer) == *queue,
{
    queue.producer()
}

#[verifier::external_body]
#[inline]
pub(super) fn make_multi_consumer<T, P: Role, S: SlotStorage<T>>(
    queue: &Queue<T, P, Multi, S>,
) -> (consumer: Consumer<T, Multi, S>)
    ensures consumer_queue(consumer) == *queue,
{
    queue.consumer()
}

pub uninterp spec fn queue_parameters<T, P: Role, C: Role, S: SlotStorage<T>>(
    queue: Queue<T, P, C, S>,
) -> (usize, usize);

#[verifier::external_body]
#[inline]
pub(super) fn make_queue<T, P: Role, C: Role, S: SlotStorage<T>>(
    chunk_size: usize, max_pooled_chunks: usize, _prior: Ghost<Seq<Queue<T, P, C, S>>>,
) -> (queue: Queue<T, P, C, S>)
    ensures
        queue_parameters(queue) == (chunk_size, max_pooled_chunks),
        !_prior@.contains(queue),
{
    Queue::with_pool(chunk_size, max_pooled_chunks)
}

type InitialPartition<T, P, C, S> = (Queue<T, P, C, S>, Producer<T, P, S>, Consumer<T, C, S>);

#[verifier::external_body]
#[inline]
pub(super) fn make_queue_with_handles<T, P: Role, C: Role, S: SlotStorage<T>>(
    chunk_size: usize, max_pooled_chunks: usize, _prior: Ghost<Seq<Queue<T, P, C, S>>>,
) -> ((queue, producer, consumer): InitialPartition<T, P, C, S>)
    ensures
        queue_parameters(queue) == (chunk_size, max_pooled_chunks),
        !_prior@.contains(queue),
        producer_queue(producer) == queue,
        consumer_queue(consumer) == queue,
{
    Queue::with_pool_and_handles(chunk_size, max_pooled_chunks)
}

type QueueSample<R, Q> = (R, Ghost<(Q, R)>);

#[verifier::external_body]
#[inline]
pub(super) fn queue_size<T, P: Role, C: Role, S: SlotStorage<T>>(queue: &Queue<T, P, C, S>)
    -> ((size, observation): QueueSample<u64, Queue<T, P, C, S>>)
    ensures observation@ == (*queue, size),
{
    let size = queue.size_long();
    (size, Ghost((*queue, size)))
}

#[verifier::external_body]
#[inline]
pub(super) fn queue_is_empty<T, P: Role, C: Role, S: SlotStorage<T>>(queue: &Queue<T, P, C, S>)
    -> ((empty, observation): QueueSample<bool, Queue<T, P, C, S>>)
    ensures observation@ == (*queue, empty),
{
    let empty = queue.is_empty();
    (empty, Ghost((*queue, empty)))
}

type ObservedPeek<T, P> = (Option<T>, Ghost<P>);
type BorrowedPeek<'a, T, P> = ObservedPeek<&'a T, (P, Option<T>)>;
type CallbackPeek<R, F, P> = ObservedPeek<R, (P, F, Option<R>)>;

#[verifier::external_body]
#[inline]
pub(super) fn peek_single<'a, T, S: SlotStorage<T>>(
    consumer: &'a mut Consumer<T, Single, S>,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
)
    -> ((value, observation): BorrowedPeek<'a, T, Consumer<T, Single, S>>)
    requires old(history).handles().contains(*old(consumer)),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Peek(*old(consumer), observation@.1)),
        observation@.0 == *old(consumer),
        observation@.1.is_some() == value.is_some(),
        value is Some ==> observation@.1.unwrap() == *value.unwrap(),
        *final(consumer) == *old(consumer),
{
    let ghost selected = *consumer;
    let value = consumer.peek();
    let ghost observed = match value { Some(item) => Some(*item), None => None };
    proof { history.append(Dispatch::Peek(selected, observed)); }
    (value, Ghost((selected, observed)))
}

#[verifier::external_body]
#[inline]
pub(super) fn peek_multi<T, S: SlotStorage<T>, R, F: FnOnce(&T) -> R>(
    consumer: &Consumer<T, Multi, S>, look: F,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
) -> ((value, observation): CallbackPeek<R, F, Consumer<T, Multi, S>>)
    requires
        old(history).handles().contains(*consumer),
        forall|value: &T| #[trigger] call_requires(look, (value,)),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        exists|read: Option<T>|
            final(history).events() == #[trigger] old(history).events().push(Dispatch::Peek(*consumer, read))
            && read.is_some() == value.is_some(),
        observation@ == (*consumer, look, value),
{
    let ghost supplied = look;
    let ghost mut read = None;
    let value = consumer.peek_with(|item| {
        proof { read = Some(*item); }
        look(item)
    });
    proof { history.append(Dispatch::Peek(*consumer, read)); }
    (value, Ghost((*consumer, supplied, value)))
}

#[verifier::external_body]
#[inline]
pub(super) fn peek_multi_once<T, S: SlotStorage<T>, R, F: FnOnce(&T) -> R>(
    consumer: &Consumer<T, Multi, S>, look: &mut Option<F>,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
) -> ((value, observation): CallbackPeek<R, F, Consumer<T, Multi, S>>)
    requires
        old(look).is_some(),
        old(history).handles().contains(*consumer),
        forall|value: &T| #[trigger] call_requires(old(look).unwrap(), (value,)),

    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        exists|read: Option<T>|
            final(history).events() == #[trigger] old(history).events().push(Dispatch::Peek(*consumer, read))
            && read.is_some() == value.is_some(),
        observation@ == (*consumer, old(look).unwrap(), value),
        value.is_some() ==> final(look).is_none(),
        value.is_none() ==> *final(look) == *old(look),
{
    let ghost supplied = look.unwrap();
    let ghost mut read = None;
    let value = consumer.peek_with(|item| {
        proof { read = Some(*item); }
        look.take().expect("peek invokes its callback once")(item)
    });
    proof { history.append(Dispatch::Peek(*consumer, read)); }
    (value, Ghost((*consumer, supplied, value)))
}

type ObservedClear<P> = (bool, Ghost<P>);

#[verifier::external_body]
#[inline]
pub(super) fn clear_single<T, S: SlotStorage<T>>(
    consumer: &mut Consumer<T, Single, S>,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Single, S>, T>>,
)
    -> ((cleared, observation): ObservedClear<Consumer<T, Single, S>>)
    requires old(history).handles().contains(*old(consumer)),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Clear(*old(consumer), cleared)),

        cleared,
        observation@ == *old(consumer),
        *final(consumer) == *old(consumer),
{
    let ghost selected = *consumer;
    consumer.clear();
    proof { history.append(Dispatch::Clear(selected, true)); }
    (true, Ghost(selected))
}

#[verifier::reject_recursive_types(P)]
pub tracked struct ClearPermit<P> {
    ghost _consumers: Seq<P>,
}

impl<P> ClearPermit<P> {
    pub closed spec fn consumers(&self) -> Seq<P> {
        self._consumers
    }

    pub(in crate::queues) proof fn for_consumer(consumer: P) -> (tracked permit: Self)
        ensures permit.consumers() == seq![consumer],
    {
        Self { _consumers: seq![consumer] }
    }
}

#[inline]
pub(super) fn clear_multi<T, S: SlotStorage<T>>(
    consumer: &Consumer<T, Multi, S>,
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
)
    -> ((cleared, observation): ObservedClear<Consumer<T, Multi, S>>)
    requires old(history).handles().contains(*consumer),
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(Dispatch::Clear(*consumer, cleared)),
        observation@ == *consumer,
{
    let consumers = singleton(consumer);
    let tracked permit = ClearPermit { _consumers: consumers@ };
    let (cleared, _) = clear_all(consumers, Tracked(permit));
    proof { history.append(Dispatch::Clear(*consumer, cleared)); }
    (cleared, Ghost(*consumer))
}

type ObservedSetClear<P> = (bool, Ghost<ClearObservation<P>>);

#[inline]
pub(super) fn clear_partition_set<T, S: SlotStorage<T>>(
    consumers: &[Consumer<T, Multi, S>],
    Tracked(history): Tracked<&mut DispatchHistory<Consumer<T, Multi, S>, T>>,
) -> ((cleared, observation): ObservedSetClear<Consumer<T, Multi, S>>)
    requires old(history).handles() == consumers@,
    ensures
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events().push(
            Dispatch::ClearAll(observation@.0, observation@.1, observation@.2, cleared)),
        cleared ==> attempted_claims(consumers@, consumers@.len() as usize, observation@.0),
        cleared ==> observation@.1 == consumers@ && observation@.2 == consumers@,
        !cleared ==> observation@.1.len() == 0,
        !cleared ==> 0 < observation@.0.len() <= consumers@.len(),
        !cleared ==> observation@.2 == consumers@.take(observation@.0.len() as int - 1),
        !cleared ==> attempted_claims(consumers@, (observation@.0.len() - 1) as usize, observation@.0),
{
    let tracked permit = ClearPermit { _consumers: consumers@ };
    let (cleared, Ghost(actions)) = clear_all(consumers, Tracked(permit));
    proof { history.append(Dispatch::ClearAll(actions.0, actions.1, actions.2, cleared)); }
    (cleared, Ghost(actions))
}

#[verifier::external_body]
#[inline]
pub(super) fn queue_max_pool<T, P: Role, C: Role, S: SlotStorage<T>>(queue: &Queue<T, P, C, S>)
    -> ((capacity, observation): QueueSample<usize, Queue<T, P, C, S>>)
    ensures
        observation@ == (*queue, capacity),
        capacity == queue_parameters(*queue).1,
{
    let capacity = queue.max_pooled_chunks();
    (capacity, Ghost((*queue, capacity)))
}

} // verus!
