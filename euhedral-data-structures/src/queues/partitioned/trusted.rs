// verus: trusted
//! Concurrent queue operations used by the verified partition wrappers.

#[cfg(verus_keep_ghost)]
use super::super::chunk::sealed::Sealed as SlotSealed;
use super::super::partition_traversal::PartitionEvent;
#[cfg(verus_keep_ghost)]
use super::super::queue::sealed::Sealed as QueueSealed;
#[cfg(verus_keep_ghost)]
use super::TaggedSlot;
#[cfg(verus_keep_ghost)]
use super::drains::callbacks_ready;
use super::{Consumer, Multi, Producer, Queue, Role, Single, SlotStorage};
use crate::atomics::thread_random;
use vstd::prelude::*;

verus! {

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

type ObservedDrain<P, C, F> = (u64, Ghost<PartitionEvent<P>>, Ghost<((C, F), (C, F))>);
type ObservedPoll<T, P> = (Option<T>, Ghost<(P, Option<T>)>);

#[verifier::external_body]
#[inline]
pub(super) fn drain_single<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool>(
    consumer: &mut Consumer<T, Single, S>,
    consume: &mut C,
    stop: &mut Option<F>,
    limit: u64,
) -> ((count, observation, callbacks): ObservedDrain<Consumer<T, Single, S>, C, Option<F>>)
    requires callbacks_ready::<T, C, F>(*old(stop)),
    ensures
        observation@ == (*old(consumer), limit, count),
        callbacks@ == ((*old(consume), *old(stop)), (*final(consume), *final(stop))),
        *final(consumer) == *old(consumer),
        count <= limit,
        final(stop).is_some() == old(stop).is_some(),
{
    let ghost selected = *consumer;
    let ghost supplied = (*consume, *stop);
    let count = match stop.as_mut() {
        Some(predicate) => consumer.drain_while(consume, predicate, limit),
        None => consumer.drain(consume, limit),
    };
    (count, Ghost((selected, limit, count)), Ghost((supplied, (*consume, *stop))))
}

#[verifier::external_body]
#[inline]
pub(super) fn drain_multi<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool>(
    consumer: &Consumer<T, Multi, S>,
    consume: &mut C,
    stop: &mut Option<F>,
    limit: u64,
) -> ((count, observation, callbacks): ObservedDrain<Consumer<T, Multi, S>, C, Option<F>>)
    requires callbacks_ready::<T, C, F>(*old(stop)),
    ensures
        observation@ == (*consumer, limit, count),
        callbacks@ == ((*old(consume), *old(stop)), (*final(consume), *final(stop))),
        count <= limit,
        final(stop).is_some() == old(stop).is_some(),
{
    let ghost selected = *consumer;
    let ghost supplied = (*consume, *stop);
    let count = match stop.as_mut() {
        Some(predicate) => consumer.drain_while(consume, predicate, limit),
        None => consumer.drain(consume, limit),
    };
    (count, Ghost((selected, limit, count)), Ghost((supplied, (*consume, *stop))))
}

#[verifier::reject_recursive_types(P)]
pub(super) tracked struct PollRequest<P> {
    ghost _consumer: P,
}

impl<P> PollRequest<P> {
    pub(super) closed spec fn consumer(&self) -> P {
        self._consumer
    }
}

pub(super) proof fn request_poll<P>(consumers: Seq<P>, index: usize) -> (tracked request: PollRequest<P>)
    requires index < consumers.len(),
    ensures request.consumer() == consumers[index as int],
{
    PollRequest { _consumer: consumers[index as int] }
}

#[verifier::external_body]
#[inline]
pub(super) fn poll_single<T, S: SlotStorage<T>>(
    consumer: &mut Consumer<T, Single, S>,
    _request: Tracked<PollRequest<Consumer<T, Single, S>>>,
) -> ((result, observation): ObservedPoll<T, Consumer<T, Single, S>>)
    requires _request@.consumer() == *old(consumer),
    ensures
        observation@ == (*old(consumer), result),
        *final(consumer) == *old(consumer),
{
    let ghost selected = *consumer;
    let result = consumer.poll();
    (result, Ghost((selected, result)))
}

#[verifier::external_body]
#[inline]
pub(super) fn poll_multi<T, S: SlotStorage<T>>(
    consumer: &Consumer<T, Multi, S>,
    _request: Tracked<PollRequest<Consumer<T, Multi, S>>>,
) -> ((result, observation): ObservedPoll<T, Consumer<T, Multi, S>>)
    requires _request@.consumer() == *consumer,
    ensures observation@ == (*consumer, result),
{
    let result = consumer.poll();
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
pub(super) fn partition_seed() -> u64 {
    thread_random::next_u64()
}

type ObservedOffer<T, P> = (Result<(), T>, Ghost<(P, T, Result<(), T>)>);

#[verifier::external_body]
#[inline]
pub(super) fn offer_single<T, S: SlotStorage<T>>(producer: &mut Producer<T, Single, S>, item: T)
    -> ((result, observation): ObservedOffer<T, Producer<T, Single, S>>)
    ensures
        observation@ == (*old(producer), item, result),
        *final(producer) == *old(producer),
        result matches Err(refused) ==> refused == item,
{
    let ghost selected = *producer;
    let ghost supplied = item;
    let result = producer.offer(item);
    (result, Ghost((selected, supplied, result)))
}

#[verifier::external_body]
#[inline]
pub(super) fn offer_multi<T, S: SlotStorage<T>>(producer: &Producer<T, Multi, S>, item: T)
    -> ((result, observation): ObservedOffer<T, Producer<T, Multi, S>>)
    ensures
        observation@ == (*producer, item, result),
        result matches Err(refused) ==> refused == item,
{
    let ghost selected = *producer;
    let ghost supplied = item;
    let result = producer.offer(item);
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
) -> (producer: Producer<T, P, S>)
    ensures producer_queue(producer) == *queue,
{
    queue.producer()
}

#[verifier::external_body]
#[inline]
pub(super) fn make_consumer<T, P: Role, C: Role, S: SlotStorage<T>>(
    queue: &Queue<T, P, C, S>,
) -> (consumer: Consumer<T, C, S>)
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
    chunk_size: usize, max_pooled_chunks: usize,
) -> (queue: Queue<T, P, C, S>)
    ensures queue_parameters(queue) == (chunk_size, max_pooled_chunks),
{
    Queue::with_pool(chunk_size, max_pooled_chunks)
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
pub(super) fn peek_single<T, S: SlotStorage<T>>(consumer: &mut Consumer<T, Single, S>)
    -> ((value, observation): BorrowedPeek<'_, T, Consumer<T, Single, S>>)
    ensures
        observation@.0 == *old(consumer),
        observation@.1.is_some() == value.is_some(),
        value is Some ==> observation@.1.unwrap() == *value.unwrap(),
        *final(consumer) == *old(consumer),
{
    let ghost selected = *consumer;
    let value = consumer.peek();
    let ghost observed = match value { Some(item) => Some(*item), None => None };
    (value, Ghost((selected, observed)))
}

#[verifier::external_body]
#[inline]
pub(super) fn peek_multi<T, S: SlotStorage<T>, R, F: FnOnce(&T) -> R>(
    consumer: &Consumer<T, Multi, S>, look: F,
) -> ((value, observation): CallbackPeek<R, F, Consumer<T, Multi, S>>)
    requires forall|value: &T| #[trigger] call_requires(look, (value,)),
    ensures observation@ == (*consumer, look, value),
{
    let ghost supplied = look;
    let value = consumer.peek_with(look);
    (value, Ghost((*consumer, supplied, value)))
}

#[verifier::external_body]
#[inline]
pub(super) fn peek_multi_once<T, S: SlotStorage<T>, R, F: FnOnce(&T) -> R>(
    consumer: &Consumer<T, Multi, S>, look: &mut Option<F>,
) -> ((value, observation): CallbackPeek<R, F, Consumer<T, Multi, S>>)
    requires
        old(look).is_some(),
        forall|value: &T| #[trigger] call_requires(old(look).unwrap(), (value,)),

    ensures
        observation@ == (*consumer, old(look).unwrap(), value),
        value.is_some() ==> final(look).is_none(),
        value.is_none() ==> *final(look) == *old(look),
{
    let ghost supplied = look.unwrap();
    let value = consumer.peek_with(|item| look.take().expect("peek invokes its callback once")(item));
    (value, Ghost((*consumer, supplied, value)))
}

type ObservedClear<P> = (bool, Ghost<P>);

#[verifier::external_body]
#[inline]
pub(super) fn clear_single<T, S: SlotStorage<T>>(consumer: &mut Consumer<T, Single, S>)
    -> ((cleared, observation): ObservedClear<Consumer<T, Single, S>>)
    ensures
        cleared,
        observation@ == *old(consumer),
        *final(consumer) == *old(consumer),
{
    let ghost selected = *consumer;
    consumer.clear();
    (true, Ghost(selected))
}

#[verifier::external_body]
#[inline]
pub(super) fn clear_multi<T, S: SlotStorage<T>>(consumer: &Consumer<T, Multi, S>)
    -> ((cleared, observation): ObservedClear<Consumer<T, Multi, S>>)
    ensures observation@ == *consumer,
{
    let cleared = consumer.clear();
    (cleared, Ghost(*consumer))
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
