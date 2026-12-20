// verus: trusted
//! Concurrent queue operations used by the verified partition wrappers.

#[cfg(verus_keep_ghost)]
use super::super::chunk::sealed::Sealed as SlotSealed;
use super::super::partition_traversal::PartitionResult;
#[cfg(verus_keep_ghost)]
use super::super::queue::sealed::Sealed as QueueSealed;
use super::{Consumer, Multi, Producer, Single, SlotStorage};
#[cfg(verus_keep_ghost)]
use super::{Role, TaggedSlot};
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

#[verifier::external_body]
#[inline]
pub(super) fn drain_single<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool>(
    consumer: &mut Consumer<T, Single, S>,
    consume: &mut C,
    stop: &mut F,
    limit: u64,
) -> ((count, observation): PartitionResult<Consumer<T, Single, S>>)
    ensures
        observation@ == (*old(consumer), limit, count),
        *final(consumer) == *old(consumer),
        count <= limit,
{
    let ghost selected = *consumer;
    let count = consumer.drain_while(consume, stop, limit);
    (count, Ghost((selected, limit, count)))
}

#[verifier::external_body]
#[inline]
pub(super) fn drain_multi<T, S: SlotStorage<T>, C: FnMut(T), F: FnMut(&T) -> bool>(
    consumer: &Consumer<T, Multi, S>,
    consume: &mut C,
    stop: &mut F,
    limit: u64,
) -> ((count, observation): PartitionResult<Consumer<T, Multi, S>>)
    ensures
        observation@ == (*consumer, limit, count),
        count <= limit,
{
    let ghost selected = *consumer;
    let count = consumer.drain_while(consume, stop, limit);
    (count, Ghost((selected, limit, count)))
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

type ObservedOffer<T, P> = (Result<(), T>, Ghost<(P, T)>);

#[verifier::external_body]
#[inline]
pub(super) fn offer_single<T, S: SlotStorage<T>>(producer: &mut Producer<T, Single, S>, item: T)
    -> ((result, observation): ObservedOffer<T, Producer<T, Single, S>>)
    ensures
        observation@ == (*old(producer), item),
        *final(producer) == *old(producer),
        result matches Err(refused) ==> refused == item,
{
    let ghost selected = *producer;
    let ghost supplied = item;
    let result = producer.offer(item);
    (result, Ghost((selected, supplied)))
}

#[verifier::external_body]
#[inline]
pub(super) fn offer_multi<T, S: SlotStorage<T>>(producer: &Producer<T, Multi, S>, item: T)
    -> ((result, observation): ObservedOffer<T, Producer<T, Multi, S>>)
    ensures
        observation@ == (*producer, item),
        result matches Err(refused) ==> refused == item,
{
    let ghost selected = *producer;
    let ghost supplied = item;
    let result = producer.offer(item);
    (result, Ghost((selected, supplied)))
}

} // verus!
