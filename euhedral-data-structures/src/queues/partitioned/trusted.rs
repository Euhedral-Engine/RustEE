// verus: trusted
//! The per-partition drain budget promised by the concurrent queue.

#[cfg(verus_keep_ghost)]
use super::super::chunk::sealed::Sealed as SlotSealed;
use super::super::partition_traversal::PartitionResult;
#[cfg(verus_keep_ghost)]
use super::super::queue::sealed::Sealed as QueueSealed;
#[cfg(verus_keep_ghost)]
use super::Role;
use super::{Consumer, Multi, Single, SlotStorage};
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

} // verus!
