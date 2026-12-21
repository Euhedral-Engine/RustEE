// verus: trusted
//! Bounded queue ownership contracts pending the queue proofs.

use crate::collections::vec_support::vec_push_reserved;
use crate::queues::{Consumer, Multi, Producer, Queue, Role, Single};
use std::marker::PhantomData;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::MAX_CAPACITY;

#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
#[cfg(verus_keep_ghost)]
use crate::queues::ownership::QueueAuthority;
#[cfg(verus_keep_ghost)]
pub(super) use crate::queues::ownership::{
    Occurrence, OwnsOccurrence, ReadBatch, Refusal, Reservation,
};
#[cfg(not(verus_keep_ghost))]
pub(super) type Occurrence<T> = PhantomData<T>;
#[cfg(not(verus_keep_ghost))]
pub(super) type OwnsOccurrence<T> = PhantomData<T>;
#[cfg(not(verus_keep_ghost))]
pub(super) type ReadBatch<T> = PhantomData<T>;
#[cfg(not(verus_keep_ghost))]
pub(super) type Reservation<T> = PhantomData<T>;
#[cfg(not(verus_keep_ghost))]
pub(super) type Refusal<T> = PhantomData<T>;
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::shared::Shared;

verus! {

pub uninterp spec fn producer_id<T>(producer: Producer<T, Multi>) -> Loc;
pub uninterp spec fn consumer_id<T, C: Role>(consumer: Consumer<T, C>) -> Loc;
pub uninterp spec fn queue_capacity(queue: Loc) -> usize;

#[verifier::reject_recursive_types(T)]
pub(super) struct QueueAccess<T> {
    #[cfg(verus_keep_ghost)]
    shared: Tracked<Shared<QueueAuthority>>,
    #[cfg(verus_keep_ghost)]
    _item: PhantomData<T>,
    #[cfg(not(verus_keep_ghost))]
    _item: PhantomData<fn() -> T>,
}

impl<T> QueueAccess<T> {
    pub(super) closed spec fn id(&self) -> Loc { self.shared@@.id() }

    pub(super) closed spec fn capacity(&self) -> usize { self.shared@@.capacity() }

    pub(super) closed spec fn namespace(&self) -> int { self.shared@@.namespace() }

    pub(super) closed spec fn authority(&self) -> QueueAuthority { self.shared@@ }

    #[inline]
    pub(super) fn duplicate(&self) -> (copy: Self)
        ensures
            copy.id() == self.id(), copy.capacity() == self.capacity(), copy.namespace() == self.namespace(),
            copy.authority() == self.authority(),
        opens_invariants none
        no_unwind
    {
        let tracked shared = self.shared.borrow().clone();
        Self {
            #[cfg(verus_keep_ghost)]
            shared: Tracked(shared),
            _item: PhantomData,
        }
    }
}

#[verifier::reject_recursive_types(T)]
#[allow(dead_code, reason = "shared clear receipts are used only by proofs")]
pub ghost struct SharedClear<T> {
    pub queue: Loc,
    pub attempts: Seq<(Consumer<T, Multi>, bool)>,
    pub discarded: Seq<Consumer<T, Multi>>,
    pub released: Seq<Consumer<T, Multi>>,
}

type ObservedPoll<T> = (Option<T>, Ghost<Option<ReadBatch<T>>>, Tracked<Option<OwnsOccurrence<T>>>);
type ObservedClear<T> = (bool, Ghost<SharedClear<T>>, Ghost<Option<ReadBatch<T>>>);

#[verifier::external_body]
#[inline]
pub(super) fn bounded_pair<T, C: Role>(capacity: usize, Ghost(namespace): Ghost<int>)
    -> ((consumer, producer, access): (Consumer<T, C>, Producer<T, Multi>, QueueAccess<T>))
    requires 1 <= capacity <= MAX_CAPACITY,
    ensures consumer_id(consumer) == producer_id(producer),
        queue_capacity(producer_id(producer)) == capacity,
        access.id() == producer_id(producer), access.capacity() == capacity, access.namespace() == namespace,
{
    let queue = Queue::<T, Multi, C>::bounded(capacity);
    let consumer = queue.consumer();
    let producer = queue.producer();
    let tracked shared = Shared::new(QueueAuthority::new(producer_id(producer), capacity, namespace));
    (consumer, producer, QueueAccess {
        #[cfg(verus_keep_ghost)]
        shared: Tracked(shared),
        _item: PhantomData,
    })
}

#[verifier::external_body]
#[inline]
pub(super) fn refill<T>(consumer: &mut Consumer<T, Single>, buffer: &mut Vec<T>, limit: usize, _access: &QueueAccess<T>)
    -> ((removed, owned): (Ghost<ReadBatch<T>>, Tracked<Seq<OwnsOccurrence<T>>>))
    requires
        old(buffer)@.len() + limit <= allocated_capacity(*old(buffer)),
        _access.id() == consumer_id(*old(consumer)),
    ensures
        *final(consumer) == *old(consumer),
        allocated_capacity(*final(buffer)) == allocated_capacity(*old(buffer)),
        removed@.observes(_access.id(), _access.capacity(), limit as nat),
        final(buffer)@ == old(buffer)@ + removed@.items().map_values(|item: Occurrence<T>| item.value),
        owned@.map_values(|item: OwnsOccurrence<T>| item.occurrence()) == removed@.items(),
    opens_invariants [_access.namespace()]
    no_unwind
{
    consumer.drain(|item| vec_push_reserved(buffer, item), limit as u64);
    (Ghost::assume_new(), Tracked::assume_new())
}

#[verifier::external_body]
#[inline]
pub(super) fn poll<T>(consumer: &Consumer<T, Multi>, _access: &QueueAccess<T>)
    -> ((item, observed, owned): ObservedPoll<T>)
    requires _access.id() == consumer_id(*consumer),
    ensures
        observed@ is None ==> item is None,
        observed@ matches Some(batch) ==> batch.observes(_access.id(), _access.capacity(), 1)
            && batch.items().len() == item.is_some() as nat,
        owned@.is_some() == item.is_some(),
        item matches Some(value) ==> owned@.unwrap().occurrence().value == value
            && observed@.unwrap().items()[0] == owned@.unwrap().occurrence(),
    opens_invariants [_access.namespace()]
    no_unwind
{
    let item = consumer.poll();
    (item, Ghost::assume_new(), Tracked::assume_new())
}

#[verifier::external_body]
#[inline]
pub(super) fn clear_single<T>(consumer: &mut Consumer<T, Single>, _access: &QueueAccess<T>) -> (observed: Ghost<ReadBatch<T>>)
    requires _access.id() == consumer_id(*old(consumer)),
    ensures
        *final(consumer) == *old(consumer),
        observed@.observes(_access.id(), _access.capacity(), observed@.steps.len() + 1),
    opens_invariants [_access.namespace()]
{
    consumer.clear();
    Ghost::assume_new()
}

#[inline]
pub(super) fn clear_shared<T>(consumer: &Consumer<T, Multi>)
    -> ((cleared, observed): (bool, Ghost<SharedClear<T>>))
    ensures
        observed@.queue == consumer_id(*consumer),
        observed@.attempts == seq![(*consumer, cleared)],
        cleared ==> observed@.discarded == seq![*consumer] && observed@.released == seq![*consumer],
        !cleared ==> observed@.discarded.len() == 0 && observed@.released.len() == 0,
{
    let (cleared, Ghost(claims)) = consumer.clear_single_observed();
    (cleared, Ghost(SharedClear {
        queue: consumer_id(*consumer), attempts: claims.0, discarded: claims.1, released: claims.2,
    }))
}

#[verifier::external_body]
#[inline]
pub(super) fn clear_shared_batch<T>(consumer: &Consumer<T, Multi>, _access: &QueueAccess<T>)
    -> ((cleared, observed, batch): ObservedClear<T>)
    requires _access.id() == consumer_id(*consumer),
    ensures
        observed@.queue == consumer_id(*consumer),
        observed@.attempts == seq![(*consumer, cleared)],
        cleared ==> observed@.discarded == seq![*consumer] && observed@.released == seq![*consumer],
        !cleared ==> observed@.discarded.len() == 0 && observed@.released.len() == 0,
        batch@.is_some() == cleared,
        batch@ matches Some(read) ==> read.observes(_access.id(), _access.capacity(), read.steps.len() + 1),
    opens_invariants [_access.namespace()]
{
    let (cleared, observed) = clear_shared(consumer);
    (cleared, observed, Ghost::assume_new())
}

} // verus!
