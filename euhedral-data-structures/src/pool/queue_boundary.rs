// verus: trusted
//! Bounded queue ownership contracts pending the queue proofs.

use crate::collections::vec_support::vec_push_reserved;
use crate::queues::{Consumer, Multi, Producer, Queue, Role, Single};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::MAX_CAPACITY;

#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
use vstd::resource::Loc;

verus! {

pub uninterp spec fn producer_id<T>(producer: Producer<T, Multi>) -> Loc;
pub uninterp spec fn consumer_id<T, C: Role>(consumer: Consumer<T, C>) -> Loc;
pub uninterp spec fn queue_capacity(queue: Loc) -> usize;

#[verifier::reject_recursive_types(T)]
#[allow(dead_code, reason = "shared clear receipts are used only by proofs")]
pub ghost struct SharedClear<T> {
    pub queue: Loc,
    pub attempts: Seq<(Consumer<T, Multi>, bool)>,
    pub discarded: Seq<Consumer<T, Multi>>,
    pub released: Seq<Consumer<T, Multi>>,
}

#[verifier::external_body]
#[inline]
pub(super) fn bounded_pair<T, C: Role>(capacity: usize)
    -> ((consumer, producer): (Consumer<T, C>, Producer<T, Multi>))
    requires 1 <= capacity <= MAX_CAPACITY,
    ensures consumer_id(consumer) == producer_id(producer),
        queue_capacity(producer_id(producer)) == capacity,
{
    let queue = Queue::<T, Multi, C>::bounded(capacity);
    (queue.consumer(), queue.producer())
}

#[verifier::external_body]
#[inline]
pub(super) fn refill<T>(consumer: &mut Consumer<T, Single>, buffer: &mut Vec<T>, limit: usize)
    -> (removed: Ghost<Seq<T>>)
    requires old(buffer)@.len() + limit <= allocated_capacity(*old(buffer)),
    ensures
        *final(consumer) == *old(consumer),
        allocated_capacity(*final(buffer)) == allocated_capacity(*old(buffer)),
        final(buffer)@ == old(buffer)@ + removed@,
        removed@.len() <= limit,
    opens_invariants none
    no_unwind
{
    let ghost start = buffer@.len();
    consumer.drain(|item| vec_push_reserved(buffer, item), limit as u64);
    Ghost(buffer@.skip(start as int))
}

#[verifier::external_body]
#[inline]
pub(super) fn poll<T>(consumer: &Consumer<T, Multi>)
    -> ((item, observed): (Option<T>, Ghost<(Loc, Option<T>)>))
    ensures observed@ == (consumer_id(*consumer), item),
    opens_invariants none
    no_unwind
{
    let item = consumer.poll();
    (item, Ghost((consumer_id(*consumer), item)))
}

#[verifier::external_body]
#[inline]
pub(super) fn clear_single<T>(consumer: &mut Consumer<T, Single>) -> (observed: Ghost<Loc>)
    ensures *final(consumer) == *old(consumer), observed@ == consumer_id(*old(consumer)),
{
    let ghost id = consumer_id(*consumer);
    consumer.clear();
    Ghost(id)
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

} // verus!
