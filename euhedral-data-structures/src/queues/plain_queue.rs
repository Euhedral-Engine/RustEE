// verus: proven
use super::queue::Sink;
use super::queue_utils::round_chunk_size;
use crate::atomics::CachePadded;
use std::collections::VecDeque;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::atomics::verus::padding::padded_inner;
use std_glue::{append_vec_prefix, deque_front, deque_mut, deque_ref};

mod std_glue;

verus! {

/// A FIFO queue for one thread (`PlainQueue` upstream): the same batch API as the concurrent queues,
/// without any synchronisation.
///
/// Upstream backs it with the chunked ring, which never grows and ignores a drain's stop condition.
/// Here a `VecDeque` holds the elements. The queue's state still sits alone in a 128-byte block, with
/// the configuration in the next one, as upstream pads its head/tail/chunk holder.
#[repr(C)]
pub struct PlainQueue<T> {
    items: CachePadded<VecDeque<T>>,
    capacity: u64,
}

impl<T> PlainQueue<T> {
    pub closed spec fn contents(&self) -> Seq<T> {
        padded_inner(self.items)@
    }

    pub closed spec fn limit(&self) -> u64 {
        self.capacity
    }

    pub closed spec fn well_formed(&self) -> bool {
        self.limit() > 0 && self.contents().len() <= self.limit()
    }

    /// An unbounded queue; `chunk_size` is a hint for how much room to reserve up front.
    pub fn new(chunk_size: usize) -> (queue: Self)
        ensures queue.well_formed(), queue.limit() == u64::MAX, queue.contents().len() == 0,
    {
        let room = round_chunk_size(chunk_size.max(2) as u64) as usize;
        Self {
            items: CachePadded::new(VecDeque::with_capacity(room)),
            capacity: u64::MAX,
        }
    }

    /// A queue that holds exactly `capacity` elements.
    ///
    /// # Panics
    ///
    /// Panics if `capacity` is zero.
    pub fn bounded(capacity: usize) -> (queue: Self)
        requires capacity > 0,
        ensures queue.well_formed(), queue.limit() == capacity, queue.contents().len() == 0,
    {
        assert!(capacity > 0, "capacity must be positive");
        Self {
            items: CachePadded::new(VecDeque::with_capacity(capacity)),
            capacity: capacity as u64,
        }
    }

    /// Appends `item`, or returns it if a bounded queue is full.
    #[inline]
    pub fn offer(&mut self, item: T) -> (result: Result<(), T>)
        ensures
            old(self).well_formed() ==> final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            match result {
                Ok(()) => old(self).contents().len() < old(self).limit()
                    && final(self).contents() == old(self).contents().push(item),
                Err(refused) => old(self).contents().len() >= old(self).limit()
                    && refused == item && *final(self) == *old(self),
            },
    {
        if self.size_long() >= self.capacity {
            return Err(item);
        }
        deque_mut(&mut self.items).push_back(item);
        Ok(())
    }

    /// Moves items from the front of `items` until the queue is full, returning how many.
    #[inline]
    pub fn fill(&mut self, items: &mut Vec<T>) -> (count: usize)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            count <= old(items)@.len(),
            count as int <= old(self).limit() - old(self).contents().len(),
            count == old(items)@.len() || count as int == old(self).limit() - old(self).contents().len(),
            final(self).contents() == old(self).contents() + old(items)@.take(count as int),
            final(items)@ == old(items)@.skip(count as int),
    {
        let room = self.capacity.saturating_sub(self.size_long());
        let count = (items.len() as u64).min(room) as usize;
        append_vec_prefix(deque_mut(&mut self.items), items, count);
        count
    }

    #[inline]
    pub fn poll(&mut self) -> (item: Option<T>)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            match item {
                Some(value) => old(self).contents().len() > 0
                    && value == old(self).contents()[0]
                    && final(self).contents() == old(self).contents().skip(1),
                None => old(self).contents().len() == 0 && final(self).contents() == old(self).contents(),
            },
    {
        deque_mut(&mut self.items).pop_front()
    }

    #[inline]
    pub fn peek(&self) -> (item: Option<&T>)
        ensures
            item.is_some() == (self.contents().len() > 0),
            item is Some ==> *item.unwrap() == self.contents()[0],
    {
        deque_front(deque_ref(&self.items))
    }

    /// Hands up to `limit` elements to `consume`, oldest first, and returns how many.
    #[inline]
    pub fn drain<C>(&mut self, consume: C, limit: u64) -> (count: u64)
        where C: FnMut(T),
        requires
            old(self).well_formed(),
            forall|f: C, value: T| #[trigger] call_requires(f, (value,)),
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            count <= limit,
            count <= old(self).contents().len(),
            count == limit || count == old(self).contents().len(),
            final(self).contents() == old(self).contents().skip(count as int),
    {
        self.drain_prefix(consume, without_stop(|_: &T| false), limit)
    }

    #[inline]
    pub fn drain_all<C>(&mut self, consume: C) -> (count: u64)
        where C: FnMut(T),
        requires
            old(self).well_formed(),
            forall|f: C, value: T| #[trigger] call_requires(f, (value,)),
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            count == old(self).contents().len(),
            final(self).contents().len() == 0,
    {
        self.drain(consume, u64::MAX)
    }

    /// Like [`drain`](Self::drain), but stops before the first element for which `stop` returns true.
    #[inline]
    pub fn drain_while<C, S>(
        &mut self,
        consume: C,
        stop: S,
        limit: u64,
    ) -> (count: u64)
        where C: FnMut(T), S: FnMut(&T) -> bool,
        requires
            old(self).well_formed(),
            forall|f: C, value: T| #[trigger] call_requires(f, (value,)),
            forall|value: &T| #[trigger] call_requires(stop, (value,)),
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            count <= limit,
            count <= old(self).contents().len(),
            final(self).contents() == old(self).contents().skip(count as int),
            count < limit && final(self).contents().len() > 0 ==>
                exists|f: S, value: &T| *value == final(self).contents()[0]
                    && #[trigger] call_ensures(f, (value,), true),
    {
        self.drain_prefix(consume, Some(stop), limit)
    }

    #[inline]
    fn drain_prefix<C, S>(
        &mut self,
        mut consume: C,
        stop: Option<S>,
        limit: u64,
    ) -> (count: u64)
        where C: FnMut(T), S: FnMut(&T) -> bool,
        requires
            old(self).well_formed(),
            forall|f: C, value: T| #[trigger] call_requires(f, (value,)),
            stop is Some ==> forall|value: &T| #[trigger] call_requires(stop.unwrap(), (value,)),
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            count <= limit,
            count <= old(self).contents().len(),
            final(self).contents() == old(self).contents().skip(count as int),
            count < limit && final(self).contents().len() > 0 ==>
                stop is Some && exists|f: S, value: &T| *value == final(self).contents()[0]
                    && #[trigger] call_ensures(f, (value,), true),
    {
        let ghost original = self.contents();
        let ghost capacity = self.limit();
        let mut predicate = stop;
        let mut total = 0;
        while total < limit
            invariant
                self.well_formed(),
                original == old(self).contents(),
                capacity == old(self).limit(),
                self.limit() == capacity,
                total <= limit,
                total <= original.len(),
                self.contents() == original.skip(total as int),
                forall|f: C, value: T| #[trigger] call_requires(f, (value,)),
                predicate.is_some() == stop.is_some(),
                predicate is Some ==> forall|value: &T| #[trigger] call_requires(predicate.unwrap(), (value,)),
            decreases limit - total,
        {
            let Some(front) = self.peek() else {
                return total;
            };
            if let Some(test) = &mut predicate {
                let ghost observer = *test;
                if test(front) {
                    proof {
                        assert(call_ensures(observer, (front,), true));
                    }
                    return total;
                }
            }
            let item = self.poll().expect("the front was just seen");
            proof {
                assert(item == original[total as int]);
            }
            total += 1;
            consume(item);
        }
        total
    }

    pub fn clear(&mut self)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            final(self).contents() == Seq::<T>::empty(),
    {
        deque_mut(&mut self.items).clear();
    }

    #[inline]
    pub fn size_long(&self) -> (size: u64)
        ensures size == self.contents().len(),
    {
        deque_ref(&self.items).len() as u64
    }

    #[inline]
    pub fn is_empty(&self) -> (empty: bool)
        ensures empty == (self.contents().len() == 0),
    {
        self.size_long() == 0
    }

    /// `u64::MAX` for an unbounded queue.
    #[inline]
    pub fn capacity(&self) -> (capacity: u64)
        ensures capacity == self.limit(),
    {
        self.capacity
    }
}

// The verifier needs the type of an absent stop predicate.
#[inline]
fn without_stop<T, S: FnMut(&T) -> bool>(_: S) -> (stop: Option<S>)
    ensures stop.is_none(),
{
    None
}

impl<T> Sink<T> for PlainQueue<T> {
    #[inline]
    fn push(&mut self, item: T) -> Result<(), T> {
        self.offer(item)
    }
}

} // verus!

#[cfg(test)]
#[path = "../../tests/unit/queues/plain_queue.rs"]
mod tests;
