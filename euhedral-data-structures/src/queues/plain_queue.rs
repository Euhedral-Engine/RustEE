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

type DrainPrefixResult<T, S> = (u64, Ghost<(Seq<T>, Seq<(S, T, bool)>)>);

#[verifier::prophetic]
pub open spec fn stop_observation<T, S: FnMut(&T) -> bool>(observed: (S, T, bool)) -> bool {
    exists|value: &T| *value == observed.1 && #[trigger] call_ensures(observed.0, (value,), observed.2)
}

#[verifier::prophetic]
pub open spec fn observed_drain<T, S: FnMut(&T) -> bool>(
    trace: (Seq<T>, Seq<(S, T, bool)>),
    original: Seq<T>,
    count: u64,
    limit: u64,
    has_stop: bool,
) -> bool {
    let (delivered, checked) = trace;
    &&& count <= limit
    &&& count <= original.len()
    &&& delivered == original.take(count as int)
    &&& if has_stop {
        &&& count <= checked.len() <= count + 1
        &&& forall|i: int| 0 <= i < checked.len() ==> {
            let entry = #[trigger] checked[i];
            i < original.len() && entry.1 == original[i] && entry.2 == (i == count)
                && stop_observation(entry)
        }
    } else {
        checked.len() == 0
    }
    &&& count < limit && count < original.len() ==> has_stop && checked.len() == count + 1
}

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
        self.drain_prefix(consume, without_stop(|_: &T| false), limit).0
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

    #[inline]
    fn drain_prefix<C, S>(&mut self, mut consume: C, stop: Option<S>, limit: u64)
        -> ((count, trace): DrainPrefixResult<T, S>)
    where C: FnMut(T), S: FnMut(&T) -> bool,
        requires
            old(self).well_formed(),
            forall|f: C, value: T| #[trigger] call_requires(f, (value,)),
            stop is Some ==> forall|value: &T| #[trigger] call_requires(stop.unwrap(), (value,)),
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            final(self).contents() == old(self).contents().skip(count as int),
            observed_drain(trace@, old(self).contents(), count, limit, stop.is_some()),
    {
        let ghost original = self.contents();
        let ghost capacity = self.limit();
        let ghost mut delivered = Seq::<T>::empty();
        let ghost mut checked = Seq::<(S, T, bool)>::empty();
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
                delivered == original.take(total as int),
                predicate.is_some() == stop.is_some(),
                checked.len() == if stop.is_some() { total as nat } else { 0 },
                forall|i: int| 0 <= i < checked.len() ==> {
                    let entry = #[trigger] checked[i];
                    i < original.len() && entry.1 == original[i] && !entry.2 && stop_observation(entry)
                },
                forall|f: C, value: T| #[trigger] call_requires(f, (value,)),
                predicate is Some ==> forall|value: &T| #[trigger] call_requires(predicate.unwrap(), (value,)),
            decreases limit - total,
        {
            let Some(front) = self.peek() else {
                return (total, Ghost((delivered, checked)));
            };
            if let Some(test) = &mut predicate {
                let ghost observer = *test;
                let stopped = test(front);
                proof {
                    assert(call_ensures(observer, (front,), stopped));
                    assert(*front == original[total as int]);
                    let entry = (observer, *front, stopped);
                    assert(entry.0 == observer && entry.1 == *front && entry.2 == stopped);
                    assert(exists|value: &T| *value == entry.1
                        && #[trigger] call_ensures(entry.0, (value,), entry.2)) by {
                        assert(*front == entry.1);
                        assert(call_ensures(entry.0, (front,), entry.2));
                    }
                    assert(stop_observation(entry));
                    checked = checked.push(entry);
                }
                if stopped {
                    return (total, Ghost((delivered, checked)));
                }
            }
            let item = self.poll().expect("the front was just seen");
            let ghost handed = item;
            consume(item);
            proof {
                assert(handed == original[total as int]);
                delivered = delivered.push(handed);
            }
            total += 1;
        }
        (total, Ghost((delivered, checked)))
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

#[verus_verify]
impl<T> PlainQueue<T> {
    /// Like [`drain`](Self::drain), but stops before the first element for which `stop` returns true.
    #[verus_spec(count =>
        with -> trace: Ghost<(Seq<T>, Seq<(S, T, bool)>)>
        requires
            old(self).well_formed(),
            forall|f: C, value: T| #[trigger] call_requires(f, (value,)),
            forall|value: &T| #[trigger] call_requires(stop, (value,)),
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            final(self).contents() == old(self).contents().skip(count as int),
            observed_drain(trace@, old(self).contents(), count, limit, true),
    )]
    #[inline]
    pub fn drain_while<C, S>(&mut self, consume: C, stop: S, limit: u64) -> u64
    where
        C: FnMut(T),
        S: FnMut(&T) -> bool,
    {
        let (count, _observed) = self.drain_prefix(consume, Some(stop), limit);
        proof_with! { |= _observed }
        count
    }
}

#[cfg(test)]
#[path = "../../tests/unit/queues/plain_queue.rs"]
mod tests;
