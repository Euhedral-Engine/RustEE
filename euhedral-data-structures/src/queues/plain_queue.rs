// verus: proven
use super::queue::Sink;
use super::queue_utils::RingLayout;
use vstd::prelude::*;

use ring::RingChunk;
use std_glue::{
    ChunkList, chain_back_mut, chain_front, chain_front_mut, chain_len, chain_new, chain_pop_front,
    chain_push_back, drain_next, drain_vec_prefix, finish_vec_prefix,
};
#[cfg(verus_keep_ghost)]
use std_glue::{chain, pending, saved_suffix, source_after_borrow};

mod ring;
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

/// A FIFO queue for one thread. Fixed-size rings extend the queue when the tail ring fills.
#[repr(C)]
#[verifier::reject_recursive_types(T)]
pub struct PlainQueue<T> {
    items: QueueState<T>,
    capacity: u64,
}

#[repr(align(128))]
#[verifier::reject_recursive_types(T)]
struct QueueState<T> {
    chunks: ChunkList<RingChunk<T>>,
    _slots: Ghost<usize>,
    count: u64,
}

impl<T> QueueState<T> {
    closed spec fn rings(&self) -> Seq<RingChunk<T>> {
        chain(self.chunks)
    }

    closed spec fn contents(&self) -> Seq<T> {
        chunk_contents(self.rings())
    }

    closed spec fn valid(&self) -> bool {
        &&& self.rings().len() > 0
        &&& self._slots@ >= 2
        &&& self.count == self.contents().len()
        &&& forall|i: int| 0 <= i < self.rings().len() ==> {
            let ring = #[trigger] self.rings()[i];
            ring.valid() && ring.slot_count() == self._slots@
                && (self.rings().len() > 1 ==> ring.contents().len() > 0)
        }
    }

    fn new(slots: usize) -> (state: Self)
        requires slots >= 2,
        ensures state.valid(), state.contents().len() == 0, state._slots@ == slots,
    {
        let mut chunks = chain_new();
        chain_push_back(&mut chunks, RingChunk::new(slots));
        let state = Self { chunks, _slots: Ghost(slots), count: 0 };
        proof {
            reveal_with_fuel(chunk_contents, 2);
        }
        state
    }

    #[inline]
    fn push(&mut self, item: T)
        requires old(self).valid(), old(self).count < u64::MAX,
        ensures final(self).valid(), final(self).contents() == old(self).contents().push(item),
        no_unwind
    {
        let ghost before = self.rings();
        let ghost slots = self._slots@;
        let ghost last = before.len() as int - 1;
        let tail = chain_back_mut(&mut self.chunks);
        if tail.is_full() {
            assert(before[last].slot_count() >= 2) by { assert(before[last].slot_count() == slots); }
            let mut next = tail.empty_like();
            next.push(item);
            assert(self.rings() == before);
            chain_push_back(&mut self.chunks, next);
            proof {
                push_chunk_contents(before, next);
                assert forall|i: int| 0 <= i < self.rings().len() implies {
                    let ring = #[trigger] self.rings()[i];
                    ring.valid() && ring.slot_count() == slots && ring.contents().len() > 0
                } by {
                    if i == before.len() {
                        assert(self.rings()[i] == next);
                    } else {
                        assert(self.rings()[i] == before[i]);
                        if before.len() == 1 {
                            assert(before[i] == before.last());
                        }
                    }
                }
            }
        } else {
            tail.push(item);
            proof {
                let updated = self.rings();
                assert(updated == before.update(last, updated.last()));
                append_to_tail_contents(before, updated.last(), item);
                assert forall|i: int| 0 <= i < updated.len() implies {
                    let ring = #[trigger] updated[i];
                    ring.valid() && ring.slot_count() == slots
                        && (updated.len() > 1 ==> ring.contents().len() > 0)
                } by {
                    if i == last {
                        assert(updated[i] == updated.last());
                    } else {
                        assert(updated[i] == before[i]);
                    }
                }
            }
        }
        self.count += 1;
    }

    #[inline]
    fn peek(&self) -> (item: Option<&T>)
        requires self.valid(),
        ensures
            item.is_some() == (self.contents().len() > 0),
            item is Some ==> *item.unwrap() == self.contents()[0],
    {
        let ring = chain_front(&self.chunks).expect("active chunk chain");
        proof {
            reveal_with_fuel(chunk_contents, 2);
            if self.rings().len() == 1 {
                assert(self.rings().skip(1) =~= Seq::<RingChunk<T>>::empty());
            } else {
                assert(ring.contents().len() > 0);
            }
        }
        ring.front()
    }

    #[inline]
    fn pop(&mut self) -> (item: Option<T>)
        requires old(self).valid(),
        ensures
            final(self).valid(),
            match item {
                Some(value) => old(self).contents().len() > 0 && value == old(self).contents()[0]
                    && final(self).contents() == old(self).contents().skip(1),
                None => old(self).contents().len() == 0 && final(self).contents() == old(self).contents(),
            },
        no_unwind
    {
        if self.count == 0 {
            return None;
        }
        let ghost before = self.rings();
        let ghost slots = self._slots@;
        let head = chain_front_mut(&mut self.chunks);
        proof {
            reveal_with_fuel(chunk_contents, 2);
            if before.len() == 1 {
                assert(before.skip(1) =~= Seq::<RingChunk<T>>::empty());
            }
            assert(head.contents().len() > 0);
        }
        let item = head.pop();
        let empty = head.is_empty();
        let ghost updated = self.rings();
        proof {
            assert(updated.skip(1) =~= before.skip(1));
            assert(chunk_contents(updated) =~= chunk_contents(before).skip(1));
        }
        if empty && chain_len(&self.chunks) > 1 {
            let _retired = chain_pop_front(&mut self.chunks);
            proof {
                assert(self.rings() =~= before.skip(1));
                assert(self.contents() =~= chunk_contents(updated));
                assert forall|i: int| 0 <= i < self.rings().len() implies {
                    let ring = #[trigger] self.rings()[i];
                    ring.valid() && ring.slot_count() == slots && ring.contents().len() > 0
                } by {
                    assert(self.rings()[i] == before[i + 1]);
                }
            }
        } else {
            proof {
                assert forall|i: int| 0 <= i < updated.len() implies {
                    let ring = #[trigger] updated[i];
                    ring.valid() && ring.slot_count() == slots
                        && (updated.len() > 1 ==> ring.contents().len() > 0)
                } by {
                    if i > 0 {
                        assert(updated[i] == before[i]);
                    }
                }
            }
        }
        self.count -= 1;
        Some(item)
    }
}

closed spec fn chunk_contents<T>(rings: Seq<RingChunk<T>>) -> Seq<T>
    decreases rings.len(),
{
    if rings.len() == 0 {
        Seq::empty()
    } else {
        rings[0].contents() + chunk_contents(rings.skip(1))
    }
}

proof fn push_chunk_contents<T>(rings: Seq<RingChunk<T>>, added: RingChunk<T>)
    ensures chunk_contents(rings.push(added)) == chunk_contents(rings) + added.contents(),
    decreases rings.len(),
{
    reveal_with_fuel(chunk_contents, 2);
    if rings.len() == 0 {
        assert(rings.push(added).skip(1) =~= Seq::<RingChunk<T>>::empty());
        assert(chunk_contents(rings.push(added)) =~= chunk_contents(rings) + added.contents());
    } else {
        assert(rings.push(added).skip(1) =~= rings.skip(1).push(added));
        push_chunk_contents(rings.skip(1), added);
        assert(chunk_contents(rings.push(added)) =~= chunk_contents(rings) + added.contents());
    }
}

proof fn append_to_tail_contents<T>(rings: Seq<RingChunk<T>>, updated: RingChunk<T>, item: T)
    requires rings.len() > 0, updated.contents() == rings.last().contents().push(item),
    ensures
        chunk_contents(rings.update(rings.len() as int - 1, updated))
            == chunk_contents(rings).push(item),
    decreases rings.len(),
{
    reveal_with_fuel(chunk_contents, 2);
    let updated_chain = rings.update(rings.len() as int - 1, updated);
    if rings.len() == 1 {
        assert(rings.skip(1) =~= Seq::<RingChunk<T>>::empty());
        assert(updated_chain.skip(1) =~= Seq::<RingChunk<T>>::empty());
        assert(chunk_contents(updated_chain) =~= updated.contents());
        assert(chunk_contents(rings) =~= rings.last().contents());
    } else {
        assert(updated_chain.skip(1) =~= rings.skip(1).update(rings.len() as int - 2, updated));
        assert(rings.skip(1).last() == rings.last());
        append_to_tail_contents(rings.skip(1), updated, item);
    }
    assert(chunk_contents(updated_chain) =~= chunk_contents(rings).push(item));
}

impl<T> PlainQueue<T> {
    pub closed spec fn contents(&self) -> Seq<T> {
        self.items.contents()
    }

    pub closed spec fn limit(&self) -> u64 {
        self.capacity
    }

    pub closed spec fn well_formed(&self) -> bool {
        &&& self.items.valid()
        &&& self.limit() > 0
        &&& self.contents().len() <= self.limit()
    }

    #[verifier::type_invariant]
    closed spec fn maintained(&self) -> bool {
        self.well_formed()
    }

    /// An unbounded queue whose fixed rings reserve one slot.
    pub fn new(chunk_size: usize) -> (queue: Self)
        ensures queue.well_formed(), queue.limit() == u64::MAX, queue.contents().len() == 0,
    {
        let requested = chunk_size.max(2);
        proof { assert(requested >= 2); }
        let layout = RingLayout::new(requested as u64);
        let room = layout.len();
        Self {
            items: QueueState::new(room),
            capacity: u64::MAX,
        }
    }

    /// A queue that holds exactly `capacity` elements.
    ///
    /// # Panics
    ///
    /// Panics if `capacity` is zero or the ring cannot be allocated.
    pub fn bounded(capacity: usize) -> (queue: Self)
        requires 0 < capacity < usize::MAX,
        ensures queue.well_formed(), queue.limit() == capacity, queue.contents().len() == 0,
    {
        assert!(capacity > 0, "capacity must be positive");
        assert!(capacity < usize::MAX, "capacity must leave room for the spare slot");
        Self {
            items: QueueState::new(capacity + 1),
            capacity: capacity as u64,
        }
    }

    /// Appends `item`, or returns it if a bounded queue is full.
    #[inline]
    pub fn offer(&mut self, item: T) -> (result: Result<(), T>)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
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
        self.items.push(item);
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
        let ghost original = self.contents();
        let ghost incoming = items@;
        let ghost capacity = self.limit();
        let mut drain = drain_vec_prefix(items, count);
        let ghost after_borrow = source_after_borrow(drain);
        let mut moved = 0;
        while moved < count
            invariant
                self.well_formed(),
                original == old(self).contents(),
                incoming == old(items)@,
                self.limit() == capacity == old(self).limit(),
                0 <= moved <= count <= incoming.len(),
                count <= capacity - original.len(),
                self.contents() == original + incoming.take(moved as int),
                pending(drain) == incoming.subrange(moved as int, count as int),
                saved_suffix(drain) == incoming.skip(count as int),
                source_after_borrow(drain) == after_borrow,
            decreases count - moved,
        {
            let item = drain_next(&mut drain).expect("next item in the selected prefix");
            let _refused = self.offer(item);
            proof {
                assert(_refused.is_ok());
                assert(incoming.take(moved as int).push(item)
                    =~= incoming.take(moved as int + 1));
            }
            moved += 1;
        }
        finish_vec_prefix(drain);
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
        self.items.pop()
    }

    #[inline]
    pub fn peek(&self) -> (item: Option<&T>)
        requires self.well_formed(),
        ensures
            item.is_some() == (self.contents().len() > 0),
            item is Some ==> *item.unwrap() == self.contents()[0],
    {
        self.items.peek()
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
        let mut guard = ClearGuard { queue: Some(self) };
        let queue = guard.queue.as_mut().expect("clear guard owns the queue");
        queue.clear_items();
        let _empty = guard.queue.take();
    }

    #[inline]
    fn clear_items(&mut self)
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            final(self).contents().len() == 0,
    {
        proof { use_type_invariant(&*self); }
        let ghost capacity = self.limit();
        while !self.is_empty()
            invariant
                self.well_formed(),
                self.limit() == capacity == old(self).limit(),
            decreases self.contents().len(),
        {
            let _discarded = self.poll();
        }
    }

    #[inline]
    pub fn size_long(&self) -> (size: u64)
        requires self.well_formed(),
        ensures size == self.contents().len(),
    {
        self.items.count
    }

    #[inline]
    pub fn is_empty(&self) -> (empty: bool)
        requires self.well_formed(),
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

// Finish clearing if a payload destructor unwinds.
#[verifier::reject_recursive_types(T)]
struct ClearGuard<'a, T> {
    queue: Option<&'a mut PlainQueue<T>>,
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
        proof { use_type_invariant(&*self); }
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
