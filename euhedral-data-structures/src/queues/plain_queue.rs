// verus: proven
use super::queue_utils::RingLayout;
#[cfg(verus_keep_ghost)]
use super::queue_utils::rounded_slots;
#[cfg(verus_keep_ghost)]
use crate::cleanup::caught_panic;
use crate::cleanup::{PanicPayload, discard_panic, resume};
use vstd::prelude::*;

use callbacks::Callbacks;
#[cfg(verus_keep_ghost)]
use callbacks::stop_observation;
pub use callbacks::{Deliveries, DrainHistory};
#[cfg(verus_keep_ghost)]
pub use callbacks::{consume_ready, prepare_callbacks, stop_ready};
use ring::RingChunk;
use std_glue::{
    ChunkList, chain_back_mut, chain_front, chain_front_mut, chain_len, chain_new, chain_pop_front,
    chain_push_back, drain_next, drain_vec_prefix, finish_vec_prefix,
};
#[cfg(verus_keep_ghost)]
use std_glue::{chain, pending, saved_suffix, source_after_borrow};

mod callbacks;
mod ring;
mod std_glue;

verus! {

pub type DrainObservation<T, C, S> = (Seq<T>, Seq<(S, T, bool, S)>, Seq<(C, T, C)>);
type DrainPrefixResult<T, C, S> = (u64, Tracked<DrainHistory<T, C, S>>);

#[verifier::prophetic]
pub open spec fn delivered_prefix<T, C: FnMut(T)>(
    calls: Seq<(C, T, C)>, consume: C, original: Seq<T>, count: u64,
) -> bool {
    &&& calls.len() == count <= original.len()
    &&& forall|i: int| 0 <= i < calls.len() ==> {
        let call = #[trigger] calls[i];
        &&& call.1 == original[i]
        &&& call.0 == consume && call.2 == consume
        &&& call.0 == if i == 0 { consume } else { calls[i - 1].2 }
        &&& call_ensures(call.0, (call.1,), ())
    }
}

#[verifier::prophetic]
pub open spec fn observed_drain<T, C: FnMut(T), S: FnMut(&T) -> bool>(
    trace: DrainObservation<T, C, S>,
    consume: C,
    stop: Option<S>,
    original: Seq<T>,
    count: u64,
    limit: u64,
) -> bool {
    let (delivered, checked, deliveries) = trace;
    &&& count <= limit
    &&& count <= original.len()
    &&& delivered == original.take(count as int)
    &&& delivered_prefix(deliveries, consume, original, count)
    &&& limit == 0 ==> checked.len() == 0
    &&& count == limit ==> checked.len() == if stop.is_some() { count as nat } else { 0 }
    &&& if stop.is_some() {
        &&& count <= checked.len() <= count + 1
        &&& forall|i: int| 0 <= i < checked.len() ==> {
            let entry = #[trigger] checked[i];
            i < original.len() && entry.1 == original[i] && entry.2 == (i == count)
                && entry.0 == stop.unwrap() && stop_observation(entry)
                && entry.0 == if i == 0 { stop.unwrap() } else { checked[i - 1].3 }
                && (entry.2 ==> count < limit)
        }
    } else {
        checked.len() == 0
    }
    &&& count < limit && count < original.len() ==> stop.is_some() && checked.len() == count + 1
}

/// A FIFO queue for one thread. Fixed-size rings extend the queue when the tail ring fills.
/// Dropping the queue contains each remaining item's destructor panic and continues cleanup.
/// Values borrowed by queued items must outlive the queue's destruction.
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
        ensures
            state.valid(),
            state.contents().len() == 0,
            state._slots@ == slots,
            state.rings().len() == 1,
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
        ensures
            final(self).valid(),
            final(self).contents() == old(self).contents().push(item),
            final(self)._slots@ == old(self)._slots@,
            old(self).rings().len() == 1 && old(self).count + 1 < old(self)._slots@ ==>
                final(self).rings().len() == 1,
        no_unwind
    {
        let ghost before = self.rings();
        let ghost slots = self._slots@;
        let ghost last = before.len() as int - 1;
        let tail = chain_back_mut(&mut self.chunks);
        if tail.is_full() {
            proof {
                if before.len() == 1 {
                    reveal_with_fuel(chunk_contents, 2);
                    assert(before.skip(1) =~= Seq::<RingChunk<T>>::empty());
                    assert(chunk_contents(before) =~= before[0].contents());
                    assert(before[last].contents().len() + 1 == slots);
                }
            }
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
            final(self)._slots@ == old(self)._slots@,
            final(self).rings().len() <= old(self).rings().len(),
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
        let ghost before = *self;
        let head = chain_front_mut(&mut self.chunks);
        proof {
            reveal_with_fuel(chunk_contents, 2);
            assert(head.contents().len() > 0);
        }
        let item = head.pop();
        let empty = head.is_empty();
        proof { assert(self.rings().skip(1) =~= before.rings().skip(1)); }
        self.finish_removal(empty, Ghost(before));
        Some(item)
    }

    #[inline]
    fn discard_front(&mut self) -> (result: Result<(), PanicPayload>)
        requires old(self).valid(), old(self).contents().len() > 0,
        ensures
            final(self).valid(),
            final(self)._slots@ == old(self)._slots@,
            final(self).rings().len() <= old(self).rings().len(),
            final(self).contents() == old(self).contents().skip(1),
            result matches Err(payload) ==> caught_panic(payload),
        no_unwind
    {
        let ghost before = *self;
        let head = chain_front_mut(&mut self.chunks);
        proof {
            reveal_with_fuel(chunk_contents, 2);
            assert(head.contents().len() > 0);
        }
        let result = head.discard_front();
        let empty = head.is_empty();
        proof { assert(self.rings().skip(1) =~= before.rings().skip(1)); }
        self.finish_removal(empty, Ghost(before));
        result
    }

    #[inline]
    fn finish_removal(&mut self, empty: bool, Ghost(before): Ghost<Self>)
        requires
            before.valid(), before.count > 0,
            old(self).count == before.count, old(self)._slots@ == before._slots@,
            old(self).rings().len() == before.rings().len(),
            old(self).rings().skip(1) == before.rings().skip(1),
            old(self).rings()[0].valid(),
            old(self).rings()[0].slot_count() == before._slots@,
            before.rings()[0].contents().len() > 0,
            old(self).rings()[0].contents() == before.rings()[0].contents().skip(1),
            empty == (old(self).rings()[0].contents().len() == 0),
        ensures
            final(self).valid(),
            final(self)._slots@ == before._slots@,
            final(self).rings().len() <= before.rings().len(),
            final(self).contents() == before.contents().skip(1),
        no_unwind
    {
        let ghost rings = before.rings();
        let ghost slots = before._slots@;
        let ghost updated = self.rings();
        proof {
            reveal_with_fuel(chunk_contents, 2);
            assert(chunk_contents(updated) =~= chunk_contents(rings).skip(1));
        }
        if empty && chain_len(&self.chunks) > 1 {
            let _retired = chain_pop_front(&mut self.chunks);
            proof {
                assert(self.rings() =~= rings.skip(1));
                assert(self.contents() =~= chunk_contents(updated));
                assert forall|i: int| 0 <= i < self.rings().len() implies {
                    let ring = #[trigger] self.rings()[i];
                    ring.valid() && ring.slot_count() == slots && ring.contents().len() > 0
                } by {
                    assert(self.rings()[i] == rings[i + 1]);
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
                        assert(updated.skip(1)[i - 1] == updated[i]);
                        assert(rings.skip(1)[i - 1] == rings[i]);
                        assert(updated[i] == rings[i]);
                    }
                }
            }
        }
        self.count -= 1;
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

    /// The length of each ring, including its spare slot.
    pub closed spec fn ring_slots(&self) -> usize {
        self.items._slots@
    }

    pub closed spec fn limit(&self) -> u64 {
        self.capacity
    }

    pub closed spec fn ring_count(&self) -> nat {
        self.items.rings().len()
    }

    pub closed spec fn well_formed(&self) -> bool {
        &&& self.items.valid()
        &&& self.limit() > 0
        &&& self.contents().len() <= self.limit()
        &&& self.limit() < u64::MAX ==>
            self.ring_count() == 1 && self.ring_slots() == self.limit() + 1
    }

    #[verifier::type_invariant]
    closed spec fn maintained(&self) -> bool {
        self.well_formed()
    }

    /// An unbounded queue whose fixed rings reserve one slot.
    pub fn new(chunk_size: usize) -> (queue: Self)
        ensures
            queue.well_formed(),
            queue.limit() == u64::MAX,
            queue.contents().len() == 0,
            queue.ring_count() == 1,
            queue.ring_slots() == rounded_slots(if chunk_size < 2 { 2 } else { chunk_size as u64 }),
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
        ensures
            queue.well_formed(),
            queue.limit() == capacity,
            queue.ring_slots() == capacity + 1,
            queue.ring_count() == 1,
            queue.contents().len() == 0,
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
            final(self).ring_slots() == old(self).ring_slots(),
            final(self).limit() < u64::MAX ==> final(self).ring_count() == 1,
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
            final(self).ring_slots() == old(self).ring_slots(),
            final(self).limit() < u64::MAX ==> final(self).ring_count() == 1,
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
                self.ring_slots() == old(self).ring_slots(),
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
            final(self).ring_slots() == old(self).ring_slots(),
            final(self).limit() < u64::MAX ==> final(self).ring_count() == 1,
            match item {
                Some(value) => old(self).contents().len() > 0
                    && value == old(self).contents()[0]
                    && final(self).contents() == old(self).contents().skip(1),
                None => old(self).contents().len() == 0 && final(self).contents() == old(self).contents(),
            },
        no_unwind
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

    #[inline]
    fn drain_unconditional<C: FnMut(T)>(&mut self, consume: C, limit: u64)
        -> ((count, receipt): (u64, Tracked<Deliveries<T, C>>))
        requires old(self).well_formed(), limit == 0 || consume_ready(consume),
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            final(self).ring_slots() == old(self).ring_slots(),
            final(self).limit() < u64::MAX ==> final(self).ring_count() == 1,
            count <= limit,
            count == limit || count == old(self).contents().len(),
            final(self).contents() == old(self).contents().skip(count as int),
            receipt@.consumer() == consume,
            delivered_prefix(receipt@.calls(), consume, old(self).contents(), count),
    {
        let (count, Tracked(history)) = self.drain_prefix(consume, without_stop(|_: &T| false), limit);
        let tracked receipt = history.into_deliveries();
        (count, Tracked(receipt))
    }

    #[inline]
    #[verifier::rlimit(14)]
    fn drain_prefix<C, S>(&mut self, consume: C, stop: Option<S>, limit: u64)
        -> ((count, trace): DrainPrefixResult<T, C, S>)
    where C: FnMut(T), S: FnMut(&T) -> bool,
        requires
            old(self).well_formed(),
            limit == 0 || consume_ready(consume),
            limit > 0 && stop.is_some() ==> stop_ready(stop.unwrap()),
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            final(self).ring_slots() == old(self).ring_slots(),
            final(self).limit() < u64::MAX ==> final(self).ring_count() == 1,
            final(self).contents() == old(self).contents().skip(count as int),
            trace@.supplied() == (consume, stop),
            observed_drain((trace@.delivered(), trace@.checked(), trace@.deliveries()), consume, stop, old(self).contents(), count, limit),
    {
        let ghost original = self.contents();
        let ghost capacity = self.limit();
        let mut callbacks = Callbacks::new(consume, stop);
        let mut total = 0;
        while total < limit
            invariant
                self.well_formed(),
                original == old(self).contents(),
                capacity == old(self).limit(),
                self.limit() == capacity,
                self.ring_slots() == old(self).ring_slots(),
                total <= limit,
                total <= original.len(),
                self.contents() == original.skip(total as int),
                callbacks.supplied() == (consume, stop),
                callbacks.consumer() == consume,
                callbacks.predicate() == stop,
                callbacks.delivered() == original.take(total as int),
                callbacks.has_predicate() == stop.is_some(),
                callbacks.checked().len() == if stop.is_some() { total as nat } else { 0 },
                forall|i: int| 0 <= i < callbacks.checked().len() ==> {
                    let entry = #[trigger] callbacks.checked()[i];
                    i < original.len() && entry.1 == original[i] && !entry.2
                        && entry.0 == stop.unwrap() && stop_observation(entry)
                        && entry.0 == if i == 0 { stop.unwrap() } else { callbacks.checked()[i - 1].3 }
                },
                limit == 0 || callbacks.ready(),
                callbacks.deliveries().len() == total,
                callbacks.consumer() == if total == 0 { consume } else { callbacks.deliveries().last().2 },
                stop.is_some() ==> callbacks.predicate().unwrap() ==
                    if total == 0 { stop.unwrap() } else { callbacks.checked().last().3 },
                forall|i: int| 0 <= i < callbacks.deliveries().len() ==> {
                    let call = #[trigger] callbacks.deliveries()[i];
                    &&& call.1 == original[i]
                    &&& call.0 == consume && call.2 == consume
                    &&& call.0 == if i == 0 { consume } else { callbacks.deliveries()[i - 1].2 }
                    &&& call_ensures(call.0, (call.1,), ())
                },
            decreases limit - total,
        {
            let Some(front) = self.peek() else {
                return (total, callbacks.finish());
            };
            if callbacks.test(front) {
                return (total, callbacks.finish());
            }
            let item = self.poll().expect("the front was just seen");
            let ghost handed = item;
            callbacks.deliver(item);
            proof {
                assert(handed == original[total as int]);
                assert(original.take(total as int).push(handed) =~= original.take(total as int + 1));
            }
            total += 1;
        }
        (total, callbacks.finish())
    }

    /// Removes every queued item. If an item destructor panics, cleanup of the remaining items
    /// finishes before the original panic continues.
    pub fn clear(&mut self)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            final(self).ring_slots() == old(self).ring_slots(),
            final(self).limit() < u64::MAX ==> final(self).ring_count() == 1,
            final(self).contents() == Seq::<T>::empty(),
    {
        let mut guard = ClearGuard { queue: Some(self) };
        let queue = guard.queue.as_mut().expect("clear guard owns the queue");
        queue.clear_items(false);
        let _empty = guard.queue.take();
    }

    #[inline]
    fn clear_items(&mut self, quietly: bool)
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            final(self).ring_slots() == old(self).ring_slots(),
            final(self).limit() < u64::MAX ==> final(self).ring_count() == 1,
            final(self).contents().len() == 0,
        no_unwind when quietly
    {
        proof { use_type_invariant(&*self); }
        let ghost capacity = self.limit();
        while !self.is_empty()
            invariant
                self.well_formed(),
                self.limit() == capacity == old(self).limit(),
                self.ring_slots() == old(self).ring_slots(),
            decreases self.contents().len(),
        {
            if let Err(payload) = self.items.discard_front() {
                if quietly {
                    discard_panic(payload);
                } else {
                    resume(payload);
                }
            }
        }
    }

    #[inline]
    pub fn size_long(&self) -> (size: u64)
        requires self.well_formed(),
        ensures size == self.contents().len(),
        no_unwind
    {
        self.items.count
    }

    #[inline]
    pub fn is_empty(&self) -> (empty: bool)
        requires self.well_formed(),
        ensures empty == (self.contents().len() == 0),
        no_unwind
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

} // verus!

#[verus_verify]
impl<T> PlainQueue<T> {
    /// Hands up to `limit` elements to `consume`, oldest first, and returns how many.
    #[verus_spec(count =>
        with -> trace: Tracked<Deliveries<T, C>>
        requires
            old(self).well_formed(),
            limit == 0 || consume_ready(consume),
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            final(self).ring_slots() == old(self).ring_slots(),
            final(self).limit() < u64::MAX ==> final(self).ring_count() == 1,
            count <= limit,
            count == limit || count == old(self).contents().len(),
            final(self).contents() == old(self).contents().skip(count as int),
            trace@.consumer() == consume,
            delivered_prefix(trace@.calls(), consume, old(self).contents(), count),
    )]
    #[inline]
    pub fn drain<C: FnMut(T)>(&mut self, consume: C, limit: u64) -> u64 {
        let (count, _receipt) = self.drain_unconditional(consume, limit);
        proof_with! { |= _receipt }
        count
    }

    /// Hands all queued elements to `consume` in queue order and returns how many.
    #[verus_spec(count =>
        with -> trace: Tracked<Deliveries<T, C>>
        requires old(self).well_formed(), consume_ready(consume),
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            final(self).ring_slots() == old(self).ring_slots(),
            final(self).limit() < u64::MAX ==> final(self).ring_count() == 1,
            count == old(self).contents().len(),
            final(self).contents().len() == 0,
            trace@.consumer() == consume,
            delivered_prefix(trace@.calls(), consume, old(self).contents(), count),
    )]
    #[inline]
    pub fn drain_all<C: FnMut(T)>(&mut self, consume: C) -> u64 {
        let (count, _receipt) = self.drain_unconditional(consume, u64::MAX);
        proof_with! { |= _receipt }
        count
    }

    /// Like [`drain`](Self::drain), but stops before the first element for which `stop` returns true.
    #[verus_spec(count =>
        with -> trace: Tracked<DrainHistory<T, C, S>>
        requires
            old(self).well_formed(),
            limit == 0 || consume_ready(consume),
            limit > 0 ==> stop_ready(stop),
        ensures
            final(self).well_formed(),
            final(self).limit() == old(self).limit(),
            final(self).ring_slots() == old(self).ring_slots(),
            final(self).limit() < u64::MAX ==> final(self).ring_count() == 1,
            final(self).contents() == old(self).contents().skip(count as int),
            trace@.supplied() == (consume, Some(stop)),
            observed_drain((trace@.delivered(), trace@.checked(), trace@.deliveries()), consume, Some(stop), old(self).contents(), count, limit),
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
