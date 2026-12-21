// verus: proven
use vstd::prelude::*;

use crate::cleanup::{clear_vec, discard_vec};
use crate::collections::vec_support::{vec_pop_reserved, vec_with_capacity};
use crate::queues::{Consumer, Multi, Single};

#[cfg(verus_keep_ghost)]
use super::capacity::MAX_CAPACITY;
use super::capacity::{PoolCapacityError, validate_capacity};
use super::pooled::Pooled;
use super::queue_boundary::{bounded_pair, clear_shared, clear_single, poll, refill};
#[cfg(verus_keep_ghost)]
use super::recycler::OfferObservation;
use super::recycler::{PoolRecycler, ReturnOwner};
use super::return_drop::Reset;

#[cfg(verus_keep_ghost)]
use super::queue_boundary::{SharedClear, consumer_id, producer_id, queue_capacity};
#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::rounded_power_of_two;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::rounded_slots;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVar;

verus! {

/// Default bounded capacity for both object pools.
pub const DEFAULT_CAPACITY: usize = 8_192;

/// Maximum size of a refill into a single-owner pool's checkout buffer.
pub const MAX_BATCH: usize = 256;

proof fn default_capacity_is_valid()
    ensures 1 <= DEFAULT_CAPACITY <= MAX_CAPACITY, rounded_slots(DEFAULT_CAPACITY as u64) == DEFAULT_CAPACITY,
{
    assert(1 <= DEFAULT_CAPACITY <= MAX_CAPACITY) by (compute);
    assert(pow2(13) == DEFAULT_CAPACITY) by {
        assert(DEFAULT_CAPACITY == 8192) by (compute);
        reveal_with_fuel(vstd::arithmetic::power::pow, 15);
    }
    rounded_power_of_two(DEFAULT_CAPACITY as u64, 13);
}

/// Single-consumer bounded object pool (`&mut self` checkout, multi-producer return).
///
/// Any thread may return items through [`recycle`](Self::recycle) or a [`PoolRecycler<T>`].
/// Automatic cleanup contains destructor panics and continues through buffered and queued items.
#[verifier::reject_recursive_types(T)]
pub struct SinglePool<T> {
    consumer: Consumer<T, Single>,
    producer: ReturnOwner<T>,
    buffer: CheckoutBuffer<T>,
    batch: usize,
    capacity: usize,
}

/// Multi-consumer bounded object pool (`&self` checkout and return from any thread).
///
/// [`take`](Self::take) polls once and returns `None` at once on a miss.
/// Automatic cleanup contains destructor panics and continues through queued items.
#[verifier::reject_recursive_types(T)]
pub struct SharedPool<T> {
    consumer: Consumer<T, Multi>,
    producer: ReturnOwner<T>,
    capacity: usize,
}

#[repr(transparent)]
pub(super) struct CheckoutBuffer<T>(Vec<T>);

impl<T> CheckoutBuffer<T> {
    pub(super) fn discard(&mut self)
        no_unwind
    {
        discard_vec(&mut self.0);
    }
}

/// A checkout either serves its existing buffer or refills it from the queue.
#[allow(dead_code, reason = "used only in proof receipts")]
pub ghost enum Checkout<T> {
    Buffered,
    Refilled(Seq<T>),
}

pub open spec fn popped<T>(before: Seq<T>, after: Seq<T>, result: Option<T>) -> bool {
    if before.len() == 0 {
        result == None && after == before
    } else {
        result == Some(before.last()) && after == before.drop_last()
    }
}

impl<T> SinglePool<T> {
    pub closed spec fn queue_bound(&self) -> usize {
        self.capacity
    }

    pub closed spec fn queue_id(&self) -> Loc {
        consumer_id(self.consumer)
    }

    pub closed spec fn buffer(&self) -> Seq<T> {
        self.buffer.0@
    }

    pub closed spec fn batch_bound(&self) -> usize {
        self.batch
    }

    pub closed spec fn namespace(&self) -> int {
        self.producer.namespace()
    }

    pub closed spec fn gate_id(&self) -> Loc {
        self.producer.gate_id()
    }

    pub closed spec fn valid(&self) -> bool {
        &&& 1 <= self.capacity <= MAX_CAPACITY
        &&& !self.producer.is_closed()
        &&& self.batch == if self.capacity < MAX_BATCH { self.capacity } else { MAX_BATCH }
        &&& self.buffer().len() <= self.batch <= allocated_capacity(self.buffer.0)
        &&& consumer_id(self.consumer) == producer_id(self.producer.producer())
        &&& queue_capacity(consumer_id(self.consumer)) == self.capacity
    }
}

impl<T> SharedPool<T> {
    pub closed spec fn queue_bound(&self) -> usize {
        self.capacity
    }

    pub closed spec fn queue_id(&self) -> Loc {
        consumer_id(self.consumer)
    }

    pub closed spec fn namespace(&self) -> int {
        self.producer.namespace()
    }

    pub closed spec fn gate_id(&self) -> Loc {
        self.producer.gate_id()
    }

    #[verifier::type_invariant]
    spec fn bounded_storage(&self) -> bool {
        &&& 1 <= self.capacity <= MAX_CAPACITY
        &&& !self.producer.is_closed()
        &&& consumer_id(self.consumer) == producer_id(self.producer.producer())
        &&& queue_capacity(consumer_id(self.consumer)) == self.capacity
    }
}

} // verus!

#[verus_verify]
impl<T> SinglePool<T> {
    /// Creates an empty pool with [`DEFAULT_CAPACITY`].
    #[verus_spec(pool =>
        with Ghost(namespace): Ghost<int>
        ensures
            pool.valid(), pool.queue_bound() == DEFAULT_CAPACITY,
            pool.buffer().len() == 0,
            pool.namespace() == namespace,
    )]
    pub fn new() -> Self {
        proof_decl! { default_capacity_is_valid(); }
        let pool = {
            proof_with! { Ghost(namespace) }
            Self::with_capacity(DEFAULT_CAPACITY)
        };
        pool.expect("DEFAULT_CAPACITY is a valid pool capacity")
    }

    /// Creates an empty pool whose return queue holds `requested.next_power_of_two()` items.
    ///
    /// # Errors
    ///
    /// Returns [`PoolCapacityError`] if the rounded capacity falls outside the supported range.
    #[verus_spec(result =>
        with Ghost(namespace): Ghost<int>
        ensures
            result.is_ok() == (1 <= requested <= MAX_CAPACITY),
            match result {
                Ok(pool) => pool.valid() && pool.queue_bound() == rounded_slots(requested as u64)
                    && pool.buffer().len() == 0 && pool.namespace() == namespace,
                Err(error) => error.requested == requested,
            },
    )]
    pub fn with_capacity(requested: usize) -> Result<Self, PoolCapacityError> {
        let capacity = validate_capacity(requested)?;
        let (consumer, producer) = bounded_pair::<T, Single>(capacity);
        let batch = capacity.min(MAX_BATCH);
        let producer = {
            proof_with! { Ghost(namespace) }
            super::recycler::create_owner(producer)
        };
        Ok(Self {
            consumer,
            producer,
            buffer: CheckoutBuffer(vec_with_capacity(batch)),
            batch,
            capacity,
        })
    }

    /// Maximum items the return queue holds before excess returns are dropped.
    #[verus_spec(capacity => ensures capacity == self.queue_bound(), opens_invariants none no_unwind)]
    #[inline]
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// Returns a weak handle that can recycle items back to this pool from any thread.
    #[verus_spec(recycler =>
        requires self.valid(),
        ensures
            recycler.gate_id() == self.gate_id(), recycler.namespace() == self.namespace(),
            recycler.return_queue() == self.queue_id(), recycler.return_capacity() == self.queue_bound(),
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub fn recycler(&self) -> PoolRecycler<T> {
        self.producer.recycler()
    }

    /// Consumes this pool and closes admission to its recyclers. A return already admitted may finish.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> witness: Tracked<GhostVar<bool>>
        requires self.valid(),
        ensures witness@.id() == self.gate_id(), witness@@,
        opens_invariants [self.namespace()]
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the close witness alongside unit"
    )]
    pub fn close(self) {
        let Self {
            mut producer,
            consumer: _consumer,
            buffer: _buffer,
            ..
        } = self;
        proof_decl! { let tracked closed; }
        proof_with! { Tracked(view) => Tracked(closed) }
        producer.close();
        proof_decl! { let tracked witness = closed.tracked_unwrap(); }
        proof_with! { |= Tracked(witness) }
        ()
    }

    /// Attempts to return an item, or hands the original item back when the return queue is full.
    #[verus_spec(result =>
        with -> sent: Ghost<OfferObservation<T>>
        requires self.valid(),
        ensures
            producer_id(sent@.0) == self.queue_id(),
            sent@.1 == item, sent@.2 == result,
            result matches Err(refused) ==> refused == item,
        opens_invariants none
    )]
    #[inline]
    pub fn try_recycle(&self, item: T) -> Result<(), T> {
        proof_decl! { let ghost observed; }
        let result = {
            proof_with! { => Ghost(observed) }
            self.producer.offer(item)
        };
        proof_with! { |= Ghost(observed) }
        result
    }

    /// Checks out one recycled item, refilling the local buffer from the return queue when needed.
    #[verus_spec(result =>
        with -> receipt: Ghost<Checkout<T>>
        requires old(self).valid(),
        ensures
            final(self).valid(),
            final(self).queue_bound() == old(self).queue_bound(),
            final(self).gate_id() == old(self).gate_id(),
            final(self).namespace() == old(self).namespace(),
            match receipt@ {
                Checkout::Buffered => old(self).buffer().len() > 0
                    && popped(old(self).buffer(), final(self).buffer(), result),
                Checkout::Refilled(items) => old(self).buffer().len() == 0
                    && items.len() <= old(self).batch_bound()
                    && popped(items, final(self).buffer(), result),
            },
        opens_invariants none
    )]
    #[inline]
    pub fn take(&mut self) -> Option<T> {
        match vec_pop_reserved(&mut self.buffer.0) {
            Some(item) => {
                proof_with! { |= Ghost(Checkout::Buffered) }
                Some(item)
            }
            None => {
                proof_decl! { let ghost items; }
                let item = {
                    proof_with! { => Ghost(items) }
                    self.refill_and_pop()
                };
                proof_with! { |= Ghost(Checkout::Refilled(items)) }
                item
            }
        }
    }

    #[verus_spec(result =>
        with -> removed: Ghost<Seq<T>>
        requires old(self).valid(), old(self).buffer().len() == 0,
        ensures
            final(self).valid(),
            final(self).queue_bound() == old(self).queue_bound(),
            final(self).gate_id() == old(self).gate_id(),
            final(self).namespace() == old(self).namespace(),
            removed@.len() <= old(self).batch_bound(),
            popped(removed@, final(self).buffer(), result),
        opens_invariants none
    )]
    #[cold]
    fn refill_and_pop(&mut self) -> Option<T> {
        let _removed = refill(&mut self.consumer, &mut self.buffer.0, self.batch);
        proof_with! { |= _removed }
        vec_pop_reserved(&mut self.buffer.0)
    }

    /// Checks out a recycled item or constructs a fresh item with the supplied factory.
    #[verus_spec(result =>
        with -> observed: Ghost<Option<T>>
        requires old(self).valid(), call_requires(init, ()),
        ensures final(self).valid(), match observed@ {
            Some(item) => result == item,
            None => call_ensures(init, (), result),
        },
    )]
    #[inline]
    pub fn get_or_create(&mut self, init: impl FnOnce() -> T) -> T {
        proof_decl! { let ghost _checkout; }
        let item = {
            proof_with! { => Ghost(_checkout) }
            self.take()
        };
        let (result, _observed) = verus_exec_expr! {{
            let ghost observed = item;
            let value = match item {
                Some(item) => item,
                None => init(),
            };
            (value, Ghost(observed))
        }};
        proof_with! { |= _observed }
        result
    }

    /// Drops all buffered and published queued items. The pool remains usable at the same capacity.
    #[verus_spec(_ =>
        with -> observed: Ghost<Loc>
        requires old(self).valid(),
        ensures final(self).valid(),
            observed@ == old(self).queue_id(),
            final(self).buffer().len() == 0,
            final(self).gate_id() == old(self).gate_id(),
            final(self).queue_bound() == old(self).queue_bound(),
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside unit"
    )]
    pub fn clear(&mut self) {
        clear_vec(&mut self.buffer.0);
        let _observed = clear_single(&mut self.consumer);
        proof_with! { |= _observed }
        ()
    }
}

#[verus_verify]
impl<T> SharedPool<T> {
    /// Creates an empty pool with [`DEFAULT_CAPACITY`].
    #[verus_spec(pool =>
        with Ghost(namespace): Ghost<int>
        ensures pool.queue_bound() == DEFAULT_CAPACITY, pool.namespace() == namespace,
    )]
    pub fn new() -> Self {
        proof_decl! { default_capacity_is_valid(); }
        let pool = {
            proof_with! { Ghost(namespace) }
            Self::with_capacity(DEFAULT_CAPACITY)
        };
        pool.expect("DEFAULT_CAPACITY is a valid pool capacity")
    }

    /// Creates an empty pool holding `requested.next_power_of_two()` items.
    ///
    /// # Errors
    ///
    /// Returns [`PoolCapacityError`] if the rounded capacity falls outside the supported range.
    #[verus_spec(result =>
        with Ghost(namespace): Ghost<int>
        ensures
            result.is_ok() == (1 <= requested <= MAX_CAPACITY),
            match result {
                Ok(pool) => pool.queue_bound() == rounded_slots(requested as u64)
                    && pool.namespace() == namespace,
                Err(error) => error.requested == requested,
            },
    )]
    pub fn with_capacity(requested: usize) -> Result<Self, PoolCapacityError> {
        let capacity = validate_capacity(requested)?;
        let (consumer, producer) = bounded_pair::<T, Multi>(capacity);
        let producer = {
            proof_with! { Ghost(namespace) }
            super::recycler::create_owner(producer)
        };
        Ok(Self {
            consumer,
            producer,
            capacity,
        })
    }

    /// Maximum items the pool holds before excess returns are dropped.
    #[verus_spec(capacity => ensures capacity == self.queue_bound(), opens_invariants none no_unwind)]
    #[inline]
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// Returns a weak handle that can recycle items back to this pool from any thread.
    #[verus_spec(recycler =>
        ensures
            recycler.gate_id() == self.gate_id(), recycler.namespace() == self.namespace(),
            recycler.return_queue() == self.queue_id(), recycler.return_capacity() == self.queue_bound(),
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub fn recycler(&self) -> PoolRecycler<T> {
        proof_decl! { use_type_invariant(self); }
        self.producer.recycler()
    }

    /// Consumes this pool and closes admission to its recyclers. A return already admitted may finish.
    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen> -> witness: Tracked<GhostVar<bool>>
        ensures witness@.id() == self.gate_id(), witness@@,
        opens_invariants [self.namespace()]
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the close witness alongside unit"
    )]
    pub fn close(self) {
        proof_decl! {
            use_type_invariant(&self);
            let tracked closed;
        }
        let Self {
            mut producer,
            consumer: _consumer,
            ..
        } = self;
        proof_with! { Tracked(view) => Tracked(closed) }
        producer.close();
        proof_decl! { let tracked witness = closed.tracked_unwrap(); }
        proof_with! { |= Tracked(witness) }
        ()
    }

    /// Attempts to return an item, or hands the original item back when the pool is full.
    #[verus_spec(result =>
        with -> sent: Ghost<OfferObservation<T>>
        ensures
            producer_id(sent@.0) == self.queue_id(),
            sent@.1 == item, sent@.2 == result,
            result matches Err(refused) ==> refused == item,
        opens_invariants none
    )]
    #[inline]
    pub fn try_recycle(&self, item: T) -> Result<(), T> {
        proof_decl! {
            use_type_invariant(self);
            let ghost observed;
        }
        let result = {
            proof_with! { => Ghost(observed) }
            self.producer.offer(item)
        };
        proof_with! { |= Ghost(observed) }
        result
    }

    /// Checks out one recycled item with a single poll. Returns `None` at once when the pool is empty,
    /// another consumer holds the consumer lock, or the head slot is not yet published.
    #[verus_spec(result =>
        with -> observed: Ghost<(Loc, Option<T>)>
        ensures observed@ == (self.queue_id(), result),
        opens_invariants none
        no_unwind
    )]
    #[inline]
    pub fn take(&self) -> Option<T> {
        let (item, _observed) = poll(&self.consumer);
        proof_with! { |= _observed }
        item
    }

    /// Checks out a recycled item or constructs a fresh item with the supplied factory.
    #[verus_spec(result =>
        with -> observed: Ghost<Option<T>>
        requires call_requires(init, ()),
        ensures match observed@ {
            Some(item) => result == item,
            None => call_ensures(init, (), result),
        },
    )]
    #[inline]
    pub fn get_or_create(&self, init: impl FnOnce() -> T) -> T {
        proof_decl! { let ghost _checkout; }
        let item = {
            proof_with! { => Ghost(_checkout) }
            self.take()
        };
        let (result, _observed) = verus_exec_expr! {{
            let ghost observed = item;
            let value = match item {
                Some(item) => item,
                None => init(),
            };
            (value, Ghost(observed))
        }};
        proof_with! { |= _observed }
        result
    }

    /// Drops published items, or returns false without waiting if a consumer is active.
    #[verus_spec(cleared =>
        with -> observed: Ghost<SharedClear<T>>
        ensures
            observed@.queue == self.queue_id(),
            observed@.attempts.len() == 1,
            consumer_id(observed@.attempts[0].0) == self.queue_id(),
            observed@.attempts[0].1 == cleared,
            cleared ==> observed@.discarded == seq![observed@.attempts[0].0]
                && observed@.released == seq![observed@.attempts[0].0],
            !cleared ==> observed@.discarded.len() == 0 && observed@.released.len() == 0,
    )]
    pub fn clear(&self) -> bool {
        let (cleared, _observed) = clear_shared(&self.consumer);
        proof_with! { |= _observed }
        cleared
    }
}

#[verus_verify]
impl<T> SinglePool<Box<T>> {
    #[verus_spec(result =>
        with -> checked_out: Ghost<Option<Box<T>>>
        requires old(self).valid(),
        ensures final(self).valid(),
            match checked_out@ {
                Some(boxed) => result is Some && result.unwrap().boxed() == Some(boxed),
                None => result is None,
            },
    )]
    #[inline]
    pub(super) fn take_with_reset(&mut self, reset: Reset<T>) -> Option<Pooled<T>> {
        proof_decl! { let ghost _observed; }
        let item = {
            proof_with! { => Ghost(_observed) }
            self.take()
        };
        match item {
            Some(boxed) => {
                proof_decl! { let ghost original = boxed; }
                let guard = Pooled::with_reset(boxed, self.recycler(), reset);
                proof_with! { |= Ghost(Some(original)) }
                Some(guard)
            }
            None => {
                proof_with! { |= Ghost(None) }
                None
            }
        }
    }

    #[verus_spec(guard =>
        with -> checked_out: Ghost<Option<Box<T>>>
        requires old(self).valid(), call_requires(init, ()),
        ensures final(self).valid(), guard.boxed() is Some,
            match checked_out@ {
                Some(boxed) => guard.boxed() == Some(boxed),
                None => call_ensures(init, (), *guard.boxed().unwrap()),
            },
    )]
    #[inline]
    pub(super) fn get_or_create_with_reset(
        &mut self,
        init: impl FnOnce() -> T,
        reset: Reset<T>,
    ) -> Pooled<T> {
        proof_decl! { let ghost _observed; }
        let item = {
            proof_with! { => Ghost(_observed) }
            self.take()
        };
        proof_decl! { let ghost selected = item; }
        let boxed = match item {
            Some(boxed) => boxed,
            None => Box::new(init()),
        };
        let guard = Pooled::with_reset(boxed, self.recycler(), reset);
        proof_with! { |= Ghost(selected) }
        guard
    }
}

#[verus_verify]
impl<T> SharedPool<Box<T>> {
    #[verus_spec(result =>
        with -> checked_out: Ghost<Option<Box<T>>>

        ensures
            match checked_out@ {
                Some(boxed) => result is Some && result.unwrap().boxed() == Some(boxed),
                None => result is None,
            },
    )]
    #[inline]
    pub(super) fn take_with_reset(&self, reset: Reset<T>) -> Option<Pooled<T>> {
        proof_decl! { let ghost _observed; }
        let item = {
            proof_with! { => Ghost(_observed) }
            self.take()
        };
        match item {
            Some(boxed) => {
                proof_decl! { let ghost original = boxed; }
                let guard = Pooled::with_reset(boxed, self.recycler(), reset);
                proof_with! { |= Ghost(Some(original)) }
                Some(guard)
            }
            None => {
                proof_with! { |= Ghost(None) }
                None
            }
        }
    }

    #[verus_spec(guard =>
        with -> checked_out: Ghost<Option<Box<T>>>
        requires call_requires(init, ()),
        ensures  guard.boxed() is Some,
            match checked_out@ {
                Some(boxed) => guard.boxed() == Some(boxed),
                None => call_ensures(init, (), *guard.boxed().unwrap()),
            },
    )]
    #[inline]
    pub(super) fn get_or_create_with_reset(
        &self,
        init: impl FnOnce() -> T,
        reset: Reset<T>,
    ) -> Pooled<T> {
        proof_decl! { let ghost _observed; }
        let item = {
            proof_with! { => Ghost(_observed) }
            self.take()
        };
        proof_decl! { let ghost selected = item; }
        let boxed = match item {
            Some(boxed) => boxed,
            None => Box::new(init()),
        };
        let guard = Pooled::with_reset(boxed, self.recycler(), reset);
        proof_with! { |= Ghost(selected) }
        guard
    }
}
