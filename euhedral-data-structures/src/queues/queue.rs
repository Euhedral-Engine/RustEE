//! Queue variants and their producer and consumer handles.
//!
//! A [`Queue`] enforces single-role exclusion by issuing at most one live handle for that role.
//! Producing or consuming items through that handle requires `&mut self`. Multi-role handles can be
//! cloned.

use super::chunk::{PointerSlot, SlotStorage, TaggedSlot};
use super::core::Core;
use std::collections::VecDeque;
use std::marker::PhantomData;
use std::sync::Arc;

pub(super) mod consumer_claims;
mod role_drop;

pub(super) mod sealed {
    pub trait Sealed {}
}

/// Whether a queue side is used by one thread or many.
pub trait Role: sealed::Sealed {
    const MULTI: bool;
}

/// At most one handle exists at a time and its operations take `&mut self`.
pub struct Single;
/// Handles are cloneable and may be used from many threads at once.
pub struct Multi;

impl sealed::Sealed for Single {}
impl sealed::Sealed for Multi {}
impl Role for Single {
    const MULTI: bool = false;
}
impl Role for Multi {
    const MULTI: bool = true;
}

/// Somewhere a [`Consumer`] can move elements to: a queue's producer, or a collection.
pub trait Sink<T> {
    /// Takes `item`, or hands it back if the sink is full.
    fn push(&mut self, item: T) -> Result<(), T>;
}

impl<T> Sink<T> for Vec<T> {
    #[inline]
    fn push(&mut self, item: T) -> Result<(), T> {
        Vec::push(self, item);
        Ok(())
    }
}

impl<T> Sink<T> for VecDeque<T> {
    #[inline]
    fn push(&mut self, item: T) -> Result<(), T> {
        self.push_back(item);
        Ok(())
    }
}

impl<T, S: SlotStorage<T>> Sink<T> for Producer<T, Single, S> {
    #[inline]
    fn push(&mut self, item: T) -> Result<(), T> {
        self.offer(item)
    }
}

impl<T, S: SlotStorage<T>> Sink<T> for Producer<T, Multi, S> {
    #[inline]
    fn push(&mut self, item: T) -> Result<(), T> {
        self.offer(item)
    }
}

/// Single producer, single consumer.
pub type SpscQueue<T> = Queue<T, Single, Single, TaggedSlot<T>>;
/// Multiple producers, single consumer.
pub type MpscQueue<T> = Queue<T, Multi, Single, TaggedSlot<T>>;
/// Single producer, multiple consumers.
pub type SpmcQueue<T> = Queue<T, Single, Multi, TaggedSlot<T>>;
/// Multiple producers, multiple consumers.
pub type MpmcQueue<T> = Queue<T, Multi, Multi, TaggedSlot<T>>;

/// Single producer, single consumer backed by single-word [`PointerSlot`]s.
pub type PointerSpscQueue<T> = Queue<T, Single, Single, PointerSlot<T>>;
/// Multiple producers, single consumer backed by single-word [`PointerSlot`]s.
pub type PointerMpscQueue<T> = Queue<T, Multi, Single, PointerSlot<T>>;
/// Single producer, multiple consumers backed by single-word [`PointerSlot`]s.
pub type PointerSpmcQueue<T> = Queue<T, Single, Multi, PointerSlot<T>>;
/// Multiple producers, multiple consumers backed by single-word [`PointerSlot`]s.
pub type PointerMpmcQueue<T> = Queue<T, Multi, Multi, PointerSlot<T>>;

/// An unbounded or bounded FIFO queue, generic over its producer and consumer roles and slot
/// storage.
/// When its last handle drops, cleanup contains individual item destructor panics and continues
/// across the remaining items and chunks.
///
/// Multi-producer reservation and resize proofs require less than one full counter cycle between each
/// tail or epoch write actually observed and a dependent compare-and-exchange. A full cycle spans
/// `2^63` item positions. The condition applies per observation regardless of elapsed time, throughput,
/// or total queue lifetime. At a successful epoch renewal, the logical epoch must be at or ahead
/// of the observed head by strictly less than one full cycle. That distance includes any head
/// progress the producer has yet to observe.
///
/// For a bounded full check, the observed head must be less than `2^63 - capacity` item positions
/// ahead of the observed tail.
///
/// Unbounded queues have no configured item cap. The counter conditions have no runtime
/// enforcement. Safe-API behavior outside them remains unresolved.
///
/// The queue's tail, head, epoch, configuration and consumer lock each live alone in a 128-byte block,
/// in the order and with the isolation upstream gets from its `TailPad`/`MidPad` chain; see
/// the private `Core` in `queues/core.rs` for the layout.
pub struct Queue<T, P: Role, C: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    core: Arc<Core<T, S>>,
    roles: PhantomData<(P, C)>,
}

impl<T, P: Role, C: Role, S: SlotStorage<T>> Queue<T, P, C, S> {
    /// An unbounded queue whose chunks hold `chunk_size` slots, rounded up to a power of two.
    pub fn new(chunk_size: usize) -> Self {
        Self::with_pool(chunk_size, 0)
    }

    /// Like [`new`](Self::new), keeping up to `max_pooled_chunks` retired chunks for reuse.
    pub fn with_pool(chunk_size: usize, max_pooled_chunks: usize) -> Self {
        Self::from_core(Core::new(chunk_size, max_pooled_chunks, false, false))
    }

    /// A queue that holds exactly `capacity` elements: `offer` fails when it is full.
    ///
    /// # Panics
    ///
    /// Panics if `capacity` is zero.
    pub fn bounded(capacity: usize) -> Self {
        Self::from_core(Core::bounded(capacity, false, false))
    }

    fn from_core(core: Core<T, S>) -> Self {
        Self {
            core: Arc::new(core),
            roles: PhantomData,
        }
    }

    /// Creates an unbounded queue and its initial producer and consumer.
    ///
    /// # Panics
    ///
    /// Panics if the chunk's slot allocation exceeds `isize::MAX` bytes.
    pub fn new_with_handles(chunk_size: usize) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        Self::with_pool_and_handles(chunk_size, 0)
    }

    /// Creates an unbounded queue with chunk reuse and its initial handles.
    ///
    /// # Panics
    ///
    /// Panics if rounding `max_pooled_chunks` up to a power of two would overflow, such as with
    /// `usize::MAX`, or if the chunk or pool storage exceeds `isize::MAX` bytes.
    pub fn with_pool_and_handles(
        chunk_size: usize,
        max_pooled_chunks: usize,
    ) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        Self::from_core_with_handles(Core::new(
            chunk_size,
            max_pooled_chunks,
            !P::MULTI,
            !C::MULTI,
        ))
    }

    /// Creates a bounded queue and its initial handles.
    ///
    /// # Panics
    ///
    /// Panics unless `1 <= capacity < MAX_SIZE` (`1 << 30`), or if the chunk's slot allocation
    /// exceeds `isize::MAX` bytes.
    pub fn bounded_with_handles(capacity: usize) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        Self::from_core_with_handles(Core::bounded(capacity, !P::MULTI, !C::MULTI))
    }

    fn from_core_with_handles(core: Core<T, S>) -> (Self, Producer<T, P, S>, Consumer<T, C, S>) {
        let queue = Self::from_core(core);
        let producer = queue.producer_handle();
        let consumer = queue.consumer_handle();
        (queue, producer, consumer)
    }

    fn producer_handle(&self) -> Producer<T, P, S> {
        Producer {
            core: Arc::clone(&self.core),
            role: PhantomData,
        }
    }

    fn consumer_handle(&self) -> Consumer<T, C, S> {
        Consumer {
            core: Arc::clone(&self.core),
            role: PhantomData,
        }
    }

    pub(super) fn try_issue_producer(&self) -> Option<Producer<T, P, S>> {
        if !P::MULTI && !self.core.shared.roles.producer().try_take() {
            return None;
        }
        Some(self.producer_handle())
    }

    pub(super) fn try_issue_consumer(&self) -> Option<Consumer<T, C, S>> {
        if !C::MULTI && !self.core.shared.roles.consumer().try_take() {
            return None;
        }
        Some(self.consumer_handle())
    }

    /// Returns the element count at rest for bounded queues and for unbounded queues with
    /// `2 * backlog < 2^64 - W`, where `W` is twice the rounded chunk size minus two.
    /// During additions or removals the count is an estimate.
    /// A single producer can publish items before updating the tail. Multiple producers can
    /// advance the tail before publishing items.
    /// During a drain or transfer, completed progress becomes visible as the consumer crosses
    /// chunk boundaries and when the batch ends.
    #[inline]
    pub fn size_long(&self) -> u64 {
        self.core.size_long()
    }

    /// Reports whether the observed size is zero.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.size_long() == 0
    }

    /// `u64::MAX` for an unbounded queue.
    #[inline]
    pub fn capacity(&self) -> u64 {
        self.core.capacity()
    }

    pub fn max_pooled_chunks(&self) -> usize {
        self.core.max_pooled_chunks()
    }

    /// Retired chunks idle in the pool at rest, or a bounded estimate during concurrent reuse.
    pub fn pooled_chunks(&self) -> usize {
        self.core.pooled_chunks()
    }

    /// Chunks allocated fresh over the queue's lifetime, not counting the first or reused ones.
    pub fn chunks_allocated(&self) -> usize {
        self.core.chunks_allocated()
    }
}

impl<T, C: Role, S: SlotStorage<T>> Queue<T, Single, C, S> {
    /// Takes the single producer if no live handle owns it.
    pub fn try_producer(&self) -> Option<Producer<T, Single, S>> {
        self.try_issue_producer()
    }
}

impl<T, C: Role, S: SlotStorage<T>> Queue<T, Multi, C, S> {
    /// Creates a producer handle.
    pub fn producer(&self) -> Producer<T, Multi, S> {
        self.producer_handle()
    }
}

impl<T, P: Role, S: SlotStorage<T>> Queue<T, P, Single, S> {
    /// Takes the single consumer if no live handle owns it.
    pub fn try_consumer(&self) -> Option<Consumer<T, Single, S>> {
        self.try_issue_consumer()
    }
}

impl<T, P: Role, S: SlotStorage<T>> Queue<T, P, Multi, S> {
    /// Creates a consumer handle.
    pub fn consumer(&self) -> Consumer<T, Multi, S> {
        self.consumer_handle()
    }

    /// Caps how many elements one consumer takes per lock hold. A `drain` above the cap releases the
    /// lock between batches so other consumers can interleave.
    ///
    /// # Panics
    ///
    /// Panics if `batch` is zero, or if a producer or consumer handle has already been created.
    pub fn with_max_consume_batch(mut self, batch: u64) -> Self {
        assert!(batch > 0, "max consume batch must be positive");
        Arc::get_mut(&mut self.core)
            .expect("configure the queue before creating its handles")
            .set_max_consume_batch(batch);
        self
    }

    pub fn max_consume_batch(&self) -> u64 {
        self.core.max_consume_batch()
    }
}

/// The producing side of a [`Queue`].
pub struct Producer<T, P: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    core: Arc<Core<T, S>>,
    role: PhantomData<P>,
}

impl<T, P: Role, S: SlotStorage<T>> Producer<T, P, S> {
    /// The queue's [size estimate and idle-size bounds](Queue::size_long).
    #[inline]
    pub fn size_long(&self) -> u64 {
        self.core.size_long()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.size_long() == 0
    }

    #[inline]
    pub fn capacity(&self) -> u64 {
        self.core.capacity()
    }
}

impl<T, S: SlotStorage<T>> Producer<T, Single, S> {
    /// Appends `item`, or returns it if a bounded queue is full.
    #[inline]
    pub fn offer(&mut self, item: T) -> Result<(), T> {
        // SAFETY: this is the only live single-producer handle, and `&mut self` excludes concurrent use.
        unsafe { self.core.sp_offer(item) }
    }

    /// Moves items from the front of `items` into the queue and returns how many it took. Items it
    /// could not take (a bounded queue filled up) stay in `items`, in order.
    #[inline]
    pub fn fill(&mut self, items: &mut Vec<T>) -> usize {
        // SAFETY: as for `offer`.
        unsafe { self.core.sp_fill(items) }
    }
}

impl<T, S: SlotStorage<T>> Clone for Producer<T, Multi, S> {
    fn clone(&self) -> Self {
        Self {
            core: Arc::clone(&self.core),
            role: PhantomData,
        }
    }
}

impl<T, S: SlotStorage<T>> Producer<T, Multi, S> {
    /// Appends `item`, or returns it if a bounded queue is full.
    #[inline]
    pub fn offer(&self, item: T) -> Result<(), T> {
        // SAFETY: a queue with multiple producers never uses the single-producer methods.
        unsafe { self.core.mp_offer(item) }
    }

    /// Moves items from the front of `items` into the queue and returns how many it took. Items it
    /// could not take (a bounded queue filled up) stay in `items`, in order.
    #[inline]
    pub fn fill(&self, items: &mut Vec<T>) -> usize {
        // SAFETY: as for `offer`.
        unsafe { self.core.mp_fill(items) }
    }
}

/// The consuming side of a [`Queue`].
pub struct Consumer<T, C: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    core: Arc<Core<T, S>>,
    role: PhantomData<C>,
}

impl<T, C: Role, S: SlotStorage<T>> Consumer<T, C, S> {
    /// The queue's [size estimate and idle-size bounds](Queue::size_long).
    #[inline]
    pub fn size_long(&self) -> u64 {
        self.core.size_long()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.size_long() == 0
    }

    #[inline]
    pub fn capacity(&self) -> u64 {
        self.core.capacity()
    }
}

impl<T, S: SlotStorage<T>> Consumer<T, Single, S> {
    /// Removes and returns the first item if it has been published.
    #[inline]
    pub fn poll(&mut self) -> Option<T> {
        // SAFETY: this is the only live single-consumer handle, and `&mut self` excludes concurrent use.
        unsafe { self.core.sc_poll() }
    }

    /// Borrows the first item if it has been published. The borrow ends before the next poll or drain.
    #[inline]
    pub fn peek(&mut self) -> Option<&T> {
        // SAFETY: as for `poll`; the returned borrow keeps `&mut self` alive, so nothing can consume it.
        unsafe { self.core.sc_peek() }
    }

    /// Hands up to `limit` elements to `consume` in FIFO order and returns how many.
    /// Stops at the first unavailable item.
    #[inline]
    pub fn drain(&mut self, mut consume: impl FnMut(T), limit: u64) -> u64 {
        // SAFETY: as for `poll`.
        unsafe { self.core.sc_drain(&mut consume, &mut |_| false, limit) }
    }

    /// [`drain`](Self::drain) without a limit.
    #[inline]
    pub fn drain_all(&mut self, consume: impl FnMut(T)) -> u64 {
        self.drain(consume, u64::MAX)
    }

    /// Like [`drain`](Self::drain), but stops before the first element for which `stop` returns true,
    /// leaving it queued.
    #[inline]
    pub fn drain_while(
        &mut self,
        mut consume: impl FnMut(T),
        mut stop: impl FnMut(&T) -> bool,
        limit: u64,
    ) -> u64 {
        // SAFETY: as for `poll`.
        unsafe { self.core.sc_drain(&mut consume, &mut stop, limit) }
    }

    /// Removes items in FIFO order until a drain makes no progress.
    /// An unpublished front item can leave later items queued.
    pub fn clear(&mut self) {
        while self.drain_all(drop) > 0 {}
    }

    /// Moves up to `limit` elements in FIFO order into `sink` and returns how many moved.
    /// Stops at an unavailable front item or a sink refusal. A refused item stays at the front.
    #[inline]
    pub fn drain_to(&mut self, sink: &mut impl Sink<T>, limit: u64) -> u64 {
        self.drain_to_inspect(sink, |_| {}, limit)
    }

    /// Like [`drain_to`](Self::drain_to), calling `inspect` on each element just before it is pushed.
    /// An element the sink rejects has been inspected already and is inspected again on the next call.
    #[inline]
    pub fn drain_to_inspect(
        &mut self,
        sink: &mut impl Sink<T>,
        mut inspect: impl FnMut(&T),
        limit: u64,
    ) -> u64 {
        // SAFETY: as for `poll`.
        unsafe { self.core.sc_transfer(sink, &mut inspect, limit) }
    }
}

/// A single consumer's sampled item budget for one visit.
/// The visit stops when the budget is spent or its next item is unavailable.
/// Plain state: the holder of the consumer owns it.
pub struct QueuedBatch {
    left: u64,
}

impl QueuedBatch {
    /// Samples the consumer's size estimate as the budget for this visit.
    pub fn of<T, S: SlotStorage<T>>(consumer: &Consumer<T, Single, S>) -> Self {
        Self {
            left: consumer.size_long(),
        }
    }

    /// Takes the next item within the budget. An unavailable front item spends the rest of the batch.
    pub fn next<T, S: SlotStorage<T>>(
        &mut self,
        consumer: &mut Consumer<T, Single, S>,
    ) -> Option<T> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        let item = consumer.poll();
        if item.is_none() {
            self.left = 0;
        }
        item
    }
}

impl<T, S: SlotStorage<T>> Clone for Consumer<T, Multi, S> {
    fn clone(&self) -> Self {
        Self {
            core: Arc::clone(&self.core),
            role: PhantomData,
        }
    }
}

impl<T, S: SlotStorage<T>> Consumer<T, Multi, S> {
    /// Removes and returns the first item if it has been published.
    /// Returns `None` if the front item is unavailable or another consumer is active.
    #[inline]
    pub fn poll(&self) -> Option<T> {
        let _lock = self.core.try_lock_consumers()?;
        // SAFETY: the lock makes this thread the only consumer until `_lock` drops.
        unsafe { self.core.sc_poll() }
    }

    /// Runs `look` on the first item if it has been published, leaving it queued.
    /// Returns `None` if the front item is unavailable or another consumer is active.
    #[inline]
    pub fn peek_with<R>(&self, look: impl FnOnce(&T) -> R) -> Option<R> {
        let _lock = self.core.try_lock_consumers()?;
        // SAFETY: as for `poll`; the borrow ends inside `look`, before the lock is released.
        unsafe { self.core.sc_peek() }.map(look)
    }

    /// Hands up to `limit` elements to `consume` in FIFO order and returns how many.
    /// Stops at the first unavailable item or when another consumer is active.
    #[inline]
    pub fn drain(&self, consume: impl FnMut(T), limit: u64) -> u64 {
        self.drain_while(consume, |_| false, limit)
    }

    /// [`drain`](Self::drain) without a limit.
    #[inline]
    pub fn drain_all(&self, consume: impl FnMut(T)) -> u64 {
        self.drain(consume, u64::MAX)
    }

    /// Like [`drain`](Self::drain), but stops before the first element for which `stop` returns true,
    /// leaving it queued.
    #[inline]
    pub fn drain_while(
        &self,
        mut consume: impl FnMut(T),
        mut stop: impl FnMut(&T) -> bool,
        limit: u64,
    ) -> u64 {
        let mut total = 0;
        while total < limit {
            let Some(_lock) = self.core.try_lock_consumers() else {
                break;
            };
            let batch = (limit - total).min(self.core.max_consume_batch());
            // SAFETY: as for `poll`.
            let drained = unsafe { self.core.sc_drain(&mut consume, &mut stop, batch) };
            total += drained;
            if drained < batch {
                break;
            }
        }
        total
    }
}
