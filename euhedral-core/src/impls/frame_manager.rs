use super::FrameFactory;
use crate::frames::{Frame, TypedFrame};
use euhedral_data_structures::pool::{MAX_CAPACITY, PoolCapacityError};
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use std::fmt;
use std::sync::{Arc, Weak};

/// The default number of frames a [`FrameManager`] holds for reuse.
pub const DEFAULT_CAPACITY: usize = 8_192;

/// The largest batch a [`FrameManager`] moves out of its recycle queue at once.
const MAX_BATCH: usize = 256;

/// A pool of reusable frames of type `F`, refilled with data of type `D`.
///
/// Frames come back through [`Recycler`] handles, from any thread, into a bounded MPSC queue. The
/// manager itself is the queue's single consumer: checking frames out takes `&mut self`, so only its
/// owner can do it. When the pool is empty, [`get_or_create`](Self::get_or_create) asks the
/// [`FrameFactory`] for a new frame; when the queue is full, a returned frame is dropped.
///
/// Frames only hold a weak reference to the pool, so frames still in the queue never keep it alive,
/// and frames returned after the manager is dropped are simply dropped.
pub struct FrameManager<D, F> {
    consumer: Consumer<TypedFrame<F>, Single>,
    producer: Arc<Producer<TypedFrame<F>, Multi>>,
    buffer: Vec<TypedFrame<F>>,
    batch: usize,
    capacity: usize,
    factory: Option<FrameFactory<D, F>>,
    total_recycled: u64,
}

impl<D, F: Frame> FrameManager<D, F> {
    /// A pool holding up to [`DEFAULT_CAPACITY`] returned frames.
    pub fn new() -> Self {
        Self::with_capacity(DEFAULT_CAPACITY)
            .expect("DEFAULT_CAPACITY is within the frame pool capacity range")
    }

    /// A pool holding up to `capacity` returned frames, rounded up to a power of two.
    ///
    /// # Errors
    ///
    /// Returns [`PoolCapacityError`] if `capacity` is zero, or if its power-of-two rounding is above
    /// [`MAX_CAPACITY`]. Nothing is allocated on error.
    pub fn with_capacity(capacity: usize) -> Result<Self, PoolCapacityError> {
        let capacity = rounded_capacity(capacity)?;
        let (_, queue_producer, queue_consumer) = MpscQueue::bounded_with_handles(capacity);
        let batch = capacity.min(MAX_BATCH);
        Ok(Self {
            consumer: queue_consumer,
            producer: Arc::new(queue_producer),
            buffer: Vec::with_capacity(batch),
            batch,
            capacity,
            factory: None,
            total_recycled: 0,
        })
    }

    /// How many returned frames the recycle queue holds before it starts dropping them.
    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// Frames moved from the recycle queue into the checkout buffer so far.
    pub fn total_recycled(&self) -> u64 {
        self.total_recycled
    }

    /// Returned frames waiting in the recycle queue.
    pub fn recycle_queue_size(&self) -> u64 {
        self.consumer.size_long()
    }

    /// Returned frames already moved into the checkout buffer.
    pub fn buffered(&self) -> usize {
        self.buffer.len()
    }

    /// A handle that returns frames to this pool, for the frames themselves to hold.
    pub fn recycler(&self) -> Recycler<F> {
        Recycler {
            producer: Arc::downgrade(&self.producer),
        }
    }

    /// Returns `frame` to the pool. False, dropping the frame, when the recycle queue is full.
    pub fn recycle(&self, frame: TypedFrame<F>) -> bool {
        self.producer.offer(frame).is_ok()
    }

    pub fn factory(&self) -> Option<&FrameFactory<D, F>> {
        self.factory.as_ref()
    }

    /// Installs the factory [`get_or_create`](Self::get_or_create) uses. A pool takes one factory
    /// for life: if it already has one, `factory` is handed back.
    pub fn set_factory(&mut self, factory: FrameFactory<D, F>) -> Result<(), FrameFactory<D, F>> {
        if self.factory.is_some() {
            return Err(factory);
        }
        self.factory = Some(factory);
        Ok(())
    }

    /// A returned frame, if there is one.
    pub fn get(&mut self) -> Option<TypedFrame<F>> {
        if self.buffer.is_empty() {
            let buffer = &mut self.buffer;
            let drained = self
                .consumer
                .drain(|frame| buffer.push(frame), self.batch as u64);
            self.total_recycled += drained;
        }
        self.buffer.pop()
    }

    /// Discards up to `max` returned frames, buffered ones first, and reports how many it dropped.
    pub fn dump(&mut self, max: u64) -> u64 {
        let from_buffer = (self.buffer.len() as u64).min(max);
        self.buffer
            .truncate(self.buffer.len() - from_buffer as usize);
        let mut total = from_buffer;
        while total < max {
            let drained = self.consumer.drain(drop, max - total);
            if drained == 0 {
                break;
            }
            total += drained;
        }
        total
    }

    /// Discards every returned frame. The pool stays usable.
    pub fn close(&mut self) {
        self.buffer.clear();
        self.consumer.clear();
    }

    /// An empty pool with the same capacity and no factory.
    pub fn copy_empty(&self) -> Self {
        Self::with_capacity(self.capacity)
            .expect("an existing pool's capacity is within the frame pool capacity range")
    }

    /// A returned frame refilled with `data`, or a new frame made from it.
    ///
    /// # Panics
    ///
    /// Panics if no factory has been [set](Self::set_factory).
    pub fn get_or_create(&mut self, data: D) -> TypedFrame<F> {
        let recycled = self.get();
        let factory = self
            .factory
            .as_mut()
            .expect("FrameManager::get_or_create needs a FrameFactory");
        match recycled {
            Some(mut frame) => {
                factory.replace(data, &mut frame);
                frame
            }
            None => factory.create(data),
        }
    }
}

/// Rounds `requested` up to a power of two, refusing zero and anything above [`MAX_CAPACITY`].
#[inline]
fn rounded_capacity(requested: usize) -> Result<usize, PoolCapacityError> {
    if requested == 0 {
        return Err(PoolCapacityError { requested });
    }
    match requested.checked_next_power_of_two() {
        Some(capacity) if capacity <= MAX_CAPACITY => Ok(capacity),
        _ => Err(PoolCapacityError { requested }),
    }
}

impl<D, F: Frame> Default for FrameManager<D, F> {
    fn default() -> Self {
        Self::new()
    }
}

impl<D, F: Frame> fmt::Debug for FrameManager<D, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FrameManager")
            .field("capacity", &self.capacity)
            .field("buffered", &self.buffer.len())
            .field("queued", &self.consumer.size_long())
            .field("total_recycled", &self.total_recycled)
            .field("factory", &self.factory)
            .finish()
    }
}

/// Returns frames to a [`FrameManager`] from any thread.
///
/// A frame that belongs to a pool keeps its recycler and returns itself with
/// [`recycle_owned`](Self::recycle_owned).
pub struct Recycler<F> {
    producer: Weak<Producer<TypedFrame<F>, Multi>>,
}

impl<F: Frame> Recycler<F> {
    /// Returns `frame` to the pool. False, dropping the frame, when the queue is full or the pool is
    /// gone.
    pub fn recycle(&self, frame: TypedFrame<F>) -> bool {
        match self.producer.upgrade() {
            Some(producer) => producer.offer(frame).is_ok(),
            None => false,
        }
    }

    /// Returns `frame` to the pool named by the recycler `recycler` finds inside it, if any.
    ///
    /// ```
    /// # use euhedral_core::frames::{Frame, FrameHeader, TypedFrame};
    /// # use euhedral_core::generics::AbstractExecutor;
    /// # use euhedral_core::impls::{DefaultExecutor, FrameManager, Recycler};
    /// struct Pooled {
    ///     recycler: Option<Recycler<Pooled>>,
    /// }
    ///
    /// impl Frame for Pooled {
    ///     fn recycle(frame: TypedFrame<Self>) {
    ///         Recycler::recycle_owned(frame, |frame| frame.recycler.as_ref());
    ///     }
    /// }
    ///
    /// let mut manager = FrameManager::<(), Pooled>::new();
    /// let frame = TypedFrame::new(FrameHeader::new(1), Pooled { recycler: Some(manager.recycler()) });
    /// DefaultExecutor::new().run(frame.into_box());
    /// assert!(manager.get().is_some());
    /// ```
    pub fn recycle_owned(
        frame: TypedFrame<F>,
        recycler: impl FnOnce(&F) -> Option<&Recycler<F>>,
    ) -> bool {
        let Some(producer) = recycler(&frame).and_then(|recycler| recycler.producer.upgrade())
        else {
            return false;
        };
        producer.offer(frame).is_ok()
    }

    /// Whether this and `other` return frames to the same pool.
    pub fn same_pool(&self, other: &Self) -> bool {
        Weak::ptr_eq(&self.producer, &other.producer)
    }

    /// Whether this returns frames to `manager`.
    pub fn belongs_to<D>(&self, manager: &FrameManager<D, F>) -> bool {
        std::ptr::eq(self.producer.as_ptr(), Arc::as_ptr(&manager.producer))
    }
}

impl<F: Frame> Clone for Recycler<F> {
    fn clone(&self) -> Self {
        Self {
            producer: Weak::clone(&self.producer),
        }
    }
}

impl<F: Frame> fmt::Debug for Recycler<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Recycler")
            .field("live", &(self.producer.strong_count() > 0))
            .finish()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/impls/frame_manager.rs"]
mod tests;
