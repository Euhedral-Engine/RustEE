//! Queue variants and their producer and consumer handles.
//!
//! A [`Queue`] enforces single-role exclusion by issuing at most one live handle for that role.
//! Producing or consuming items through that handle requires `&mut self`. Multi-role handles can be
//! cloned.

use super::chunk::{PointerSlot, SlotStorage, TaggedSlot};
use super::core::Core;
use std::collections::VecDeque;

mod construction;
pub(super) mod consumer_claims;
mod mpmc;
pub(super) mod role_types;
mod spsc;

pub use role_types::{Consumer, Multi, Producer, Queue, Role, Single};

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

impl<T, P: Role, C: Role, S: SlotStorage<T>> Queue<T, P, C, S> {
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
