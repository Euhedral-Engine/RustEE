//! Queues split into independent partitions behind one handle pair (`Partitioned*Queue` upstream).
//!
//! Producers pick a partition; consumers visit them in order. There is no ordering between partitions.

use super::chunk::{PointerSlot, SlotStorage, TaggedSlot};
use super::queue::{Consumer, Multi, Producer, Queue, Role, Single};
pub use drains::PartitionedConsumer;
pub use layout::PartitionedQueue;
pub use producers::PartitionedProducer;

mod drains;
mod layout;
mod producers;
mod targeted;
mod trusted;

/// Single producer, single consumer.
pub type PartitionedSpscQueue<T> = PartitionedQueue<T, Single, Single, TaggedSlot<T>>;
/// Multiple producers, single consumer.
pub type PartitionedMpscQueue<T> = PartitionedQueue<T, Multi, Single, TaggedSlot<T>>;
/// Single producer, multiple consumers.
pub type PartitionedSpmcQueue<T> = PartitionedQueue<T, Single, Multi, TaggedSlot<T>>;
/// Multiple producers, multiple consumers.
pub type PartitionedMpmcQueue<T> = PartitionedQueue<T, Multi, Multi, TaggedSlot<T>>;

/// Single producer, single consumer backed by single-word [`PointerSlot`]s.
pub type PartitionedPointerSpscQueue<T> = PartitionedQueue<T, Single, Single, PointerSlot<T>>;
/// Multiple producers, single consumer backed by single-word [`PointerSlot`]s.
pub type PartitionedPointerMpscQueue<T> = PartitionedQueue<T, Multi, Single, PointerSlot<T>>;
/// Single producer, multiple consumers backed by single-word [`PointerSlot`]s.
pub type PartitionedPointerSpmcQueue<T> = PartitionedQueue<T, Single, Multi, PointerSlot<T>>;
/// Multiple producers, multiple consumers backed by single-word [`PointerSlot`]s.
pub type PartitionedPointerMpmcQueue<T> = PartitionedQueue<T, Multi, Multi, PointerSlot<T>>;

impl<T, P: Role, C: Role, S: SlotStorage<T>> PartitionedQueue<T, P, C, S> {
    /// Visits every partition in its configured order.
    #[inline]
    pub fn iter_partitions(
        &self,
    ) -> impl ExactSizeIterator<Item = &Queue<T, P, C, S>> + DoubleEndedIterator {
        self.configured_iter()
    }

    /// A producer for every partition. For a [`Single`] producer this takes every partition's role.
    pub fn producer(&self) -> PartitionedProducer<T, P, S> {
        PartitionedProducer {
            producers: self.queues.iter().map(Queue::producer).collect(),
        }
    }

    /// A consumer for every partition. For a [`Single`] consumer this takes every partition's role.
    pub fn consumer(&self) -> PartitionedConsumer<T, C, S> {
        PartitionedConsumer {
            consumers: self.queues.iter().map(Queue::consumer).collect(),
        }
    }

    /// Retired chunks each partition may keep.
    pub fn max_pooled_chunks(&self) -> usize {
        self.queues[0].max_pooled_chunks()
    }

    /// Reserved slots over every partition.
    pub fn size_long(&self) -> u64 {
        self.queues
            .iter()
            .fold(0, |total, queue| total.saturating_add(queue.size_long()))
    }

    pub fn is_empty(&self) -> bool {
        self.queues.iter().all(Queue::is_empty)
    }
}

impl<T, S: SlotStorage<T>> Clone for PartitionedProducer<T, Multi, S> {
    fn clone(&self) -> Self {
        Self {
            producers: self.producers.clone(),
        }
    }
}

macro_rules! partitioned_consumer {
    ($role:ty, $recv:ty) => {
        impl<T, S: SlotStorage<T>> PartitionedConsumer<T, $role, S> {
            /// Hands up to `limit` elements to `consume`, partition by partition, and returns how many.
            #[inline]
            pub fn drain(self: $recv, consume: impl FnMut(T), limit: u64) -> u64 {
                self.drain_while(consume, |_| false, limit)
            }

            /// [`drain`](Self::drain) without a limit.
            #[inline]
            pub fn drain_all(self: $recv, consume: impl FnMut(T)) -> u64 {
                self.drain(consume, u64::MAX)
            }
        }
    };
}

partitioned_consumer!(Single, &mut Self);
partitioned_consumer!(Multi, &Self);

impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Single, S> {
    /// Removes every published element of every partition.
    pub fn clear(&mut self) {
        for consumer in &mut self.consumers {
            consumer.clear();
        }
    }

    /// Clears a partition, returning false if its index is out of bounds.
    pub fn clear_partition(&mut self, partition: usize) -> bool {
        let Some(consumer) = self.consumers.get_mut(partition) else {
            return false;
        };
        consumer.clear();
        true
    }

    /// The oldest published element of one partition, left in place.
    #[inline]
    pub fn peek_partition(&mut self, partition: usize) -> Option<&T> {
        self.consumers.get_mut(partition)?.peek()
    }

    /// The oldest published element of the first partition that has one, left in place.
    #[inline]
    pub fn peek(&mut self) -> Option<&T> {
        let index =
            (0..self.consumers.len()).find(|&index| self.consumers[index].peek().is_some())?;
        self.consumers[index].peek()
    }
}

impl<T, S: SlotStorage<T>> PartitionedConsumer<T, Multi, S> {
    /// Clears every partition, or returns false without draining if any consumer is active.
    pub fn clear(&self) -> bool {
        Consumer::clear_all(&self.consumers)
    }

    /// Clears a partition, or returns false if its index is invalid or its consumer is active.
    pub fn clear_partition(&self, partition: usize) -> bool {
        self.consumers
            .get(partition)
            .is_some_and(Consumer::<T, Multi, S>::clear)
    }

    /// Runs `look` on the oldest published element of one partition.
    #[inline]
    pub fn peek_partition_with<R>(
        &self,
        partition: usize,
        look: impl FnOnce(&T) -> R,
    ) -> Option<R> {
        self.consumers.get(partition)?.peek_with(look)
    }

    /// Runs `look` on the oldest published element of the first partition that has one.
    #[inline]
    pub fn peek_with<R>(&self, look: impl FnOnce(&T) -> R) -> Option<R> {
        // `look` runs at most once: only a partition that has an element calls it.
        let mut look = Some(look);
        for consumer in &self.consumers {
            let found = consumer.peek_with(|item| look.take().expect("look is called once")(item));
            if found.is_some() {
                return found;
            }
        }
        None
    }
}

impl<T, S: SlotStorage<T>> Clone for PartitionedConsumer<T, Multi, S> {
    fn clone(&self) -> Self {
        Self {
            consumers: self.consumers.clone(),
        }
    }
}
