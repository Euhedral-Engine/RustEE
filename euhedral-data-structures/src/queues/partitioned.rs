//! Queues split into independent partitions behind one handle pair (`Partitioned*Queue` upstream).
//!
//! Producers pick a partition; consumers visit them in order. There is no ordering between partitions.

use super::chunk::{PointerSlot, SlotStorage, TaggedSlot};
use super::partition_traversal::drain_partitions;
use super::queue::{Consumer, Multi, Producer, Queue, Role, Single};
use super::queue_utils::unsigned_multiply_high;
use crate::atomics::thread_random;
use drains::DrainContext;

mod drains;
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

/// An unbounded queue made of independent partitions.
///
/// Every partition is a separate [`Queue`] with its own allocation and its own padded state, so
/// partitions never share a cache line with each other.
pub struct PartitionedQueue<T, P: Role, C: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    queues: Vec<Queue<T, P, C, S>>,
}

impl<T, P: Role, C: Role, S: SlotStorage<T>> PartitionedQueue<T, P, C, S> {
    /// One partition whose chunks hold `chunk_size` slots, with no chunk pooling.
    pub fn new(chunk_size: usize) -> Self {
        Self::with_pool(1, chunk_size, 0)
    }

    /// `partitions` partitions, without chunk pooling.
    pub fn with_partitions(partitions: usize, chunk_size: usize) -> Self {
        Self::with_pool(partitions, chunk_size, 0)
    }

    /// `partitions` partitions, each keeping up to `max_pooled_chunks` retired chunks for reuse.
    ///
    /// # Panics
    ///
    /// Panics if `partitions` is zero.
    pub fn with_pool(partitions: usize, chunk_size: usize, max_pooled_chunks: usize) -> Self {
        assert!(partitions > 0, "partitions must be positive");
        Self {
            queues: (0..partitions)
                .map(|_| Queue::with_pool(chunk_size, max_pooled_chunks))
                .collect(),
        }
    }

    /// The queue behind one partition, or `None` if the index is out of bounds.
    #[inline]
    pub fn partition(&self, partition: usize) -> Option<&Queue<T, P, C, S>> {
        self.queues.get(partition)
    }

    /// Visits every partition in its configured order.
    #[inline]
    pub fn iter_partitions(
        &self,
    ) -> impl ExactSizeIterator<Item = &Queue<T, P, C, S>> + DoubleEndedIterator {
        self.queues.iter()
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

    #[inline]
    pub fn partitions(&self) -> usize {
        self.queues.len()
    }

    /// Always `u64::MAX`: partitions are unbounded.
    #[inline]
    pub fn capacity(&self) -> u64 {
        u64::MAX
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

    /// Reserved slots in one partition, or `None` if the index is out of bounds.
    pub fn size(&self, partition: usize) -> Option<u64> {
        self.partition(partition).map(Queue::size_long)
    }

    pub fn is_empty(&self) -> bool {
        self.queues.iter().all(Queue::is_empty)
    }

    /// Whether a partition is empty, or `None` if the index is out of bounds.
    pub fn is_empty_partition(&self, partition: usize) -> Option<bool> {
        self.partition(partition).map(Queue::is_empty)
    }
}

/// The producing side of a [`PartitionedQueue`].
pub struct PartitionedProducer<T, P: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    producers: Vec<Producer<T, P, S>>,
}

macro_rules! partitioned_producer {
    ($role:ty, $recv:ty, $get:ident) => {
        impl<T, S: SlotStorage<T>> PartitionedProducer<T, $role, S> {
            /// Appends `item` to the named partition or returns it unchanged if the index is invalid.
            #[inline]
            pub fn offer_to(self: $recv, partition: usize, item: T) -> Result<(), T> {
                let Some(producer) = self.producers.$get(partition) else {
                    return Err(item);
                };
                producer.offer(item)
            }

            /// Appends `item` to the partition `seed` maps to: the same seed always picks the same one.
            #[inline]
            pub fn offer_seeded(self: $recv, seed: u64, item: T) -> Result<(), T> {
                let partition = unsigned_multiply_high(seed, self.producers.len() as u64) as usize;
                self.producers[partition].offer(item)
            }

            /// Appends `item` to a randomly chosen partition.
            #[inline]
            pub fn offer(self: $recv, item: T) -> Result<(), T> {
                let seed = thread_random::next_u64();
                let partition = unsigned_multiply_high(seed, self.producers.len() as u64) as usize;
                self.producers[partition].offer(item)
            }
        }
    };
}

partitioned_producer!(Single, &mut Self, get_mut);
partitioned_producer!(Multi, &Self, get);

impl<T, S: SlotStorage<T>> Clone for PartitionedProducer<T, Multi, S> {
    fn clone(&self) -> Self {
        Self {
            producers: self.producers.clone(),
        }
    }
}

/// The consuming side of a [`PartitionedQueue`].
pub struct PartitionedConsumer<T, C: Role, S: SlotStorage<T> = TaggedSlot<T>> {
    consumers: Vec<Consumer<T, C, S>>,
}

macro_rules! partitioned_consumer {
    ($role:ty, $recv:ty, $get:ident, $slice:ident) => {
        impl<T, S: SlotStorage<T>> PartitionedConsumer<T, $role, S> {
            /// Removes the oldest published element, or returns `None` for an absent or empty partition.
            #[inline]
            pub fn poll_partition(self: $recv, partition: usize) -> Option<T> {
                self.consumers.$get(partition)?.poll()
            }

            /// Removes the oldest published element of the first partition that has one.
            #[inline]
            pub fn poll(self: $recv) -> Option<T> {
                for index in 0..self.consumers.len() {
                    if let Some(item) = self.consumers[index].poll() {
                        return Some(item);
                    }
                }
                None
            }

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

            /// Like [`Self::drain`], stopping before the first matching element of each partition.
            #[inline]
            pub fn drain_while(
                self: $recv,
                consume: impl FnMut(T),
                stop: impl FnMut(&T) -> bool,
                limit: u64,
            ) -> u64 {
                let partitions = self.consumers.len();
                let mut drain = DrainContext {
                    consumers: self.consumers.$slice(),
                    consume,
                    stop,
                };
                drain_partitions(&mut drain, partitions, 0, limit).0
            }

            /// Like [`Self::drain`], but starts at the wrapped index and visits each partition at most once.
            #[inline]
            pub fn drain_from(
                self: $recv,
                consume: impl FnMut(T),
                limit: u64,
                start_partition: usize,
            ) -> u64 {
                let partitions = self.consumers.len();
                let mut drain = DrainContext {
                    consumers: self.consumers.$slice(),
                    consume,
                    stop: |_: &T| false,
                };
                drain_partitions(&mut drain, partitions, start_partition, limit).0
            }

            /// Hands up to `limit` elements to `consume`, or returns `None` for an invalid partition.
            #[inline]
            pub fn drain_partition(
                self: $recv,
                partition: usize,
                consume: impl FnMut(T),
                limit: u64,
            ) -> Option<u64> {
                Some(self.consumers.$get(partition)?.drain(consume, limit))
            }

            /// [`drain_partition`](Self::drain_partition) with a stop condition.
            #[inline]
            pub fn drain_partition_while(
                self: $recv,
                partition: usize,
                consume: impl FnMut(T),
                stop: impl FnMut(&T) -> bool,
                limit: u64,
            ) -> Option<u64> {
                Some(
                    self.consumers
                        .$get(partition)?
                        .drain_while(consume, stop, limit),
                )
            }
        }
    };
}

partitioned_consumer!(Single, &mut Self, get_mut, as_mut_slice);
partitioned_consumer!(Multi, &Self, get, as_slice);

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
