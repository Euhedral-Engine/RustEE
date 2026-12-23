//! Queues split into independent partitions behind one handle pair (`Partitioned*Queue` upstream).
//!
//! Producers pick a partition; consumers visit them in order. There is no ordering between partitions.

use super::chunk::{PointerSlot, SlotStorage, TaggedSlot};
use super::queue::{Consumer, Multi, Producer, Queue, Role, Single};
pub use drains::PartitionedConsumer;
pub use layout::{PartitionRefusal, PartitionedQueue};
pub use producers::PartitionedProducer;
pub(super) use trusted::CallbackHistory;
pub use trusted::DispatchHistory;
pub use trusted::{CallbackReceipt, Dispatch};

mod accessors;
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
}

impl<T, S: SlotStorage<T>> Clone for PartitionedProducer<T, Multi, S> {
    fn clone(&self) -> Self {
        Self {
            producers: self.producers.clone(),
            _identity: self._identity,
            _views: self._views,
        }
    }
}

impl<T, S: SlotStorage<T>> Clone for PartitionedConsumer<T, Multi, S> {
    fn clone(&self) -> Self {
        Self {
            consumers: self.consumers.clone(),
            _identity: self._identity,
            _views: self._views,
        }
    }
}
