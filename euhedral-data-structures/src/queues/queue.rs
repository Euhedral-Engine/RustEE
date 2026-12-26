//! Queue variants and their producer and consumer handles.
//!
//! A [`Queue`] enforces single-role exclusion by issuing at most one live handle for that role.
//! Producing or consuming items through that handle requires `&mut self`. Multi-role handles can be
//! cloned.

use super::chunk::{PointerSlot, SlotStorage, TaggedSlot};
use super::core::Core;

mod batch;
mod construction;
pub(super) mod consumer_claims;
mod mpmc;
pub(super) mod role_types;
pub(super) mod sink;
mod spsc;

pub use batch::QueuedBatch;
pub use role_types::{Consumer, Multi, Producer, Queue, Role, Single};
pub use sink::Sink;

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
    /// Retired chunks idle in the pool at rest, or a bounded estimate during concurrent reuse.
    pub fn pooled_chunks(&self) -> usize {
        self.core.pooled_chunks()
    }

    /// Chunks allocated fresh over the queue's lifetime, not counting the first or reused ones.
    pub fn chunks_allocated(&self) -> usize {
        self.core.chunks_allocated()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/queues/queue.rs"]
mod tests;
