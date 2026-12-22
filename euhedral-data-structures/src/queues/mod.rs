// verus: trusted
mod chunk;
mod consumer_claim;
mod core;
mod core_config;
mod partition_traversal;
pub mod partitioned;
pub mod plain_queue;
pub mod queue;
pub mod queue_utils;
mod role_access;
mod sp_access;
mod vec_prefix;
#[cfg(verus_keep_ghost)]
mod verus;
#[cfg(verus_keep_ghost)]
pub(crate) use verus::ownership;
#[cfg(verus_keep_ghost)]
pub use verus::ownership::{OwnsOccurrence, QueueFresh, QueueRead, QueueShared};

pub use chunk::{CompactPointer, PointerSlot, SlotStorage, TaggedSlot};
#[cfg(verus_keep_ghost)]
pub use consumer_claim::claim_namespace as consumer_claim_namespace;
pub use partitioned::{
    Dispatch, DispatchHistory, PartitionedConsumer, PartitionedMpmcQueue, PartitionedMpscQueue,
    PartitionedPointerMpmcQueue, PartitionedPointerMpscQueue, PartitionedPointerSpmcQueue,
    PartitionedPointerSpscQueue, PartitionedProducer, PartitionedQueue, PartitionedSpmcQueue,
    PartitionedSpscQueue,
};
pub use plain_queue::PlainQueue;
pub use queue::{
    Consumer, MpmcQueue, MpscQueue, Multi, PointerMpmcQueue, PointerMpscQueue, PointerSpmcQueue,
    PointerSpscQueue, Producer, Queue, QueuedBatch, Role, Single, Sink, SpmcQueue, SpscQueue,
};

#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/queues/core/actual_arc_role_control.rs"]
mod actual_arc_role_control;

#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/queues/actual_role_ordered_view.rs"]
mod actual_role_ordered_view;
