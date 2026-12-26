// verus: trusted
mod chunk;
mod consumer_claim;
mod consumer_reader;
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
use verus::publication_registry::release_marks::{
    Instance as ReleaseHistory, latest as LatestRelease, observed as ReleaseObservation,
};
#[cfg(not(verus_keep_ghost))]
type ReleaseHistory = ();
#[cfg(not(verus_keep_ghost))]
type LatestRelease = ();
#[cfg(not(verus_keep_ghost))]
type ReleaseObservation = ();
#[cfg(verus_keep_ghost)]
use verus::producer_writer::{WriterLease, WriterState};
#[cfg(not(verus_keep_ghost))]
type WriterLease = std::marker::PhantomData<fn()>;
#[cfg(not(verus_keep_ghost))]
type WriterState = std::marker::PhantomData<fn()>;
pub(crate) use self::chunk::bounded_mp_types as pool_types;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) type SpscEnqueueMap<T, S> =
    vstd::map::Map<vstd::prelude::int, SpscEnqueue<T, S>>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type SpscEnqueueMap<T, S> = std::marker::PhantomData<fn() -> (T, S)>;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) type SpscEmptyObs = verus::publication_registry::EmptyObservation;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type SpscEmptyObs = std::marker::PhantomData<fn()>;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) type ErasedEmptyFront = SpscEmptyFront;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type ErasedEmptyFront = std::marker::PhantomData<fn()>;
#[cfg(verus_keep_ghost)]
pub(crate) use verus::ownership;
#[cfg(verus_keep_ghost)]
pub use verus::ownership::{OwnsOccurrence, QueueFresh, QueueRead, QueueShared};
#[cfg(verus_keep_ghost)]
pub(crate) type BoundedMpQueueAccess<T> =
    vstd::shared::Shared<verus::bounded_mp::BoundedMpAccess<T, TaggedSlot<T>>>;
#[cfg(not(verus_keep_ghost))]
pub(crate) type BoundedMpQueueAccess<T> = std::marker::PhantomData<fn() -> T>;

pub use chunk::{CompactPointer, PointerSlot, SlotStorage, TaggedSlot};
#[cfg(verus_keep_ghost)]
pub use consumer_claim::{
    Checkout, FlagRefused, FlagReleased, claim_namespace as consumer_claim_namespace,
};
pub use partitioned::{
    Dispatch, DispatchHistory, PartitionedConsumer, PartitionedMpmcQueue, PartitionedMpscQueue,
    PartitionedPointerMpmcQueue, PartitionedPointerMpscQueue, PartitionedPointerSpmcQueue,
    PartitionedPointerSpscQueue, PartitionedProducer, PartitionedQueue, PartitionedSpmcQueue,
    PartitionedSpscQueue,
};
pub use plain_queue::PlainQueue;
#[cfg(verus_keep_ghost)]
pub use queue::consumer_claims::ClearReceipt;
#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/queues/core/actual_arc_role_control.rs"]
mod actual_arc_role_control;

#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/queues/actual_role_ordered_view.rs"]
mod actual_role_ordered_view;

#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/queues/bounded_activation.rs"]
mod bounded_activation;

#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/queues/spsc_producer.rs"]
mod spsc_producer;

#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/queues/core/mp_custody.rs"]
mod mp_custody;

#[cfg(verus_keep_ghost)]
#[path = "../../tests/unit/queues/core/raw_chunk_retirement.rs"]
mod raw_chunk_retirement;

#[cfg(verus_keep_ghost)]
pub use queue::role_types::{
    MP_TICKET_PERIOD, MpConsumerHead, MpCycleBudget, MpCycleObserver, MpFillReceipt,
    MpHeadObservation, MpLiveSession, MpObserverShare, MpOfferReceipt, SpscConsumeTrace,
    SpscDequeue, SpscDrainTrace, SpscEmptyFront, SpscEnqueue, SpscInspectTrace, SpscPeek,
};
#[cfg(verus_keep_ghost)]
pub use queue::sink::{
    SinkPush, SinkSpec, TransferTrace, plain_queue_transfer_appends, producer_transfer_advances,
    producer_transfer_published_views, sink_transferred, sink_transferred_from,
    vec_deque_transfer_appends, vec_transfer_appends,
};
pub use queue::{
    Consumer, MpmcQueue, MpscQueue, Multi, PointerMpmcQueue, PointerMpscQueue, PointerSpmcQueue,
    PointerSpscQueue, Producer, Queue, QueuedBatch, Role, Single, Sink, SpmcQueue, SpscQueue,
};

#[cfg(verus_keep_ghost)]
const _: fn() = || {
    use euhedral_weak_memory::thread_view::Objective;

    trait AmbiguousIfObjective<Marker> {
        fn check() {}
    }

    impl<T> AmbiguousIfObjective<()> for T {}
    impl<T: Objective> AmbiguousIfObjective<u8> for T {}

    let _ = <crate::queues::core::assembly::activation::BoundedStart<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::core::assembly::activation::GrowingDetached<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::core::assembly::activation::GrowingStart<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::core::assembly::activation::InitialQueueWords as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::core::assembly::activation::handles::BoundedActors<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::core::assembly::activation::handles::BoundedHandleStart<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::core::assembly::chunk_link::SlotRight<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::core::assembly::growing_protocol::consumer_cursor::ConsumerCursor<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::core::assembly::growing_protocol::consumer_cursor::SpscActiveFront<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::core::assembly::growing_protocol::cursor::ProducerCursor<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::core::assembly::single_producer::state::CursorBody<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::core::initial_chunk::InitialChunk<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::sp_access::verus::multi_producer::custody::ChunkGenerations<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
};
