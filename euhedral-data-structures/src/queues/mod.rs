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
    passed as RemovedPosition, passed_set as RemovedPositions, recorded_views as ReleaseViews,
    view_tokens as ReleaseViewToken,
};
#[cfg(not(verus_keep_ghost))]
type ReleaseHistory = ();
#[cfg(not(verus_keep_ghost))]
type LatestRelease = ();
#[cfg(not(verus_keep_ghost))]
type ReleaseObservation = ();
#[cfg(not(verus_keep_ghost))]
type ReleaseViews = ();
#[cfg(not(verus_keep_ghost))]
type ReleaseViewToken = ();
#[cfg(not(verus_keep_ghost))]
type RemovedPosition = ();
#[cfg(not(verus_keep_ghost))]
type RemovedPositions = ();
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
pub use verus::ownership::{
    OwnsOccurrence, QueueFresh, QueueRead, QueueShared, QueueWrite, Retired,
};
#[cfg(not(verus_keep_ghost))]
pub(crate) type QueueWrite = pool_types::QueueShared;
#[cfg(not(verus_keep_ghost))]
pub(crate) type Retired<T> = std::marker::PhantomData<fn() -> T>;
#[cfg(not(verus_keep_ghost))]
pub(crate) use consumer_claim::{Checkout, McIdle};
#[cfg(verus_keep_ghost)]
pub(crate) type BoundedMpQueueAccess<T> =
    vstd::shared::Shared<verus::bounded_mp::BoundedMpAccess<T, TaggedSlot<T>>>;
#[cfg(not(verus_keep_ghost))]
pub(crate) type BoundedMpQueueAccess<T> = std::marker::PhantomData<fn() -> T>;

// Erased proof-only witnesses carried in verified core and handle modules vanish from native code.
#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod erased_queue_types {
    pub(in crate::queues) use super::core::assembly::RawUnifiedActiveFront as UnifiedActiveFront;
    pub(in crate::queues) use super::queue::role_types::{
        McBatchState as ErasedMcBatchState, RawMpSinkAttachment as MpSinkAttachment,
    };
    pub(in crate::queues) use super::queue::sink::TransferBound;
    pub(in crate::queues) use super::sp_access::verus::{IdleSize, SizeObservation};
    pub(in crate::queues) use super::verus::partitioned::credits::{Entry, Payment, Payments};
    pub(in crate::queues) type ErasedRecyclerRing<T, S> =
        vstd::shared::Shared<super::verus::chunk_window::RingInvariant<super::chunk::Chunk<T, S>>>;
    pub(in crate::queues) type ErasedCoreMpProtocol<T, S> =
        super::core::assembly::mp_protocol::CoreMpProtocol<T, S>;
    pub(in crate::queues) type ErasedBoundedMpProtocol<T, S> =
        vstd::shared::Shared<super::verus::bounded_mp::BoundedMpAccess<T, S>>;
    pub(in crate::queues) type ErasedInactiveSpscInv<S> = super::verus::growing_spsc::SpscOptInv<
        <S as super::chunk::front_selection::FrontWord>::Record,
        <S as super::chunk::front_selection::FrontWord>::Vacancy,
        <S as super::chunk::LinkWord>::MarkerWord,
    >;
    pub(in crate::queues) type ErasedInactiveMpInv<T, S> =
        super::sp_access::verus::multi_producer::live::LiveOptInv<T, S>;
    pub(in crate::queues) type ErasedInactiveBmpInv<T, S> =
        super::verus::bounded_mp::BoundedMpOptInv<T, S>;
    pub(in crate::queues) type ErasedInactiveMarkerInv = super::verus::entry_markers::MarkerOptInv;
    pub(in crate::queues) type ErasedMpActiveFront<T, S> =
        super::core::assembly::mp_protocol::MpActiveFront<T, S>;
    pub(in crate::queues) type ErasedSpscDequeueMap<T, S> =
        vstd::map::Map<vstd::prelude::int, super::queue::role_types::SpscDequeue<T, S>>;
    pub(in crate::queues) type ErasedMpDequeueMap<T, S> =
        vstd::map::Map<vstd::prelude::int, super::queue::role_types::MpDequeue<T, S>>;
    pub(in crate::queues) type ErasedMpHeadObsOpt =
        Option<super::queue::role_types::MpHeadObservation>;
    pub(in crate::queues) type ErasedMpMiss<T, S> = Option<super::queue::MpRead<T, S>>;
    pub(in crate::queues) type ErasedGrowingStart<T, S> =
        super::core::assembly::activation::GrowingStart<T, S>;
}

#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) mod erased_queue_types {
    pub(in crate::queues) type Entry = ();
    pub(in crate::queues) type Payment = ();
    pub(in crate::queues) type Payments = ();
    use core::marker::PhantomData;

    pub(in crate::queues) type UnifiedActiveFront<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type ErasedMcBatchState<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type IdleSize<'a> = PhantomData<&'a ()>;
    pub(in crate::queues) type SizeObservation = ();
    pub(in crate::queues) type TransferBound<'a, T, S> = PhantomData<(&'a (), fn() -> (T, S))>;
    pub(in crate::queues) type MpSinkAttachment<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type ErasedRecyclerRing<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type ErasedCoreMpProtocol<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type ErasedBoundedMpProtocol<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type ErasedInactiveSpscInv<S> = PhantomData<fn() -> S>;
    pub(in crate::queues) type ErasedInactiveMpInv<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type ErasedInactiveBmpInv<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type ErasedInactiveMarkerInv = PhantomData<fn()>;
    pub(in crate::queues) type ErasedMpActiveFront<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type ErasedSpscDequeueMap<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type ErasedMpDequeueMap<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type ErasedMpHeadObsOpt = ();
    pub(in crate::queues) type ErasedMpMiss<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type ErasedGrowingStart<T, S> = PhantomData<fn() -> (T, S)>;
}

pub use chunk::{CompactPointer, PointerSlot, SlotStorage, TaggedSlot};
#[cfg(verus_keep_ghost)]
pub use consumer_claim::{
    Checkout, FlagRefused, FlagReleased, McIdle, claim_namespace as consumer_claim_namespace,
};
pub use partitioned::{
    Dispatch, DispatchHistory, PartitionedConsumer, PartitionedMpmcQueue, PartitionedMpscQueue,
    PartitionedPointerMpmcQueue, PartitionedPointerMpscQueue, PartitionedPointerSpmcQueue,
    PartitionedPointerSpscQueue, PartitionedProducer, PartitionedQueue, PartitionedSpmcQueue,
    PartitionedSpscQueue,
};
#[cfg(verus_keep_ghost)]
pub use partitioned::{
    PartitionBatch, PartitionPeek, PartitionPoll, PartitionedMpAccess, PartitionedMpHeads,
};
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type MpOfferReceipt<T, S> = std::marker::PhantomData<fn() -> (T, S)>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type MpPublications<T> = std::marker::PhantomData<fn() -> T>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type PartitionBatch<T, S> = std::marker::PhantomData<fn() -> (T, S)>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type PartitionPeek<T, S> = std::marker::PhantomData<fn() -> (T, S)>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type PartitionPoll<T, S> = std::marker::PhantomData<fn() -> (T, S)>;
#[cfg(verus_keep_ghost)]
pub use self::verus::cleared::SingleClear;
pub use plain_queue::PlainQueue;
#[cfg(verus_keep_ghost)]
pub use queue::consumer_claims::ClearReceipt;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type SingleClear<T, S> = std::marker::PhantomData<fn() -> (T, S)>;
#[cfg(verus_keep_ghost)]
pub use queue::{MpPublications, MpRead};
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
pub use sp_access::verus::{IdleSize, MpFillWindow, SizeObservation};

#[cfg(verus_keep_ghost)]
pub use queue::role_types::{
    MP_TICKET_PERIOD, MpConsumerHead, MpCycleBudget, MpCycleObserver, MpDequeue, MpFillReceipt,
    MpHeadObservation, MpLiveSession, MpObserverShare, MpOfferReceipt, SpscConsumeTrace,
    SpscDequeue, SpscDrainTrace, SpscEmptyFront, SpscEnqueue, SpscInspectTrace, SpscPeek,
    SpscRollback,
};
#[cfg(verus_keep_ghost)]
pub use queue::sink::{
    SinkPush, SinkSpec, TransferBound, TransferTrace, mp_producer_transfer_published_views,
    mp_producer_transfer_publishes, plain_queue_transfer_appends, producer_transfer_advances,
    producer_transfer_published_views, sink_has_budget, sink_transferred, sink_transferred_from,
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

    let _ = <crate::queues::chunk::unified_consumer::proof_types::UnifiedBmpHeld<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
        crate::queues::chunk::Chunk<u64, crate::queues::chunk::TaggedSlot<u64>>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::chunk::unified_consumer::proof_types::UnifiedMpHeld<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
        crate::queues::chunk::Chunk<u64, crate::queues::chunk::TaggedSlot<u64>>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::chunk::unified_consumer::proof_types::UnifiedObserveOut<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
        crate::queues::chunk::Chunk<u64, crate::queues::chunk::TaggedSlot<u64>>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::queue::role_types::batch_state::McBatchState<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::consumer_claim::McIdle as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::sp_access::verus::consumer::IdleSize as AmbiguousIfObjective<_>>::check;
    let _ =
        <crate::queues::sp_access::verus::consumer::MpFillWindow as AmbiguousIfObjective<_>>::check;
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
    let _ = <crate::queues::core::assembly::mp_protocol::MpActiveFront<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::core::assembly::mp_protocol::MpStartBundle<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::core::assembly::mp_protocol::UnifiedActiveFront<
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
    let _ = <crate::queues::sp_access::verus::multi_producer::live_consumer_transitions::MpCrossLinkRetirement<
        u64,
        crate::queues::chunk::TaggedSlot<u64>,
    > as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::verus::ownership::QueueRead as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::verus::ownership::QueueWrite as AmbiguousIfObjective<_>>::check;
};
