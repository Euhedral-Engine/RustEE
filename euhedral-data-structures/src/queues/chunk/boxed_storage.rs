// verus: trusted
//! Ordered ownership transfer into the queue's boxed storage.

use super::compact_allocation::CompactInitialization;
#[cfg(verus_keep_ghost)]
use super::compact_allocation::initialized_compact;
use super::tagged_allocation::TaggedInitialization;
#[cfg(verus_keep_ghost)]
use super::tagged_allocation::initialized_tagged;
use super::{Cell, CompactPointer, EMPTY, PointerSlot, TaggedSlot};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(in crate::queues) use super::tagged_payload::physical::TaggedBoundedState;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type TaggedBoundedState<T> = core::marker::PhantomData<fn() -> T>;

#[cfg(verus_keep_ghost)]
pub(in crate::queues) use super::tagged_payload::physical::TaggedQuiescent;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type TaggedQuiescent<T> = core::marker::PhantomData<fn() -> T>;

#[cfg(verus_keep_ghost)]
pub(in crate::queues) use super::tagged_payload::physical::TaggedOffer;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type TaggedOffer<T> = core::marker::PhantomData<fn() -> T>;

#[cfg(verus_keep_ghost)]
pub(in crate::queues) use super::compact_payload::physical::CompactBoundedState;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type CompactBoundedState<T> = core::marker::PhantomData<fn() -> T>;

#[cfg(verus_keep_ghost)]
pub(in crate::queues) use super::compact_payload::physical::CompactQuiescent;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type CompactQuiescent<T> = core::marker::PhantomData<fn() -> T>;

#[cfg(verus_keep_ghost)]
pub(in crate::queues) use super::compact_payload::physical::CompactOffer;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type CompactOffer<T> = core::marker::PhantomData<fn() -> T>;

#[cfg(verus_keep_ghost)]
pub(super) use super::assembly::vacancy::packet::VacantChunk;
#[cfg(not(verus_keep_ghost))]
pub(super) type VacantChunk<T, S> = core::marker::PhantomData<fn() -> (T, S)>;

// Native handle auto-traits depend on its Arc and role. The loan type exists only in Verus.
#[cfg(verus_keep_ghost)]
pub(in crate::queues) type ReceiverFront<S> =
    <<S as super::sealed::Sealed>::BoundedProtocol as super::sealed::FrontStorage<S>>::Loan;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type ReceiverFront<S> = core::marker::PhantomData<fn() -> S>;

// The native slot observer uses erased witnesses for its selected physical row.
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use super::front_selection::proof::{
    PriorFront, RetainedPoint, SelectionInvariant, SlotObservation,
};
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type SelectionInvariant<S> = core::marker::PhantomData<fn() -> S>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type SlotObservation<S> = core::marker::PhantomData<fn() -> S>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type RetainedPoint<'a, S> = core::marker::PhantomData<fn() -> &'a S>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type PriorFront<S> = core::marker::PhantomData<fn() -> S>;

// The producer keeps its grant and the historical result only in Verus.
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use super::slot_link::returned::proof::{
    BatchProgress, ClaimWindow, MpLinkRequest, Pending, Published,
};
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type BatchProgress<'a, T, S> = core::marker::PhantomData<fn(&'a (), T, S)>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type Pending<S, C> = core::marker::PhantomData<fn(S, C)>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type MpLinkRequest<S, C> = core::marker::PhantomData<fn(S, C)>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type ClaimWindow<S, C> = core::marker::PhantomData<fn(S, C)>;
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) type Published<S, C> = core::marker::PhantomData<fn(S, C)>;

#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod live_window_types {
    pub(in crate::queues) use crate::queues::sp_access::verus::multi_producer::live::{
        ConsumerCursor, LiveGenReceipt as GenReceipt, LiveKey as RawWindowKey, LiveLease as Lease,
        LiveMpOpt as WindowPred, LivePubAuth as PubAuth, LiveRest as WindowRest, LiveShared,
        LiveStateParts as WindowState, MpLinkOut, MpLinkPayload, MpLinkRest,
    };
    pub(in crate::queues) type WindowKey<T, S> = Option<RawWindowKey<T, S>>;
    pub(in crate::queues) use crate::queues::sp_access::verus::multi_producer::observations::{
        PubReceipt, TailRead,
    };
    pub(in crate::queues) type ConsumerShare<T, S> = vstd::resource::frac_opt::Frac<Lease<T, S>>;
    pub(in crate::queues) type NextSucc<T, S> = (
        euhedral_weak_memory::atomic_weak::AtomicPointsTo<*mut super::super::Chunk<T, S>>,
        vstd::prelude::Ghost<vstd::prelude::nat>,
    );
}

#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) mod live_window_types {
    use core::marker::PhantomData;
    use vstd::invariant::InvariantPredicate;

    pub type WindowKey<T, S> = PhantomData<fn(T, S)>;
    pub type WindowState<T, S> = PhantomData<fn(T, S)>;
    pub struct WindowPred;
    pub type WindowRest<T, S> = PhantomData<fn(T, S)>;
    pub type GenReceipt<T, S> = PhantomData<fn(T, S)>;
    pub type Lease<T, S> = PhantomData<fn(T, S)>;
    pub type PubAuth<T> = PhantomData<T>;
    pub type LiveShared<T, S> = PhantomData<fn(T, S)>;
    pub type ConsumerCursor<T, S> = PhantomData<fn(T, S)>;
    pub type TailRead = PhantomData<fn()>;
    pub type PubReceipt<T> = PhantomData<fn() -> T>;
    pub type ConsumerShare<T, S> = PhantomData<fn(T, S)>;
    pub type NextSucc<T, S> = PhantomData<fn(T, S)>;
    pub type MpLinkPayload<T, S> = PhantomData<fn(T, S)>;
    pub type MpLinkRest<T, S> = PhantomData<fn(T, S)>;
    pub type MpLinkOut<T, S> = PhantomData<fn(T, S)>;

    impl<T, S> InvariantPredicate<WindowKey<T, S>, WindowState<T, S>> for WindowPred {}
}

// The compact receiver's front loan exists only in the proof.
#[cfg(verus_keep_ghost)]
pub(super) use super::compact_payload::HeldCompactFront as CompactFrontLoan;
#[cfg(not(verus_keep_ghost))]
pub(super) type CompactFrontLoan<T> = core::marker::PhantomData<fn() -> T>;

// The bounded read uses these types only to name its erased invariant parameters.
#[cfg(verus_keep_ghost)]
pub(super) use super::compact_payload::physical::PublicationParts as CompactReadParts;
#[cfg(verus_keep_ghost)]
pub(super) use super::tagged_payload::physical::{
    PublicationParts as TaggedReadParts, Vacancy as TaggedVacancy,
};
#[cfg(not(verus_keep_ghost))]
pub(super) type CompactReadParts<T> = core::marker::PhantomData<fn() -> T>;
#[cfg(not(verus_keep_ghost))]
pub(super) type TaggedReadParts<T> = core::marker::PhantomData<fn() -> T>;
#[cfg(not(verus_keep_ghost))]
pub(super) type TaggedVacancy<T> = core::marker::PhantomData<fn() -> T>;

#[cfg(verus_keep_ghost)]
pub(super) use super::retirement::packet::{CompactTerminal, TaggedTerminal};
#[cfg(not(verus_keep_ghost))]
pub(super) type TaggedTerminal<T> = core::marker::PhantomData<fn() -> T>;
#[cfg(not(verus_keep_ghost))]
pub(super) type CompactTerminal<T> = core::marker::PhantomData<fn() -> T>;

// The checked consumer's poll receipts have no native payload.
#[cfg(verus_keep_ghost)]
pub(super) mod bounded_poll_types {
    pub(in crate::queues::chunk) use super::super::bounded_consume::receipt::types::{
        CompactEnqueueEvidence, CompactPollEvidence, TaggedEnqueueEvidence, TaggedPollEvidence,
    };
}

#[cfg(not(verus_keep_ghost))]
pub(super) mod bounded_poll_types {
    use core::marker::PhantomData;

    pub(in crate::queues::chunk) type CompactEnqueueEvidence<T> = PhantomData<fn() -> T>;
    pub(in crate::queues::chunk) type CompactPollEvidence<T> = PhantomData<fn() -> T>;
    pub(in crate::queues::chunk) type TaggedEnqueueEvidence<T> = PhantomData<fn() -> T>;
    pub(in crate::queues::chunk) type TaggedPollEvidence<T> = PhantomData<fn() -> T>;
}

// The checked producer's activation and receipt types have no native payload.
#[cfg(verus_keep_ghost)]
pub(super) mod bounded_offer_types {
    pub(in crate::queues::chunk) use super::super::compact_payload::physical::{
        CompactCommit, PublicationParts as CompactRecord,
    };
    pub(in crate::queues::chunk) use super::super::slot_link::TaggedCommit;
    pub(in crate::queues::chunk) use super::super::tagged_payload::physical::{
        PublicationParts as TaggedRecord, Vacancy as TaggedVacancy,
    };
    pub(in crate::queues::chunk) use crate::queues::core::assembly::activation::BoundedActors as BoundedOfferActors;
    pub(in crate::queues::chunk) use crate::queues::core::assembly::bounded_admission::BoundedAdmission;
}

#[cfg(not(verus_keep_ghost))]
pub(super) mod bounded_offer_types {
    use core::marker::PhantomData;

    pub(in crate::queues::chunk) type BoundedOfferActors<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues::chunk) type BoundedAdmission = PhantomData<fn()>;
    pub(in crate::queues::chunk) type CompactCommit<T> = PhantomData<fn() -> T>;
    pub(in crate::queues::chunk) type TaggedCommit<T> = PhantomData<fn() -> T>;
    pub(in crate::queues::chunk) type CompactRecord<T> = PhantomData<fn() -> T>;
    pub(in crate::queues::chunk) type TaggedRecord<T> = PhantomData<fn() -> T>;
    pub(in crate::queues::chunk) type TaggedVacancy<T> = PhantomData<fn() -> T>;
}

#[cfg(verus_keep_ghost)]
pub(crate) mod bounded_mp_types {
    pub(crate) use crate::queues::verus::bounded_mp::{BoundedMpAccess, EmptyFrontRead};
    pub(in crate::queues) use crate::queues::verus::bounded_mp::{
        ClaimReceipt, EpochSample, HeadObs, LoanReceipt, TailSample, WindowSnap,
    };
    pub(in crate::queues) use crate::queues::verus::front_history::FrontMessage;
    pub(crate) use crate::queues::verus::ownership::{
        Occurrence, OwnsOccurrence, QueueEvent, QueueFresh, QueueRead, QueueShared, ReadBatch,
        Refusal, Removal, Reservation, Window,
    };
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod bounded_mp_types {
    use core::marker::PhantomData;

    pub(crate) type BoundedMpAccess<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type ClaimReceipt<T, S> = PhantomData<fn() -> (T, S)>;
    pub(crate) type EmptyFrontRead<W> = PhantomData<fn() -> W>;
    pub(in crate::queues) type EpochSample = PhantomData<fn()>;
    pub(in crate::queues) type HeadObs = PhantomData<fn()>;
    pub(in crate::queues) type LoanReceipt<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type TailSample = PhantomData<fn()>;
    pub(in crate::queues) type WindowSnap<T> = PhantomData<fn() -> T>;
    pub(in crate::queues) type FrontMessage<W> = PhantomData<fn() -> W>;
    pub(crate) type Occurrence<T> = PhantomData<fn() -> T>;
    pub(crate) type OwnsOccurrence<T> = PhantomData<fn() -> T>;
    pub(crate) type QueueEvent = PhantomData<fn()>;
    pub(crate) type QueueFresh = PhantomData<fn()>;
    pub(crate) type QueueRead<'a> = PhantomData<fn() -> &'a ()>;
    pub(crate) type QueueShared = PhantomData<fn()>;
    pub(crate) type ReadBatch<T> = PhantomData<fn() -> T>;
    pub(crate) type Refusal<T> = PhantomData<fn() -> T>;
    pub(crate) type Removal<T> = PhantomData<fn() -> T>;
    pub(crate) type Reservation<T> = PhantomData<fn() -> T>;
    pub(crate) type Window<T> = PhantomData<fn() -> T>;
}

// The successor link receipts have no native payload.
#[cfg(verus_keep_ghost)]
pub(super) mod link_types {
    pub(in crate::queues::chunk) use super::super::successor::verus::exchange::{
        Exchange, LinkOffer, Progress,
    };
    pub(in crate::queues::chunk) use super::super::successor::verus::{
        LinkHandoff, LinkPublication, LinkPublicationParts, ReleasedSuccessor, StagedLink,
        StagedShare,
    };
}

#[cfg(not(verus_keep_ghost))]
pub(super) mod link_types {
    use core::marker::PhantomData;

    #[allow(dead_code, reason = "erased ghost alias vanishes from native code")]
    pub(in crate::queues::chunk) type Exchange<C, A> = PhantomData<fn() -> (C, A)>;
    #[allow(dead_code, reason = "erased ghost alias vanishes from native code")]
    pub(in crate::queues::chunk) type Progress<C, A> = PhantomData<fn() -> (C, A)>;
    #[allow(dead_code, reason = "erased ghost alias vanishes from native code")]
    pub(in crate::queues::chunk) type LinkOffer = PhantomData<fn()>;
    pub(in crate::queues::chunk) type StagedLink<C> = PhantomData<fn() -> C>;
    pub(in crate::queues::chunk) type LinkHandoff<C> = PhantomData<fn() -> C>;
    pub(in crate::queues::chunk) type LinkPublication<C, M> = PhantomData<fn() -> (C, M)>;
    pub(in crate::queues::chunk) type LinkPublicationParts<C, M> = PhantomData<fn() -> (C, M)>;
    pub(in crate::queues::chunk) type ReleasedSuccessor<C> = PhantomData<fn() -> C>;
}

// Unified SPSC slot publication and growth-link proof witnesses have no native payload.
#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod spsc_ops_types {
    use super::super::front_selection::FrontWord;
    use crate::queues::sp_access::verus::HeadFloor;
    use crate::queues::verus::bounded_physical::PhysicalInvariant;
    use crate::queues::verus::growing_physical::life::Life;
    use crate::queues::verus::growing_spsc::{GrowingReaderToken, GrowingWriterToken};
    use crate::queues::verus::publication_registry::EnqueuedPublication;
    use vstd::resource::ghost_var::GhostVarAuth;

    pub(in crate::queues) type SpscShared<S> = PhysicalInvariant<
        <S as FrontWord>::Record,
        <S as FrontWord>::Vacancy,
        <S as super::super::link_clear::LinkWord>::MarkerWord,
    >;
    pub(in crate::queues) type SpscWriterToken<S> = GrowingWriterToken<
        <S as FrontWord>::Record,
        <S as FrontWord>::Vacancy,
        <S as super::super::link_clear::LinkWord>::MarkerWord,
    >;
    pub(in crate::queues) type SpscReaderToken<S> = GrowingReaderToken<
        <S as FrontWord>::Record,
        <S as FrontWord>::Vacancy,
        <S as super::super::link_clear::LinkWord>::MarkerWord,
    >;
    pub(in crate::queues) type SpscEnqueued<S> = EnqueuedPublication<
        <S as FrontWord>::Record,
        <S as super::super::link_clear::LinkWord>::MarkerWord,
    >;
    pub(in crate::queues) type SpscLife<S> = Life<
        Option<<S as FrontWord>::Record>,
        <S as FrontWord>::Vacancy,
        <S as super::super::link_clear::LinkWord>::MarkerWord,
    >;
    pub(in crate::queues) type SpscEntryBound = GhostVarAuth<Option<HeadFloor>>;
    pub(in crate::queues) use crate::queues::chunk::spsc_consumer::proof::{
        SpscHeldFront, SpscLinkObserved, SpscObserveOut, SpscTakenSlot,
    };
    pub(in crate::queues) use crate::queues::core::assembly::SpscActiveFront;
    pub(in crate::queues) use crate::queues::core::assembly::growing_protocol::consumer_cursor::ConsumerCursor as SpscConsumerCursor;
    pub(in crate::queues) use crate::queues::sp_access::verus::HeadCursor as SpscHeadCursor;
    pub(in crate::queues) type SpscClaimed<S> =
        crate::queues::verus::publication_registry::ClaimedPublication<
            <S as FrontWord>::Record,
            <S as super::super::link_clear::LinkWord>::MarkerWord,
        >;
    pub(in crate::queues) type SpscRetained<S> =
        crate::queues::verus::publication_registry::RetainedPublication<
            <S as FrontWord>::Record,
            <S as super::super::link_clear::LinkWord>::MarkerWord,
        >;
    pub(in crate::queues) use crate::queues::core::assembly::growing_protocol::{
        BoundedSpscMeta, GrowingHandoffExtra, GrowingSpscProtocol,
    };
    pub(in crate::queues) type SpscHandoffLoan<L> =
        crate::queues::verus::growing_physical::loan::Loan<vstd::resource::frac_opt::Frac<L>>;
    pub(in crate::queues) type SpscHandoffTable<L, P, X, S> =
        crate::queues::verus::growing_spsc::HandoffTableInvariant<
            L,
            P,
            X,
            <S as FrontWord>::Record,
            <S as FrontWord>::Vacancy,
            <S as super::super::link_clear::LinkWord>::MarkerWord,
        >;
    pub(in crate::queues) type SpscLifeReader<S> = vstd::resource::ghost_var::GhostVar<
        crate::queues::verus::growing_physical::life::Reader<
            Option<<S as FrontWord>::Record>,
            <S as FrontWord>::Vacancy,
        >,
    >;
    pub(in crate::queues) use crate::queues::core::assembly::single_producer::state::{
        SpBatchProgress, SpFillState,
    };
    pub(in crate::queues) use crate::queues::role_access::{
        RoleFlag as SpscRoleFlag, RoleRight as SpscRoleRight,
    };
    pub(in crate::queues) use crate::queues::verus::bounded_physical::live::PhysicalWriter as SpscWriter;
    pub(in crate::queues) use crate::queues::verus::growing_physical::life::LinkRight as SpscLinkRight;
    pub(in crate::queues) use crate::queues::verus::growing_physical::tickets::TicketInstance as SpscTicketInstance;
    pub(in crate::queues) use crate::queues::verus::publication_registry::PublicationInstance as SpscRegistry;
}

#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) mod spsc_ops_types {
    use core::marker::PhantomData;

    pub(in crate::queues) type SpscShared<S> = PhantomData<fn() -> S>;
    pub(in crate::queues) type SpscWriterToken<S> = PhantomData<fn() -> S>;
    pub(in crate::queues) type SpscReaderToken<S> = PhantomData<fn() -> S>;
    pub(in crate::queues) type SpscEnqueued<S> = PhantomData<fn() -> S>;
    pub(in crate::queues) type SpscLife<S> = PhantomData<fn() -> S>;
    pub(in crate::queues) type SpscEntryBound = PhantomData<fn()>;
    pub(in crate::queues) type SpscHeldFront<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type SpscTakenSlot<T, S> = PhantomData<fn() -> (T, S)>;
    #[allow(dead_code, reason = "erased ghost alias vanishes from native code")]
    pub(in crate::queues) type SpscLinkObserved<S> = PhantomData<fn() -> S>;
    #[allow(dead_code, reason = "erased ghost alias vanishes from native code")]
    pub(in crate::queues) type SpscObserveOut<T, S> = PhantomData<fn() -> (T, S)>;
    #[allow(dead_code, reason = "erased ghost alias vanishes from native code")]
    pub(in crate::queues) type SpscConsumerCursor<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type SpscActiveFront<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type SpscHeadCursor = PhantomData<fn()>;
    pub(in crate::queues) type SpscClaimed<S> = PhantomData<fn() -> S>;
    pub(in crate::queues) type SpscRetained<S> = PhantomData<fn() -> S>;
    pub(in crate::queues) type GrowingSpscProtocol<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type GrowingHandoffExtra<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type SpscHandoffLoan<L> = PhantomData<fn() -> L>;
    pub(in crate::queues) type SpscHandoffTable<L, P, X, S> = PhantomData<fn() -> (L, P, X, S)>;
    pub(in crate::queues) type SpscLifeReader<S> = PhantomData<fn() -> S>;
    pub(in crate::queues) type BoundedSpscMeta<T, S> = PhantomData<fn() -> (T, S)>;
    pub(in crate::queues) type SpBatchProgress<'a, T, S> = PhantomData<&'a (T, S)>;
    pub(in crate::queues) type SpFillState<'a, T, S> = PhantomData<&'a (T, S)>;
    pub(in crate::queues) type SpscRoleFlag = PhantomData<fn()>;
    pub(in crate::queues) type SpscRoleRight = PhantomData<fn()>;
    pub(in crate::queues) type SpscWriter = PhantomData<fn()>;
    pub(in crate::queues) type SpscLinkRight = PhantomData<fn()>;
    pub(in crate::queues) type SpscTicketInstance = PhantomData<fn()>;
    pub(in crate::queues) type SpscRegistry = PhantomData<fn()>;
}

// Unified consumer slot proof witnesses and native window impl vanish from native code.
#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod unified_consumer_types {
    pub(in crate::queues) use super::super::unified_consumer::proof_types::{
        UnifiedBmpHeld, UnifiedMpHeld, UnifiedMpTaken, UnifiedObserveOut, UnifiedTakePollOut,
        UnifiedTakeTransferOut,
    };
    pub(in crate::queues) use crate::queues::verus::growing_spsc::ConsumerMode as UnifiedConsumerMode;
    pub(in crate::queues) type UnifiedSpscOptInv<S> =
        crate::queues::verus::growing_spsc::SpscOptInv<
            <S as super::super::front_selection::FrontWord>::Record,
            <S as super::super::front_selection::FrontWord>::Vacancy,
            <S as super::super::link_clear::LinkWord>::MarkerWord,
        >;
}

#[cfg(not(verus_keep_ghost))]
pub(in crate::queues) mod unified_consumer_types {
    use super::super::unified_consumer::UnifiedConsumerWindow;
    use super::super::{Chunk, SlotStorage};
    use super::{bounded_mp_types, live_window_types};
    use core::marker::PhantomData;
    use vstd::invariant::InvariantPredicate;

    pub(in crate::queues) type UnifiedConsumerMode = PhantomData<fn()>;
    pub(in crate::queues) type UnifiedSpscOptInv<S> = PhantomData<fn() -> S>;
    pub(in crate::queues) type UnifiedMpHeld<T, S, W> = PhantomData<fn() -> (T, S, W)>;
    pub(in crate::queues) type UnifiedBmpHeld<T, S, W> = PhantomData<fn() -> (T, S, W)>;
    pub(in crate::queues) type UnifiedMpTaken<T, S, W> = PhantomData<fn() -> (T, S, W)>;
    pub(in crate::queues) type UnifiedObserveOut<T, S, W> = PhantomData<fn() -> (T, S, W)>;
    pub(in crate::queues) type UnifiedTakePollOut<T, S, W> = PhantomData<fn() -> (T, S, W)>;
    pub(in crate::queues) type UnifiedTakeTransferOut<T, S, W> = PhantomData<fn() -> (T, S, W)>;

    pub(in crate::queues) type MpHeldMeta<T, S> = PhantomData<fn(T, S)>;
    pub(in crate::queues) type MpTakenMeta<T, S> = PhantomData<fn(T, S)>;
    pub(in crate::queues) type BmpLoanMeta<T, S> = PhantomData<fn(T, S)>;
    pub(in crate::queues) type MpObsCtx<T, S> = PhantomData<fn(T, S)>;
    pub(in crate::queues) type MpWriteCtx<T, S> = PhantomData<fn(T, S)>;
    pub(in crate::queues) type BmpObsCtx<T, S> = PhantomData<fn(T, S)>;
    pub(in crate::queues) type BmpWriteCtx<T, S> = PhantomData<fn(T, S)>;
    pub(in crate::queues) type BmpOptKey<T, S> = PhantomData<fn(T, S)>;
    pub(in crate::queues) type BmpOptState<T, S> = PhantomData<fn(T, S)>;
    pub(in crate::queues) struct BmpOptPred;
    pub(in crate::queues) type MpLinkRet<T, S> = PhantomData<fn(T, S)>;

    impl<T, S> InvariantPredicate<BmpOptKey<T, S>, BmpOptState<T, S>> for BmpOptPred {}

    impl<T, S: SlotStorage<T>> UnifiedConsumerWindow<T, S> for Chunk<T, S> {
        type MpKey = live_window_types::WindowKey<T, S>;
        type MpState = live_window_types::WindowState<T, S>;
        type MpPred = live_window_types::WindowPred;
        type MpCursor = live_window_types::ConsumerCursor<T, S>;
        type MpShare = live_window_types::ConsumerShare<T, S>;
        type MpHeldMeta = MpHeldMeta<T, S>;
        type MpTakenMeta = MpTakenMeta<T, S>;
        type MpLinkRet = MpLinkRet<T, S>;
        type MpConsumeReceipt = live_window_types::PubReceipt<T>;
        type MpObsCtx = MpObsCtx<T, S>;
        type MpWriteCtx = MpWriteCtx<T, S>;

        type BmpKey = BmpOptKey<T, S>;
        type BmpState = BmpOptState<T, S>;
        type BmpPred = BmpOptPred;
        type BmpAccess = bounded_mp_types::BoundedMpAccess<T, S>;
        type BmpLoanMeta = BmpLoanMeta<T, S>;
        type BmpObsCtx = BmpObsCtx<T, S>;
        type BmpWriteCtx = BmpWriteCtx<T, S>;
    }
}

const _: () = assert!(EMPTY == 0);

verus! {

#[verifier::external_body]
#[inline]
pub(super) fn alloc_zeroed_tagged_slots<T>(
    len: usize,
) -> (out: (Box<[TaggedSlot<T>]>, Tracked<TaggedInitialization<T>>))
    ensures
        out.0@.len() == len,
        initialized_tagged(out.0@, out.1@.0, out.1@.1@),
{
    // SAFETY: `TaggedSlot<T>` holds `ByteTag` (`AtomicU8`, where `EMPTY == 0`) and
    // `TaggedPayload<T>` (`UnsafeCell<MaybeUninit<T>>` + `PhantomData`), so zeroed memory
    // initializes every slot to `EMPTY` with an uninitialized payload cell for any `T`.
    let slots = unsafe { Box::<[TaggedSlot<T>]>::new_zeroed_slice(len).assume_init() };
    (slots, Tracked::assume_new())
}

#[verifier::external_body]
#[inline]
pub(super) fn alloc_zeroed_compact_slots<T: CompactPointer>(
    len: usize,
) -> (out: (Box<[PointerSlot<T>]>, Tracked<CompactInitialization>))
    ensures
        out.0@.len() == len,
        initialized_compact(out.0@, out.1@.0, out.1@.1@),
{
    // SAFETY: `PointerSlot<T>` is `#[repr(transparent)]` over `PointerTag` (`AtomicPtr<u8>`),
    // and zeroed memory represents a null `AtomicPtr<u8>` (`EMPTY`).
    let slots = unsafe { Box::<[PointerSlot<T>]>::new_zeroed_slice(len).assume_init() };
    (slots, Tracked::assume_new())
}

#[verifier::external_body]
#[inline]
pub(super) fn box_recycler_cells<T>(cells: Vec<Cell<T>>) -> (boxed: Box<[Cell<T>]>)
    ensures boxed@ == cells@,
{
    cells.into_boxed_slice()
}

} // verus!

#[cfg(verus_keep_ghost)]
#[path = "../../../tests/unit/queues/chunk/typed_terminal.rs"]
mod typed_terminal;

#[cfg(verus_keep_ghost)]
pub(in crate::queues::chunk) mod compact_release_types {
    pub(in crate::queues::chunk) use super::super::compact_payload::bounded_release::transition::{
        CompactWrite as Request, Key, Live,
    };
    pub(in crate::queues::chunk) use crate::queues::verus::growing_spsc::SpscOptInterval as Predicate;
}

// Type-only parameters of the verified one-store wrapper have no native payload.
#[cfg(not(verus_keep_ghost))]
pub(in crate::queues::chunk) mod compact_release_types {
    use core::marker::PhantomData;
    use euhedral_weak_memory::invariant::pointer_publication::PeekWriteTransition;
    use vstd::invariant::InvariantPredicate;
    use vstd::prelude::Ghost;

    pub(in crate::queues::chunk) type Key<T> = Ghost<T>;
    pub(in crate::queues::chunk) type Live<T> = Ghost<T>;
    pub(in crate::queues::chunk) struct Predicate;
    pub(in crate::queues::chunk) struct Request<'a, T>(PhantomData<&'a fn() -> T>);

    impl<T> InvariantPredicate<Key<T>, Live<T>> for Predicate {}
    impl<T> PeekWriteTransition<Key<T>, Live<T>, Predicate> for Request<'_, T> {
        type Pending = ();
        type Completed = ();
    }
}

#[cfg(verus_keep_ghost)]
const _: fn() = || {
    use euhedral_weak_memory::thread_view::Objective;

    trait AmbiguousIfObjective<Marker> {
        fn check() {}
    }

    impl<T> AmbiguousIfObjective<()> for T {}
    impl<T: Objective> AmbiguousIfObjective<u8> for T {}

    let _ = <crate::queues::chunk::compact_payload::held_front::HeldCompactFront<u64> as AmbiguousIfObjective<_>>::check;
    let _ = <crate::queues::chunk::compact_payload::held_front::RestoredCompactFront<u64> as AmbiguousIfObjective<_>>::check;
};
