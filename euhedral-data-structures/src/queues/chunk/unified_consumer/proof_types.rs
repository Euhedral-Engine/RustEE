// verus: proven
//! Ghost and tracked witness structs for unified consumer slot operations.

use super::super::bounded_mp_slot::BoundedMpSlotSpec;
use super::super::boxed_storage::spsc_ops_types::{SpscClaimed, SpscObserveOut, SpscTakenSlot};
use super::super::spsc_consumer::SpscConsumerProof;
use super::UnifiedConsumerWindow;
use crate::queues::verus::front_history::FrontMessage;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use vstd::prelude::*;

verus! {

/// Intermediate step returned by `UnifiedConsumerWindow::finish_mp_observe`.
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(W)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(L)]
pub(in crate::queues) tracked struct MpObserveStep<R, W, M, L> {
    pub tracked reobserved: Option<(M, Option<AtomicPointsTo<W>>)>,
    pub tracked lent: Option<(
        R,
        Ghost<AtomicPointsTo<W>>,
        Ghost<FrontMessage<W>>,
        M,
        Option<AtomicPointsTo<W>>,
    )>,
    pub tracked link: Option<L>,
}

/// Claimed live-MP front slot held by the sole consumer.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(W)]
pub(in crate::queues) tracked struct UnifiedMpHeld<
    T,
    S: SpscConsumerProof<T> + BoundedMpSlotSpec<T>,
    W: UnifiedConsumerWindow<T, S>,
> {
    pub ghost phantom: core::marker::PhantomData<T>,
    pub tracked readable: S::FrontReadable,
    pub tracked word_loan: Option<AtomicPointsTo<S::MarkerWord>>,
    pub tracked meta: W::MpHeldMeta,
}

/// Loaned stationary bounded-MP front slot held by the sole consumer (`TaggedSlot` only).
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(W)]
pub(in crate::queues) tracked struct UnifiedBmpHeld<
    T,
    S: SpscConsumerProof<T> + BoundedMpSlotSpec<T>,
    W: UnifiedConsumerWindow<T, S>,
> {
    pub ghost phantom: core::marker::PhantomData<T>,
    pub tracked readable: S::FrontReadable,
    pub tracked meta: W::BmpLoanMeta,
}

/// Taken live-MP front slot held across `Sink::push` in `sc_transfer`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(W)]
pub(in crate::queues) tracked struct UnifiedMpTaken<
    T,
    S: SpscConsumerProof<T> + BoundedMpSlotSpec<T>,
    W: UnifiedConsumerWindow<T, S>,
> {
    pub ghost phantom: core::marker::PhantomData<T>,
    pub tracked vacancy: S::Vacancy,
    pub tracked meta: W::MpTakenMeta,
}

/// Unified outcome of `observe_unified` across SPSC, live MP, and stationary bounded MP.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(W)]
pub(in crate::queues) tracked struct UnifiedObserveOut<
    T,
    S: SpscConsumerProof<T> + BoundedMpSlotSpec<T>,
    W: UnifiedConsumerWindow<T, S>,
> {
    pub tracked spsc: Option<SpscObserveOut<T, S>>,
    pub tracked mp_held: Option<UnifiedMpHeld<T, S, W>>,
    pub tracked mp_link: Option<W::MpLinkRet>,
    pub tracked bmp_held: Option<UnifiedBmpHeld<T, S, W>>,
}

/// Unified outcome of `take_poll_unified`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(W)]
pub(in crate::queues) tracked struct UnifiedTakePollOut<
    T,
    S: SpscConsumerProof<T> + BoundedMpSlotSpec<T>,
    W: UnifiedConsumerWindow<T, S>,
> {
    pub tracked spsc: Option<SpscClaimed<S>>,
    pub tracked mp: Option<W::MpConsumeReceipt>,
}

/// Unified outcome of `take_transfer_unified`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(W)]
pub(in crate::queues) tracked struct UnifiedTakeTransferOut<
    T,
    S: SpscConsumerProof<T> + BoundedMpSlotSpec<T>,
    W: UnifiedConsumerWindow<T, S>,
> {
    pub tracked spsc: Option<SpscTakenSlot<T, S>>,
    pub tracked mp: Option<UnifiedMpTaken<T, S, W>>,
}

} // verus!
