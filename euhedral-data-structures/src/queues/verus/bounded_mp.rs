// verus: proven
//! Stationary bounded multi-producer / single-or-multi-consumer queue protocol.

pub(in crate::queues) mod consumer;
pub(in crate::queues) mod logs;
pub(in crate::queues) mod producer;
pub(in crate::queues) mod state;

pub(crate) use consumer::EmptyFrontRead;
pub(in crate::queues) use consumer::LoanReceipt;
pub(in crate::queues) use logs::{CounterSnap, WindowSnap};
pub(crate) use state::BoundedMpAccess;
pub(in crate::queues) use state::{
    BoundedMpKey, BoundedMpOptInv, BoundedMpOptPred, BoundedMpPred, BoundedMpState, ClaimProof,
    ClaimReceipt, EpochSample, HeadObs, TailSample, inactive_bounded_mp_inv,
};
