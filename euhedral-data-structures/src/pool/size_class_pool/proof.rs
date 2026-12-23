// verus: proven
//! Proof-only state for class operations.

mod verus;

pub use verus::ReturnRights;
pub(super) use verus::{
    PairChain, SlotPair, actors_after_pop, actors_ready, receipts_after_return, receipts_ready,
    skip_step, top,
};
