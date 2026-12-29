// verus: proven
//! Proof-only state for class operations.

mod verus;

pub use verus::{
    DrainReceipt, LedgerKey, PopReceipt, PopSource, PushReceipt, ReturnRights, SizeClassPoolAccess,
    SizeClassPoolGroup, ValuePublication, WithdrawnEntry, class_slots_of, tally,
};
pub(super) use verus::{
    PairChain, SlotPair, ValueVault, actors_after_pop, actors_ready, chain_values,
    receipts_after_return, receipts_ready, skip_step, top, values_step,
};
