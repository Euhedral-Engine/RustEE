// verus: proven
//! Slot custody and tagged operation receipts shared with the bitmap.

mod verus;

pub(super) use verus::{CohortPopFallback, CohortPublication};
pub(in crate::pool) use verus::{
    Popped, Pushed, ReadyOnRollover, SlotCustody, TaggedStep, slot_custody,
};
