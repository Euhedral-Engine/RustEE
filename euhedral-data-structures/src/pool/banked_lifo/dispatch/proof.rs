// verus: proven
//! Slot custody and tagged operation receipts shared with the bitmap.

mod verus;

pub(super) use verus::CohortPublication;
pub(in crate::pool) use verus::{Pushed, ReadyOnRollover, SlotCustody, TaggedStep, slot_custody};
