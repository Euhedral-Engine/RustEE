// verus: proven
//! Slot custody and tagged operation receipts shared with the bitmap.

mod verus;

pub(in crate::pool) use verus::{ReadyOnRollover, SlotCustody, TaggedStep, slot_custody};
