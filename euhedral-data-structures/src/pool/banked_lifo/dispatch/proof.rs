// verus: proven
//! Slot custody and tagged operation receipts shared with the bitmap.

mod verus;

pub(in crate::pool) use verus::attachment::{SlotAttachment, slot_attachment};
pub(in crate::pool) use verus::progress;
pub(super) use verus::{
    CohortDetachFallback, CohortPopFallback, CohortPublication, checkout_detached_actors,
};
pub(in crate::pool) use verus::{
    Detached, Popped, Pushed, ReadyOnRollover, SlotCustody, TaggedStep, slot_custody,
};
