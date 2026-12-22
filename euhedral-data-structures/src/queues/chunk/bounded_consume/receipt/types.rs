// verus: proven
//! Erased ownership and operation receipts carried out of a bounded poll.

use crate::queues::chunk::boxed_storage::{CompactReadParts, TaggedReadParts};
use crate::queues::sp_access::verus::HeadSample;
use crate::queues::verus::front_history::poll::{
    CompactReload, HeadRelease, PollReceipt, SlotClear,
};
use crate::queues::verus::front_history::{FrontMessage, FrontRead};
use crate::queues::verus::publication_registry::{ClaimedPublication, EnqueuedPublication};
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

pub(in crate::queues) ghost struct BoundedPollRead<V> {
    pub head: HeadSample,
    pub slot: FrontRead<V>,
    pub consumed: Option<(SlotClear<V>, HeadRelease)>,
}

/// The logical item and the exact physical Release identified by its FIFO receipt.
pub(in crate::queues) ghost struct ObservedItem<T, V> {
    pub registry: InstanceId,
    pub ticket: int,
    pub cell: CellId,
    pub message: FrontMessage<V>,
    pub item: T,
}

#[verifier::reject_recursive_types(T)]
pub(in crate::queues) tracked struct CompactEnqueueEvidence<T> {
    pub(super) tracked witness: EnqueuedPublication<CompactReadParts<T>, *mut u8>,
}

#[verifier::reject_recursive_types(T)]
pub(in crate::queues) tracked struct TaggedEnqueueEvidence<T> {
    pub(super) tracked witness: EnqueuedPublication<TaggedReadParts<T>, u8>,
}

#[verifier::reject_recursive_types(T)]
pub(in crate::queues) tracked struct CompactPollEvidence<T> {
    pub(super) ghost sample: HeadSample,
    pub(super) ghost events: PollReceipt<CompactReadParts<T>, *mut u8, CompactReload>,
    pub(super) tracked claim: Option<ClaimedPublication<CompactReadParts<T>, *mut u8>>,
}

#[verifier::reject_recursive_types(T)]
pub(in crate::queues) tracked struct TaggedPollEvidence<T> {
    pub(super) ghost sample: HeadSample,
    pub(super) ghost events: PollReceipt<TaggedReadParts<T>, u8, ()>,
    pub(super) tracked claim: Option<ClaimedPublication<TaggedReadParts<T>, u8>>,
}

} // verus!
