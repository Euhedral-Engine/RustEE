// verus: proven
//! Proposal and predecessor receipts preserved across a nonempty push.

use super::super::settlement::PushSettlement;
use crate::pool::banked_lifo::custody::DebtSettlementReceipt;
use crate::pool::banked_lifo::dispatch::SlotCustody;
use crate::pool::banked_lifo::trusted::id_model::IdRelease;
use crate::pool::banked_lifo::trusted::inventory::bitmap_inventory;
use crate::pool::banked_lifo::trusted::link_model::LinkPublication;
use crate::pool::banked_lifo::trusted::refs_model::RecordDecrement;
use crate::pool::banked_lifo::trusted::rejected_records::RejectedHandoff;
use crate::pool::banked_lifo::trusted::startup::RecordAllocation;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

pub(in crate::pool::banked_lifo) tracked struct ExtendedPush {
    pub tracked payment: DebtSettlementReceipt,
    pub ghost paid: ThreadView,
    pub ghost allocation: RecordAllocation,
    pub tracked miss: Option<crate::pool::banked_lifo::trusted::quota::MissInterval>,
    pub tracked failed: Option<crate::pool::banked_lifo::trusted::CohortRoots::messages>,
    pub ghost census: crate::pool::banked_lifo::tagged::census::CohortCensus,
    pub ghost reserved: ThreadView,
    pub ghost released_from: ThreadView,
    pub ghost decrement: Option<RecordDecrement>,
    pub ghost returned: Option<(IdRelease, ThreadView)>,
    pub tracked predecessor_revision: Option<bitmap_inventory::samples>,
    pub ghost link: Option<LinkPublication>,
    pub ghost compared_from: ThreadView,
    pub ghost settlement: Option<PushSettlement>,
    pub tracked retry: Option<SlotCustody>,
    pub tracked revision: Option<bitmap_inventory::samples>,
    pub tracked handoff: Option<RejectedHandoff>,
}

} // verus!
