// verus: proven
//! The candidate's exact allocation, publication or rejection, and remaining custody.

use super::super::settlement::PushSettlement;
use crate::pool::banked_lifo::dispatch::SlotCustody;
use crate::pool::banked_lifo::trusted::epoch_retirement::EpochRetirement;
use crate::pool::banked_lifo::trusted::inventory::{WordObservation, bitmap_inventory};
use crate::pool::banked_lifo::trusted::link_model::LinkPublication;
use crate::pool::banked_lifo::trusted::rejected_records::RejectedHandoff;
use crate::pool::banked_lifo::trusted::startup::RecordAllocation;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

pub(in crate::pool::banked_lifo) tracked struct FirstPush {
    pub ghost allocation: RecordAllocation,
    pub ghost epoch_revision: Option<bitmap_inventory::samples>,
    pub tracked miss: Option<crate::pool::banked_lifo::trusted::quota::MissInterval>,
    pub tracked failed: Option<crate::pool::banked_lifo::trusted::CohortRoots::messages>,
    pub ghost census: crate::pool::banked_lifo::tagged::census::CohortCensus,
    pub ghost reserved: ThreadView,
    pub ghost retries: Seq<(WordObservation, WordObservation)>,
    pub ghost epoch_counts: Option<crate::pool::banked_lifo::trusted::slot_actors::TransferCounts>,
    pub ghost last_scan: ThreadView,
    pub ghost link: Option<LinkPublication>,
    pub ghost before_release: ThreadView,
    pub ghost retired: Option<EpochRetirement>,
    pub ghost compared_from: ThreadView,
    pub ghost settlement: Option<PushSettlement>,
    pub tracked retry: Option<SlotCustody>,
    pub tracked revision: Option<bitmap_inventory::samples>,
    pub tracked handoff: Option<RejectedHandoff>,
}

} // verus!
