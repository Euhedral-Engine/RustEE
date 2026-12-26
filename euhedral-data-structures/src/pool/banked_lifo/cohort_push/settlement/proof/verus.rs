// verus: proven
//! Ownership that survives the physical comparison and proposal release.

use crate::pool::banked_lifo::trusted::active_chain::RootEdit;
use crate::pool::banked_lifo::trusted::debt_calls::DebtCommitted;
use crate::pool::banked_lifo::trusted::id_model::IdRelease;
use crate::pool::banked_lifo::trusted::inventory::bitmap_inventory;
use crate::pool::banked_lifo::trusted::refs_model::{RawRetainer, RecordDecrement, ReferenceUnits};
use crate::pool::banked_lifo::trusted::rejected_records::RejectedHandoff;
use crate::pool::banked_lifo::trusted::root_records::CohortCas;
use crate::pool::banked_lifo::trusted::slot_actors::RosterAccess;
use crate::pool::banked_lifo::trusted::{RawActorRight, SlotActor};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

pub(in crate::pool::banked_lifo) tracked struct PushSettlement {
    pub tracked comparison: CohortCas,
    pub ghost compared: ThreadView,
    pub tracked retry: Option<RootEdit>,
    pub tracked raw: Option<ReferenceUnits>,
    pub tracked idle: Option<RawActorRight>,
    pub tracked actor: Option<SlotActor>,
    pub tracked access: Option<RosterAccess>,
    pub tracked debt: Option<DebtCommitted>,
    pub ghost release: Option<(RecordDecrement, Option<(IdRelease, ThreadView)>)>,
    pub tracked revision: Option<bitmap_inventory::samples>,
    pub ghost retainer: Option<RawRetainer>,
    pub tracked handoff: Option<RejectedHandoff>,
}

} // verus!
