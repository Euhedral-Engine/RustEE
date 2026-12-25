// verus: proven
//! A slot carries the same three exclusive rights through bitmap and head operations.

use crate::pool::banked_lifo::cohort_push::{PushAttempt, PushHistory};
use crate::pool::banked_lifo::cohort_remove::CohortPop;
use crate::pool::banked_lifo::trusted::tags::{
    CohortReady, LatestSample, MarkObservation, TaggedMutation,
};
use crate::pool::banked_lifo::trusted::{
    ActorPhase, LinkDirectory, LinkOwner, RawActorRight, SlotActor, owns_write,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

pub(in crate::pool) type ReadyOnRollover = Option<CohortReady>;
pub(in crate::pool) type SlotCustody = (LinkOwner, SlotActor, RawActorRight);
pub(in crate::pool) type TaggedStep = (Option<TaggedMutation>, Option<LatestSample>, Option<MarkObservation>);

pub(in crate::pool::banked_lifo::dispatch) ghost struct CohortPublication<'a> {
    pub(in crate::pool::banked_lifo::dispatch) word: u64,
    pub(in crate::pool::banked_lifo::dispatch) ready: CohortReady,
    pub(in crate::pool::banked_lifo::dispatch) entered: ThreadView,
    pub(in crate::pool::banked_lifo::dispatch) input: SlotCustody,
    pub(in crate::pool::banked_lifo::dispatch) retries: PushHistory<'a>,
    pub(in crate::pool::banked_lifo::dispatch) before: ThreadView,
    pub(in crate::pool::banked_lifo::dispatch) held: SlotCustody,
    pub(in crate::pool::banked_lifo::dispatch) installed: PushAttempt<'a>,
}

/// The tagged selector either published the link or handed the same reservation
/// to the cohort. Only the latter case has a retry history.
pub(in crate::pool) ghost struct Pushed<'a> {
    pub(in crate::pool::banked_lifo::dispatch) tagged: TaggedStep,
    pub(in crate::pool::banked_lifo::dispatch) checked: ThreadView,
    pub(in crate::pool::banked_lifo::dispatch) fallback: Option<CohortPublication<'a>>,
}

pub(in crate::pool::banked_lifo::dispatch) ghost struct CohortPopFallback {
    pub(in crate::pool::banked_lifo::dispatch) word: u64,
    pub(in crate::pool::banked_lifo::dispatch) ready: CohortReady,
    pub(in crate::pool::banked_lifo::dispatch) entered: ThreadView,
    pub(in crate::pool::banked_lifo::dispatch) outcome: CohortPop,
}

/// The tagged selector either resolved the pop directly or rolled over into the cohort.
pub(in crate::pool) ghost struct Popped {
    pub(in crate::pool::banked_lifo::dispatch) tagged: TaggedStep,
    pub(in crate::pool::banked_lifo::dispatch) checked: ThreadView,
    pub(in crate::pool::banked_lifo::dispatch) fallback: Option<CohortPopFallback>,
}

pub(in crate::pool) open spec fn slot_custody(
    owner: SlotCustody, directory: LinkDirectory, catalog: InstanceId, slot: nat, phase: ActorPhase,
    view: ThreadView,
) -> bool {
    &&& owns_write(directory, slot, owner.0, view)
    &&& owner.1.instance_id() == catalog
    &&& owner.1.value() == phase
    &&& owner.2.instance_id() == catalog
    &&& owner.2.key() == owner.1.key()
    &&& owner.2.value().is_none()
}

} // verus!
