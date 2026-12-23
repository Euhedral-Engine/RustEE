// verus: proven
//! A slot carries the same three exclusive rights through bitmap and head operations.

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
