// verus: proven
#![cfg(verus_keep_ghost)]
//! The raw lane remains accounted for through the physical return.

use super::trusted::RawActorRight;
use super::trusted::backings::{BackingPred, BackingState};
use super::trusted::inventory::bitmap_inventory;
use super::trusted::refs_model::CleanBirth;
use vstd::prelude::*;

verus! {

/// A raw pin's final decrement: every sample before its slot is returned counts the lane,
/// and the lane is gone once the slot is back.
pub(in crate::pool::banked_lifo) proof fn final_decrement_sampled(
    tracked state: &mut BackingState, tracked right: RawActorRight, tracked clean: &CleanBirth,
    tracked returned: &bitmap_inventory::samples,
) -> (tracked idle: RawActorRight)
    requires
        BackingPred::well_formed(*old(state), old(state).0.id()), clean.well_formed(),
        right.instance_id() == old(state).0.catalog(), right.value().is_some(),
        right.value().unwrap().origin == (clean.model.id(), clean.birth()),
        right.value().unwrap().occupation.returned_by(*returned),
    ensures
        BackingPred::rejected_census(*old(state)).1.get(right.key()) == right.value(),
        BackingPred::well_formed(*final(state), old(state).0.id()), final(state).0 == old(state).0,
        idle.instance_id() == right.instance_id() && idle.key() == right.key() && idle.value().is_none(),
        !BackingPred::rejected_census(*final(state)).1.dom().contains(right.key()),
{
    BackingPred::lane_sampled(state, &right);
    BackingPred::finish_clean_lane(state, right, clean, returned)
}

} // verus!
