// verus: proven

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "../../../tests/unit/frames/pipeline_proof.rs"]
mod clients;

verus! {

pub(super) enum Transition {
    Cancelled,
    Filtered,
    Success,
    Advance(usize),
}

#[inline]
pub(super) fn transition(
    stage: usize,
    stages: usize,
    cancelled: bool,
    filtered: bool,
) -> (decision: Transition)
    requires stage < stages,
    ensures
        matches!(decision, Transition::Cancelled) <==> cancelled,
        matches!(decision, Transition::Filtered) <==> !cancelled && filtered,
        matches!(decision, Transition::Success)
            <==> !cancelled && !filtered && stage + 1 == stages,
        decision matches Transition::Advance(next) ==>
            !cancelled && !filtered && next == stage + 1 && next < stages,
{
    if cancelled {
        Transition::Cancelled
    } else if filtered {
        Transition::Filtered
    } else if stage + 1 == stages {
        Transition::Success
    } else {
        Transition::Advance(stage + 1)
    }
}

#[inline]
pub(super) fn clear_disposition(filtered: &mut bool, cancelled: &mut bool)
    ensures !*final(filtered), !*final(cancelled),
{
    *filtered = false;
    *cancelled = false;
}

} // verus!
