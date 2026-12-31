// verus: proven

use vstd::prelude::*;

verus! {

#[inline]
#[allow(clippy::manual_map, reason = "Verus uses the prior policy as a contract witness")]
pub(super) fn placement<P>(
    next: Option<P>,
    previous: impl FnOnce() -> Option<P>,
    default: impl FnOnce() -> P,
) -> (policy: Option<P>)
    requires
        next.is_none() ==> previous.requires(()),
        forall|prior: P| #[trigger] previous.ensures((), Some(prior)) ==> default.requires(()),
    ensures
        next.is_some() ==> policy == next,
        next.is_none() ==> (if policy.is_none() {
            previous.ensures((), None)
        } else {
            (exists|prior: P| #[trigger] previous.ensures((), Some(prior))) &&
                default.ensures((), policy.unwrap())
        }),
{
    match next {
        Some(policy) => Some(policy),
        None => match previous() {
            Some(_prior) => Some(default()),
            None => None,
        },
    }
}

#[inline]
pub(super) fn stage_seed(base: u64, stage: u64) -> (seed: u64)
    requires stage > 0,
    ensures seed as int == (base as int + stage as int - 1) % 0x1_0000_0000_0000_0000,
{
    next_seed(base, stage - 1)
}

#[inline]
pub(super) fn next_seed(base: u64, span: u64) -> (seed: u64)
    ensures seed as int == (base as int + span as int) % 0x1_0000_0000_0000_0000,
{
    base.wrapping_add(span)
}

pub(super) enum StagePlacement<P> {
    Unrouted { ordered: bool },
    Routed(P),
}

#[inline]
pub(super) fn stage_placement<P>(placement: StagePlacement<P>) -> (result: (bool, Option<P>))
    ensures result == match placement {
        StagePlacement::Unrouted { ordered } => (ordered, None),
        StagePlacement::Routed(policy) => (false, Some(policy)),
    },
{
    match placement {
        StagePlacement::Unrouted { ordered } => (ordered, None),
        StagePlacement::Routed(policy) => (false, Some(policy)),
    }
}

#[inline]
pub(super) fn rewind<P>(
    stage: &mut usize,
    first_hash: u64,
    root_policy: impl FnOnce(usize) -> Option<P>,
) -> (restored: Option<(Option<P>, u64)>)
    requires *old(stage) != 0 ==> root_policy.requires((*old(stage),)),
    ensures
        *final(stage) == 0,
        *old(stage) == 0 ==> restored.is_none(),
        *old(stage) != 0 ==> (restored matches Some((policy, hash)) &&
            hash == first_hash && root_policy.ensures((*old(stage),), policy)),
{
    if *stage == 0 {
        return None;
    }
    let policy = root_policy(*stage);
    *stage = 0;
    Some((policy, first_hash))
}

} // verus!
