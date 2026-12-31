// verus: proven

#[cfg(verus_keep_ghost)]
use super::frame_ordering_receipts::SeedDraw;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, PAtomicWeakU64};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{load_relaxed, store_relaxed};
use euhedral_weak_memory::thread_view::ViewSeen;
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

#[inline]
pub fn new_seed(value: u64) -> (out: (
    PAtomicWeakU64, Tracked<AtomicPointsTo<u64>>, Tracked<ViewSeen>, Ghost<nat>,
))
    ensures out.0.loc() == out.1@.loc(),
        out.1@.hist().is_singleton(out.3@, (value, out.2@@)),
        out.1@.get_timestamp(out.2@@) == Some(out.3@),
{
    PAtomicWeakU64::new(value)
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

#[verus_verify]
#[inline]
#[verus_spec(seed =>
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(points): Tracked<&mut AtomicPointsTo<u64>>
        -> receipt: Ghost<SeedDraw>
    requires seeds.loc() == old(points).loc(),
    ensures
        receipt@.location == seeds.loc(),
        receipt@.sampled == seed,
        receipt@.inserted as int == (seed as int + span as int) % 0x1_0000_0000_0000_0000,
        receipt@.before == old(view)@, receipt@.after_store == final(view)@,
        receipt@.load.order == Ordering::Relaxed, receipt@.store.order == Ordering::Relaxed,
        load_relaxed(*old(points), old(view)@, receipt@.after_load, seed,
            receipt@.load.timestamp, receipt@.load.message_view),
        store_relaxed(*old(points), *final(points), receipt@.after_load, final(view)@,
            receipt@.inserted, receipt@.store.timestamp, receipt@.store.message_view),
)]
pub fn draw_seed(seeds: &PAtomicWeakU64, span: u64) -> u64 {
    proof_decl! { let ghost before = view@; }
    let (seed, _load) = verus_exec_expr! {
        seeds.load(Ordering::Relaxed, Tracked(view), Tracked(&*points))
    };
    proof_decl! { let ghost after_load = view@; }
    let inserted = next_seed(seed, span);
    let _store = verus_exec_expr! {
        seeds.store(inserted, Ordering::Relaxed, Tracked(view), Tracked(points))
    };
    proof_decl! {
        let ghost draw = SeedDraw {
            location: seeds.loc(), sampled: seed, inserted, before,
            after_load, after_store: view@, load: _load@, store: _store@,
        };
    }
    proof_with! { |= Ghost(draw) }
    seed
}
