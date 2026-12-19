// expect: error error: assertion failed
// A relaxed load by a thread that has not seen the latest store may return an
// older value; a proof must not conclude it returns the latest. Expected: fails.
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use vstd::prelude::*;
use euhedral_weak_memory::thread_view::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;

verus! {

broadcast use group_view_history;

fn reader_knows_latest(a: &PAtomicWeakU64, Tracked(pt): Tracked<&AtomicPointsTo<u64>>, Tracked(vs): Tracked<ViewSeen>)
    requires
        a.loc() == pt.loc(),
        forall|t: nat| #[trigger] pt.hist().contains_timestamp(t) ==> pt.hist().value(t) <= 1,
        exists|t: nat| #[trigger] pt.hist().contains_timestamp(t) && pt.hist().value(t) == 1,
{
    let tracked mut vs = vs;
    let (v, Tracked(_acq), Ghost(_ld)) = a.load(Ordering::Acquire, Tracked(&mut vs), Tracked(pt));
    assert(v == 1);
}

} // verus!
