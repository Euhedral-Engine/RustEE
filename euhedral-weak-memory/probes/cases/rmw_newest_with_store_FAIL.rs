// expect: error error: assertion failed
// The "an RMW reads the newest write" lemma holds only when every write is an RMW
// (contiguous history). With a plain store whose timestamp may leave a gap, the
// RMW need not read the newest write. Expected: the assertion fails.
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use vstd::prelude::*;
use euhedral_weak_memory::thread_view::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;

verus! {

broadcast use group_view_history;

fn store_then_rmw(a: &PAtomicWeakU64, Tracked(pt): Tracked<&mut AtomicPointsTo<u64>>, Tracked(vs): Tracked<&mut ViewSeen>)
    requires a.loc() == old(pt).loc(),
{
    let tracked r1 = ReleaseViewSeen::new();
    let _ = a.store(5, Ordering::Release, Tracked(vs), Tracked(r1), Tracked(pt));
    let ghost h = pt.hist();
    let tracked r2 = ReleaseViewSeen::new();
    let (_b, Tracked(_acq), Ghost(up)) = a.fetch_add_wrapping(1, Ordering::AcqRel, Tracked(vs), Tracked(r2), Tracked(pt));
    assert(h.is_max_timestamp(up.load_timestamp));
}

} // verus!
