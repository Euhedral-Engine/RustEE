// expect: error error: assertion failed
// A relaxed load has not seen the view of the message it read: the same claim as the acquire case is rejected.
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

fn load_view(
    a: &PAtomicWeakI64,
    Tracked(pt): Tracked<&AtomicPointsTo<i64>>,
    Tracked(vs): Tracked<&mut ViewSeen>,
)
    requires
        a.loc() == pt.loc(),
{
    let (_x, Tracked(_acq), Ghost(ld)) = a.load(Ordering::Relaxed, Tracked(vs), Tracked(pt));
    assert(vs@.contains(ld.message_view));
}

} // verus!
