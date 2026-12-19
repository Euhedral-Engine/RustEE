// expect: verified
// An acquire load has seen the view of the message it read; this is what a closable count's is_closed would lose with a relaxed load.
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
    let (_x, Tracked(_acq), Ghost(ld)) = a.load(Ordering::Acquire, Tracked(vs), Tracked(pt));
    assert(vs@.contains(ld.message_view));
}

} // verus!
