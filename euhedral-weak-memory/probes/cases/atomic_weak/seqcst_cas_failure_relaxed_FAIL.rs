// expect: error error: assertion failed
// The failure ordering is mapped on its own: a Relaxed failure learns nothing, whatever the success ordering is.
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

fn failed_compare_exchange_view(
    a: &PAtomicWeakU64,
    Tracked(pt): Tracked<&mut AtomicPointsTo<u64>>,
    Tracked(vs): Tracked<&mut ViewSeen>,
)
    requires
        a.loc() == old(pt).loc(),
{
    let tracked rel = ReleaseViewSeen::new();
    let (res, Tracked(_acq), Ghost(up)) = a.compare_exchange(
        0,
        1,
        Ordering::SeqCst,
        Ordering::Relaxed,
        Tracked(vs),
        Tracked(rel),
        Tracked(pt),
    );
    if let Err(_) = res {
        assert(vs@.contains(up.load_message_view));
    }
}

} // verus!
