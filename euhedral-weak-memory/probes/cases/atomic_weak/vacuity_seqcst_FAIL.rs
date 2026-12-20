// expect: error error: assertion failed
// The SeqCst shim must not make `false` provable. Expected: the final assertion fails.
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use vstd::prelude::*;
use euhedral_weak_memory::thread_view::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;

verus! {

broadcast use group_view_history;

fn seqcst_then_false() {
    let (a, Tracked(mut pt), Tracked(mut vs), Ghost(_t)) = PAtomicWeakU64::new(0);
    let _ = a.store(1, Ordering::SeqCst, Tracked(&mut vs), Tracked(&mut pt));
    let (v, Ghost(_l)) = a.load(Ordering::SeqCst, Tracked(&mut vs), Tracked(&pt));
    let (_o, Ghost(_u1)) = a.fetch_or(4, Ordering::SeqCst, Tracked(&mut vs), Tracked(&mut pt));
    let (_c, Ghost(_u2)) = a.compare_exchange(v, 7, Ordering::SeqCst, Ordering::SeqCst,
        Tracked(&mut vs), Tracked(&mut pt));
    let (_s, Ghost(_u3)) = a.swap(9, Ordering::SeqCst, Tracked(&mut vs), Tracked(&mut pt));
    proof { assert(false); }
}

} // verus!
