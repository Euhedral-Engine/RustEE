// expect: error error: assertion failed
// The weak-memory axioms must not make `false` provable after ordinary use.
// Expected: the final assertion fails.
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use vstd::prelude::*;
use euhedral_weak_memory::thread_view::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;

verus! {

broadcast use group_view_history;

fn use_then_false() {
    let (a, Tracked(mut pt), Tracked(mut vs), Ghost(_t)) = PAtomicWeakU64::new(0);
    let _ = a.store(1, Ordering::Release, Tracked(&mut vs), Tracked(&mut pt));
    let (v, Ghost(_ld)) = a.load(Ordering::Acquire, Tracked(&mut vs), Tracked(&pt));
    let (_r, Ghost(_up)) = a.compare_exchange(v, 7, Ordering::AcqRel, Ordering::Acquire,
        Tracked(&mut vs), Tracked(&mut pt));
    let tracked (va, vs2) = ViewAt::new(5u64);
    proof {
        let tracked vs3 = vs.join(vs2);
        let tracked _x = va.into_inner(vs3);
        assert(false);
    }
}

} // verus!
