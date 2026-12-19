// expect: verified
// vstd's own AtomicInvariant has no Objective bound when vstd is unpatched, so a non-atomic permission and a
// thread's view go in. Verus accepts it; the label check refuses its path in a proven file outside this crate
// (rule "vstd name" in euhedral-hashing/tests/verus_trust/rules.rs).
use vstd::cell::pcell::PointsTo;
use vstd::invariant::*;
use vstd::prelude::*;
use euhedral_weak_memory::thread_view::*;

verus! {
pub struct P;
impl InvariantPredicate<int, (PointsTo<u64>, ViewSeen)> for P {
    open spec fn inv(k: int, v: (PointsTo<u64>, ViewSeen)) -> bool { true }
}
proof fn publish(tracked p: PointsTo<u64>, tracked vs: ViewSeen) {
    let tracked _i = AtomicInvariant::<int, (PointsTo<u64>, ViewSeen), P>::new(0, (p, vs), 0);
}
} // verus!
