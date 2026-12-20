// expect: error error[E0277]: the trait bound `vstd::cell::pcell::PointsTo<u64>: euhedral_weak_memory::thread_view::Objective` is not satisfied
// A non-atomic cell permission must not go into an objective invariant. Expected: rejected.
use vstd::cell::pcell::PointsTo;
use vstd::invariant::*;
use vstd::prelude::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;

verus! {
pub struct P;
impl InvariantPredicate<int, PointsTo<u64>> for P {
    open spec fn inv(k: int, v: PointsTo<u64>) -> bool { true }
}
proof fn publish(tracked p: PointsTo<u64>) {
    let tracked _i = ObjectiveInvariant::<int, PointsTo<u64>, P>::new(0, p, 0);
}
} // verus!
