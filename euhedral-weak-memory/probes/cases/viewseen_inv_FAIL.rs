// expect: error error[E0277]: the trait bound `euhedral_weak_memory::thread_view::ViewSeen: euhedral_weak_memory::thread_view::Objective` is not satisfied
// A thread's view must not be stored in an atomic invariant. Expected: rejected.
use vstd::invariant::*;
use vstd::prelude::*;
use euhedral_weak_memory::thread_view::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;

verus! {

pub struct P;
impl InvariantPredicate<int, ViewSeen> for P {
    open spec fn inv(k: int, v: ViewSeen) -> bool { true }
}

proof fn publish(tracked vs: ViewSeen) {
    let tracked _i = ObjectiveInvariant::<int, ViewSeen, P>::new(0, vs, 0);
}

} // verus!
