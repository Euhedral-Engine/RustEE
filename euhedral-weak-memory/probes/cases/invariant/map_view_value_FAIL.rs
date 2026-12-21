// expect: error error[E0277]: the trait bound `euhedral_weak_memory::thread_view::ViewSeen: euhedral_weak_memory::thread_view::Objective` is not satisfied
// A tracked map does not make a thread's view objective by storing it as a value.
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;

verus! {

type Journal = Map<nat, ViewSeen>;

pub struct Pred;

impl InvariantPredicate<(), Journal> for Pred {
    open spec fn inv(_: (), _: Journal) -> bool { true }
}

proof fn publish(tracked entries: Journal) {
    let tracked _shared = ObjectiveInvariant::<(), Journal, Pred>::new((), entries, 0);
}

} // verus!
