// expect: verified
// An objective invariant opens through `inner()` from client code, with the proof statements in its body checked.
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

verus! {

pub struct Pred;

impl InvariantPredicate<(), u64> for Pred {
    open spec fn inv(k: (), v: u64) -> bool {
        v < 10
    }
}

fn use_it(i: &Tracked<ObjectiveInvariant<(), u64, Pred>>)
{
    open_atomic_invariant!(i.borrow().inner() => g => {
        proof {
            assert(g < 10);
        }
    });
}

} // verus!
