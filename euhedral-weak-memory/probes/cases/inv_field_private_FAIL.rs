// expect: error error[E0616]: field `inv` of struct `euhedral_weak_memory::invariant::ObjectiveInvariant` is private
// The vstd invariant inside an ObjectiveInvariant is private: only `inner()` reaches it.
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::Objective;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;

verus! {

proof fn reach_inside<K, V: Objective, P: InvariantPredicate<K, V>>(tracked i: ObjectiveInvariant<K, V, P>) {
    let tracked _raw = i.inv;
}

} // verus!
