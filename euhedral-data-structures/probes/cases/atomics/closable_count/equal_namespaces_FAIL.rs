// expect: error error: precondition not satisfied
// The count's invariants need namespaces of their own: one count cannot open the same namespace twice.
use euhedral_data_structures::atomics::ClosableCount;
use vstd::prelude::*;

verus! {

fn same_namespace() {
    let _ = ClosableCount::new_proved(Ghost(5), Ghost(5), Ghost(6));
}

} // verus!
