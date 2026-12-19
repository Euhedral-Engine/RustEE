// expect: error error: precondition not satisfied
// The count's invariants need namespaces of their own: one count cannot open the same namespace twice.
use euhedral_data_structures::atomics::{ClosableCount, CountMachine, Leaving, LeavingHandle};
use euhedral_weak_memory::thread_view::*;
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

verus! {

broadcast use {group_thread_view_axioms, vstd::multiset::group_multiset_axioms};

} // verus!

#[verus_verify]
fn same_namespace() {
    let _ = {
        proof_with! { Ghost(5int), Ghost(5int), Ghost(6int) }
        ClosableCount::new()
    };
}
