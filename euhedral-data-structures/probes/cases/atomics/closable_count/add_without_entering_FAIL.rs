// expect: error error: precondition not satisfied
// A verified caller cannot hand a guard an entry it never entered.
use euhedral_data_structures::atomics::{ClosableCount, CountMachine, Leaving, LeavingHandle};
use euhedral_weak_memory::thread_view::*;
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

verus! {

broadcast use {group_thread_view_axioms, vstd::multiset::group_multiset_axioms};

} // verus!

#[verus_verify]
#[verus_spec(
    requires
        c.wf(),
        c.count_ns() == 0,
        c.authority_ns() == 1,
        c.issuer_ns() == 2,
)]
fn add_unentered(c: &ClosableCount) {
    proof_decl! {
        let tracked none = c.no_entries();
        let tracked mut handle: LeavingHandle;
    }
    let leaving = {
        proof_with! { Ghost(3int) => Tracked(handle) }
        Leaving::new(c)
    };
    {
        proof_with! { Tracked(none), Tracked(&mut handle) }
        leaving.add(1)
    };
    {
        proof_with! { Tracked(&mut handle) }
        leaving.keep()
    };
}
