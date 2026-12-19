// expect: error error: precondition not satisfied
// `leave` takes the entry tokens with the entries, so a verified caller cannot leave an entry it holds no token for.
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
fn plain_leave_unentered(c: &ClosableCount) {
    proof_decl! {
        let tracked mut vs = ViewSeen::new();
        let tracked none = c.no_entries();
        let tracked receipt: CountMachine::left;
    }
    {
        proof_with! { Tracked(&mut vs), Tracked(none) => Tracked(receipt) }
        c.leave(2)
    };
}
