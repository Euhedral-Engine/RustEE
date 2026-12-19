// expect: error error: precondition not satisfied
// A close witness without the closer's view does not meet the precondition of `is_closed`.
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
fn witness_without_view(c: &ClosableCount) {
    proof_decl! {
        let tracked mut va = ViewSeen::new();
        let tracked mut vb = ViewSeen::new();
        let tracked tok: CountMachine::closed_at;
        let tracked seen: Option<CountMachine::closed_at>;
    }
    {
        proof_with! { Tracked(&mut va) => Tracked(tok) }
        c.close()
    };
    let _ = {
        proof_with! { Tracked(&mut vb), Ghost(Some(tok.element())), Tracked(Some(&tok)) => Tracked(seen) }
        c.is_closed()
    };
}
