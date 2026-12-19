// expect: error error: precondition not satisfied
// A count read proves a lower bound only for entries the reader has seen: a thread that did not make or see the entry
// cannot pass its token to `count`.
use euhedral_data_structures::atomics::{ClosableCount, CountMachine, Leaving, LeavingHandle};
use euhedral_weak_memory::thread_view::*;
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

verus! {

broadcast use {group_thread_view_axioms, vstd::multiset::group_multiset_axioms};

fn enter_right(c: &ClosableCount) -> (right: Tracked<CountMachine::enter_rights>)
    requires
        c.wf(),
    ensures
        right@.instance_id() == c.id(),
        right@.count() == 1,
    opens_invariants [c.issuer_ns()]
{
    let tracked credit = create_open_invariant_credit();
    Tracked(c.enter_right(credit))
}

} // verus!

#[verus_verify]
#[verus_spec(
    requires
        c.wf(),
        c.count_ns() == 0,
        c.authority_ns() == 1,
        c.issuer_ns() == 2,
)]
fn reads_unseen(c: &ClosableCount) {
    proof_decl! {
        let tracked mut va = ViewSeen::new();
        let tracked mut vb = ViewSeen::new();
        let tracked first: (CountMachine::entries_multiset, CountMachine::joined);
        let tracked state: (CountMachine::state_at, Option<CountMachine::closed_at>);
    }
    let right = enter_right(c);
    let _ = {
        proof_with! { Tracked(&mut va), Ghost(None), Tracked(None), right => Tracked(first) }
        c.enter()
    };
    proof_decl! { let tracked one = first.0; }
    let _ = {
        proof_with! { Tracked(&mut vb), Ghost(None), Tracked(None), Tracked(Some(&one)) => Tracked(state) }
        c.count()
    };
}
