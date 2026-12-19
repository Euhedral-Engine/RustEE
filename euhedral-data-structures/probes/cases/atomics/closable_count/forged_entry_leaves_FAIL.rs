// expect: error error: precondition not satisfied
// A verified caller cannot add an entry to a guard without its token, so it cannot keep a token back and leave an
// entry it never entered.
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
fn leaves_unentered(c: &ClosableCount) {
    proof_decl! {
        let tracked mut vs = ViewSeen::new();
        let tracked none = c.no_entries();
        let tracked mut handle: LeavingHandle;
        let tracked forged: CountMachine::entries_multiset;
        let tracked receipt: CountMachine::left;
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
        proof_with! { Tracked(&mut handle) => Tracked(forged) }
        leaving.keep()
    };
    {
        proof_with! { Tracked(&mut vs), Tracked(forged) => Tracked(receipt) }
        c.leave(1)
    };
}
