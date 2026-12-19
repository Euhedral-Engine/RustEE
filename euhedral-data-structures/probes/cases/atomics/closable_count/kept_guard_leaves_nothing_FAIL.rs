// expect: error error: assertion failed
// After `keep`, the guard's handle holds nothing, so leaving through the guard gives back no entry.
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
fn leaves_after_keep(c: &ClosableCount) {
    proof_decl! {
        let tracked mut vs = ViewSeen::new();
        let tracked first: (CountMachine::entries_multiset, CountMachine::joined);
        let tracked mut handle: LeavingHandle;
        let tracked kept: CountMachine::entries_multiset;
        let tracked receipt: CountMachine::left;
    }
    let right = enter_right(c);
    let _ = {
        proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None), right => Tracked(first) }
        c.enter()
    };
    let leaving = {
        proof_with! { Ghost(3int) => Tracked(handle) }
        Leaving::new(c)
    };
    proof_decl! { let tracked one = first.0; }
    {
        proof_with! { Tracked(one), Tracked(&mut handle) }
        leaving.add(1)
    };
    {
        proof_with! { Tracked(&mut handle) => Tracked(kept) }
        leaving.keep()
    };
    {
        proof_with! { Tracked(&mut vs), Tracked(&mut handle) => Tracked(receipt) }
        leaving.leave_now()
    };
    proof! { assert(receipt.count() == 1); }
}
