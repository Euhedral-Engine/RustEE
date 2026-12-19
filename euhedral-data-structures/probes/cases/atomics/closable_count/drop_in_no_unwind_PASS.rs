// expect: verified
// Verus does not check another crate's unverified `Drop`: a `no_unwind` caller here may let a guard fall out of scope,
// which in the count's own crate is refused ("this may drop a `Leaving<'_>`, whose `Drop` impl is not verified, in a
// `no_unwind` function"). It stays sound because only the count's own methods open its invariants, and none of them
// holds a guard. If Verus starts checking this, the case fails and the guard's notes need a look.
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
    no_unwind
)]
fn drops_guard(c: &ClosableCount) {
    proof_decl! { let tracked handle: LeavingHandle; }
    let _leaving = {
        proof_with! { Ghost(3int) => Tracked(handle) }
        Leaving::new(c)
    };
}
