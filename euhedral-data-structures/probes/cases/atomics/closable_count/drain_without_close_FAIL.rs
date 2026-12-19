// expect: error error: assertion failed
// A `count` given no close proves nothing about the close, even right after `is_closed` read true.
use euhedral_data_structures::atomics::{ClosableCount, CountMachine};
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

} // verus!

#[verus_verify]
#[verus_spec(
    requires
        c.wf(),
        c.count_ns() == 0,
        c.authority_ns() == 1,
        c.issuer_ns() == 2,
)]
fn drain(c: &ClosableCount) {
    proof_decl! {
        let tracked mut vs = ViewSeen::new();
        let tracked w: Option<CountMachine::closed_at>;
        let tracked state: (CountMachine::state_at, Option<CountMachine::closed_at>);
    }
    let closed = {
        proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None) => Tracked(w) }
        c.is_closed()
    };
    if closed {
        let _n = {
            proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None), Tracked(None) => Tracked(state) }
            c.count()
        };
        proof! { assert(state.0.element().1); }
    }
}
