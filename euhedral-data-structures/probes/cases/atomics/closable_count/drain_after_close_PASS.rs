// expect: verified
// The drain of promise 3: a reader that saw the count closed passes that close to `count`, which then reads a closed
// state, so a count of zero means every entry was gone at a point after the close.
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
        proof_decl! { let tracked seen = w.tracked_unwrap(); }
        let n = {
            proof_with! { Tracked(&mut vs), Ghost(Some(seen.element())), Tracked(Some(&seen)), Tracked(None) => Tracked(state) }
            c.count()
        };
        proof! {
            assert(state.0.instance_id() == c.id());
            assert(state.0.element().1);
            assert(n == 0 ==> state.0.element().2 == 0);
        }
    }
}
