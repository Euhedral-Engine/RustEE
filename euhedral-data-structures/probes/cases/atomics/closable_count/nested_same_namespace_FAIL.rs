// expect: error error: possible invariant collision
// A caller that has its own invariant open at the count's namespace cannot call the count: the count would open that
// namespace a second time.
use euhedral_data_structures::atomics::{ClosableCount, CountMachine, Leaving, LeavingHandle};
use euhedral_weak_memory::thread_view::*;
use vstd::invariant::create_open_invariant_credit;
use vstd::invariant::{InvariantPredicate, LocalInvariant};
use vstd::open_local_invariant;
use vstd::prelude::*;

verus! {

pub struct Positive;

impl InvariantPredicate<(), u64> for Positive {
    open spec fn inv(k: (), v: u64) -> bool {
        v > 0
    }
}

} // verus!

#[verus_verify]
#[verus_spec(
    requires
        c.wf(),
    opens_invariants [c.count_ns()]
    no_unwind
)]
fn read_closed(c: &ClosableCount) {
    proof_decl! {
        let tracked mut vs = ViewSeen::new();
        let tracked seen: Option<CountMachine::closed_at>;
    }
    let _ = {
        proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None) => Tracked(seen) }
        c.is_closed()
    };
}

verus! {

fn nested(c: &ClosableCount, Tracked(own): Tracked<&LocalInvariant<(), u64, Positive>>)
    requires
        c.wf(),
        own.namespace() == c.count_ns(),
    opens_invariants any
{
    open_local_invariant!(own => value => {
        read_closed(c);
    });
}

} // verus!
