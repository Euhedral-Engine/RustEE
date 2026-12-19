// expect: error error: possible invariant collision
// A caller that has its own invariant open at the count's namespace cannot call the count: the count would open that
// namespace a second time.
use euhedral_data_structures::atomics::ClosableCount;
use euhedral_weak_memory::thread_view::*;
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

fn nested(c: &ClosableCount, Tracked(own): Tracked<&LocalInvariant<(), u64, Positive>>)
    requires
        c.wf(),
        own.namespace() == c.count_ns(),
    opens_invariants any
{
    let tracked mut vs = ViewSeen::new();
    open_local_invariant!(own => value => {
        let _ = c.enter_proved(Tracked(&mut vs), Ghost(None), Tracked(None), c.enter_right());
    });
}

} // verus!
