// expect: verified
// A verified caller with an invariant of its own open, in another namespace, calls each of the count's and the
// guard's proved methods but the count's constructor: each one is `no_unwind` and opens only the namespaces it names.
use euhedral_data_structures::atomics::{ClosableCount, Leaving};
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

fn nested(Tracked(own): Tracked<&LocalInvariant<(), u64, Positive>>)
    requires
        own.namespace() == 9,
    opens_invariants any
{
    let tracked mut vs = ViewSeen::new();
    let c = ClosableCount::new_proved(Ghost(0), Ghost(1), Ghost(2));
    open_local_invariant!(own => value => {
        let leaving = Leaving::new_proved(&c, Ghost(3));
        let (_, Tracked(first), _) = c.enter_proved(Tracked(&mut vs), Ghost(None), Tracked(None), c.enter_right());
        let _ = c.leave_proved(1, Tracked(&mut vs), Tracked(first));
        let (_, Tracked(second), _) = c.enter_proved(Tracked(&mut vs), Ghost(None), Tracked(None), c.enter_right());
        leaving.add_proved(1, Tracked(second));
        let _ = leaving.held_proved();
        let _ = leaving.leave_now_proved(Tracked(&mut vs));
        let (_, Tracked(third), _) = c.enter_proved(Tracked(&mut vs), Ghost(None), Tracked(None), c.enter_right());
        leaving.add_proved(1, Tracked(third));
        let (n, Tracked(kept)) = leaving.keep_proved();
        let _ = c.leave_proved(n, Tracked(&mut vs), Tracked(kept));
        let _ = c.count_proved(Tracked(&mut vs));
        let right = c.close_if_empty_right();
        let _ = c.close_if_empty_proved(Tracked(&mut vs), Tracked(None), Ghost(None), Tracked(None), right);
        let _ = c.is_closed_proved(Tracked(&mut vs), Ghost(None), Tracked(None));
        let _ = c.close_proved(Tracked(&mut vs));
    });
}

} // verus!
