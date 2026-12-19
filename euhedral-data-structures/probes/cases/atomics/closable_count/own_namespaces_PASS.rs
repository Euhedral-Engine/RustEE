// expect: verified
// A verified caller with invariants of its own at the namespaces the plain constructor uses (0, 1 and 2) builds a
// count in other namespaces, opens its own invariants and calls the count's proved methods, each of which opens only
// the count's namespaces.
use euhedral_data_structures::atomics::ClosableCount;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::*;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

verus! {

pub struct Positive;

impl InvariantPredicate<(), u64> for Positive {
    open spec fn inv(k: (), v: u64) -> bool {
        v > 0
    }
}

fn open_own(Tracked(own): Tracked<&ObjectiveInvariant<(), u64, Positive>>)
    opens_invariants [own.namespace()]
{
    open_atomic_invariant!(own.inner() => value => {
        assert(value > 0);
    });
}

fn use_count(c: &ClosableCount)
    requires
        c.wf(),
        c.count_ns() == 5,
        c.authority_ns() == 6,
        c.issuer_ns() == 7,
    opens_invariants [5int, 6int, 7int]
{
    let tracked mut vs = ViewSeen::new();
    let (_, Tracked(entry), _) = c.enter_proved(Tracked(&mut vs), Ghost(None), Tracked(None), c.enter_right());
    let _ = c.leave_proved(1, Tracked(&mut vs), Tracked(entry));
    let right = c.close_if_empty_right();
    let _ = c.close_if_empty_proved(Tracked(&mut vs), Tracked(None), Ghost(None), Tracked(None), right);
    let _ = c.close_proved(Tracked(&mut vs));
}

fn caller() {
    let tracked own0 = ObjectiveInvariant::<(), u64, Positive>::new((), 1u64, 0);
    let tracked own1 = ObjectiveInvariant::<(), u64, Positive>::new((), 1u64, 1);
    let tracked own2 = ObjectiveInvariant::<(), u64, Positive>::new((), 1u64, 2);
    let c = ClosableCount::new_proved(Ghost(5), Ghost(6), Ghost(7));
    open_own(Tracked(&own0));
    use_count(&c);
    open_own(Tracked(&own1));
    open_own(Tracked(&own2));
}

} // verus!
