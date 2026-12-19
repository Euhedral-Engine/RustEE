// expect: verified
// A verified caller with invariants of its own at the namespaces the plain constructor uses (0, 1 and 2) builds a
// count in other namespaces, opens its own invariants and calls the count's methods, each of which opens only the
// count's namespaces.
use euhedral_data_structures::atomics::{ClosableCount, CountMachine, Leaving, LeavingHandle};
use euhedral_weak_memory::thread_view::*;
use vstd::invariant::create_open_invariant_credit;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

verus! {

broadcast use {group_thread_view_axioms, vstd::multiset::group_multiset_axioms};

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
        c.count_ns() == 5,
        c.authority_ns() == 6,
        c.issuer_ns() == 7,
    opens_invariants [5int, 6int, 7int]
)]
fn use_count(c: &ClosableCount) {
    proof_decl! {
        let tracked mut vs = ViewSeen::new();
        let tracked first: (CountMachine::entries_multiset, CountMachine::joined);
        let tracked receipt: CountMachine::left;
        let tracked tok: CountMachine::closed_at;
    }
    let right = enter_right(c);
    let _ = {
        proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None), right => Tracked(first) }
        c.enter()
    };
    proof_decl! { let tracked one = first.0; }
    {
        proof_with! { Tracked(&mut vs), Tracked(one) => Tracked(receipt) }
        c.leave(1)
    };
    {
        proof_with! { Tracked(&mut vs) => Tracked(tok) }
        c.close()
    };
}

#[verus_verify]
fn caller() {
    proof_decl! {
        let tracked own0 = ObjectiveInvariant::<(), u64, Positive>::new((), 1u64, 0);
        let tracked own1 = ObjectiveInvariant::<(), u64, Positive>::new((), 1u64, 1);
        let tracked own2 = ObjectiveInvariant::<(), u64, Positive>::new((), 1u64, 2);
    }
    let c = {
        proof_with! { Ghost(5int), Ghost(6int), Ghost(7int) }
        ClosableCount::new()
    };
    verus_exec_expr! { open_own(Tracked(&own0)) };
    use_count(&c);
    verus_exec_expr! { open_own(Tracked(&own1)) };
    verus_exec_expr! { open_own(Tracked(&own2)) };
}
