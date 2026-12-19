// expect: verified
// A verified caller with an invariant of its own open, in another namespace, calls each of the count's and the
// guard's methods but the count's constructor: each one is `no_unwind` and opens only the namespaces it names.
use euhedral_data_structures::atomics::{ClosableCount, CountMachine, Leaving, LeavingHandle};
use euhedral_weak_memory::thread_view::*;
use vstd::invariant::create_open_invariant_credit;
use vstd::invariant::{InvariantPredicate, LocalInvariant};
use vstd::open_local_invariant;
use vstd::prelude::*;

verus! {

broadcast use {group_thread_view_axioms, vstd::multiset::group_multiset_axioms};

pub struct Positive;

impl InvariantPredicate<(), u64> for Positive {
    open spec fn inv(k: (), v: u64) -> bool {
        v > 0
    }
}

fn enter_right(c: &ClosableCount) -> (right: Tracked<CountMachine::enter_rights>)
    requires
        c.wf(),
    ensures
        right@.instance_id() == c.id(),
        right@.count() == 1,
    opens_invariants [c.issuer_ns()]
    no_unwind
{
    let tracked credit = create_open_invariant_credit();
    Tracked(c.enter_right(credit))
}

fn close_if_empty_right(c: &ClosableCount) -> (right: Tracked<CountMachine::close_if_empty_rights>)
    requires
        c.wf(),
    ensures
        right@.instance_id() == c.id(),
        right@.count() == 1,
    opens_invariants [c.issuer_ns()]
    no_unwind
{
    let tracked credit = create_open_invariant_credit();
    Tracked(c.close_if_empty_right(credit))
}

} // verus!

#[verus_verify]
#[verus_spec(
    requires
        c.wf(),
        c.count_ns() == 0,
        c.authority_ns() == 1,
        c.issuer_ns() == 2,
    opens_invariants [0int, 1int, 2int, 3int]
    no_unwind
)]
fn use_all(c: &ClosableCount) {
    proof_decl! {
        let tracked mut vs = ViewSeen::new();
        let tracked first: (CountMachine::entries_multiset, CountMachine::joined);
        let tracked second: (CountMachine::entries_multiset, CountMachine::joined);
        let tracked receipt: CountMachine::left;
        let tracked again: CountMachine::left;
        let tracked kept: CountMachine::entries_multiset;
        let tracked mut handle: LeavingHandle;
        let tracked state: (CountMachine::state_at, Option<CountMachine::closed_at>);
        let tracked tok: CountMachine::closed_at;
        let tracked seen: Option<CountMachine::closed_at>;
        let tracked out: (
            CountMachine::state_at,
            Result<CountMachine::closed_if_empty, CountMachine::close_if_empty_rights>,
            Option<CountMachine::closed_at>,
        );
    }
        {
            let r1 = enter_right(c);
            let r2 = enter_right(c);
            let r3 = close_if_empty_right(c);
            let leaving = {
                proof_with! { Ghost(3int) => Tracked(handle) }
                Leaving::new(c)
            };
            let _ = {
                proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None), r1 => Tracked(first) }
                c.enter()
            };
            {
                proof_with! { Tracked(&mut vs), Tracked(first.0) => Tracked(receipt) }
                c.leave(1)
            };
            let _ = {
                proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None), r2 => Tracked(second) }
                c.enter()
            };
            {
                proof_with! { Tracked(second.0), Tracked(&mut handle) }
                leaving.add(1)
            };
            let _ = {
                proof_with! { Tracked(&mut handle) }
                leaving.held()
            };
            {
                proof_with! { Tracked(&mut handle) => Tracked(kept) }
                leaving.keep()
            };
            let _ = {
                proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None), Tracked(Some(&kept)) => Tracked(state) }
                c.count()
            };
            {
                proof_with! { Tracked(kept), Tracked(&mut handle) }
                leaving.add(1)
            };
            {
                proof_with! { Tracked(&mut vs), Tracked(&mut handle) => Tracked(again) }
                leaving.leave_now()
            };
            let _ = {
                proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None), Tracked(None), r3 => Tracked(out) }
                c.close_if_empty()
            };
            {
                proof_with! { Tracked(&mut vs) => Tracked(tok) }
                c.close()
            };
            let _ = {
                proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None) => Tracked(seen) }
                c.is_closed()
            };
    }
}

verus! {

fn nested(c: &ClosableCount, Tracked(own): Tracked<&LocalInvariant<(), u64, Positive>>)
    requires
        c.wf(),
        c.count_ns() == 0,
        c.authority_ns() == 1,
        c.issuer_ns() == 2,
        own.namespace() == 9,
    opens_invariants any
{
    open_local_invariant!(own => value => {
        use_all(c);
    });
}

} // verus!
