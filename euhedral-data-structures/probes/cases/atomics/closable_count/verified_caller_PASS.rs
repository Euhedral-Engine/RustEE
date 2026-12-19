// expect: verified
// A verified caller in another crate uses the count's public methods, passing their ghost inputs and taking their ghost
// outputs: it enters with a right to enter for each entry, reads a count no smaller than what it holds, leaves only what
// it entered (directly and through a guard, whose handle says exactly what it holds) and closes the count if it is
// empty; a false result hands its right back unspent.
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

fn close_if_empty_right(c: &ClosableCount) -> (right: Tracked<CountMachine::close_if_empty_rights>)
    requires
        c.wf(),
    ensures
        right@.instance_id() == c.id(),
        right@.count() == 1,
    opens_invariants [c.issuer_ns()]
{
    let tracked credit = create_open_invariant_credit();
    Tracked(c.close_if_empty_right(credit))
}

} // verus!

#[verus_verify]
fn round_trip() {
    let c = {
        proof_with! { Ghost(0int), Ghost(1int), Ghost(2int) }
        ClosableCount::new()
    };
    proof_decl! {
        let tracked mut vs = ViewSeen::new();
        let tracked first: (CountMachine::entries_multiset, CountMachine::joined);
        let tracked second: (CountMachine::entries_multiset, CountMachine::joined);
        let tracked receipt: CountMachine::left;
        let tracked again: CountMachine::left;
        let tracked kept: CountMachine::entries_multiset;
        let tracked mut handle: LeavingHandle;
        let tracked state: (CountMachine::state_at, Option<CountMachine::closed_at>);
        let tracked later: (CountMachine::state_at, Option<CountMachine::closed_at>);
        let tracked out: (
            CountMachine::state_at,
            Result<CountMachine::closed_if_empty, CountMachine::close_if_empty_rights>,
            Option<CountMachine::closed_at>,
        );
    }
    let right = enter_right(&c);
    let _ = {
        proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None), right => Tracked(first) }
        c.enter()
    };
    proof_decl! { let tracked one = first.0; }
    let n = {
        proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None), Tracked(Some(&one)) => Tracked(state) }
        c.count()
    };
    proof! { assert(n >= 1); }
    {
        proof_with! { Tracked(&mut vs), Tracked(one) => Tracked(receipt) }
        c.leave(1)
    };
    let right = enter_right(&c);
    let _ = {
        proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None), right => Tracked(second) }
        c.enter()
    };
    let leaving = {
        proof_with! { Ghost(3int) => Tracked(handle) }
        Leaving::new(&c)
    };
    proof_decl! { let tracked two = second.0; }
    {
        proof_with! { Tracked(two), Tracked(&mut handle) }
        leaving.add(1)
    };
    let held = {
        proof_with! { Tracked(&mut handle) }
        leaving.held()
    };
    proof! { assert(held == 1); }
    {
        proof_with! { Tracked(&mut handle) => Tracked(kept) }
        leaving.keep()
    };
    let n = {
        proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None), Tracked(Some(&kept)) => Tracked(later) }
        c.count()
    };
    proof! { assert(n >= 1); }
    {
        proof_with! { Tracked(kept), Tracked(&mut handle) }
        leaving.add(1)
    };
    {
        proof_with! { Tracked(&mut vs), Tracked(&mut handle) => Tracked(again) }
        leaving.leave_now()
    };
    proof! { assert(again.count() == 1); }
    let right = close_if_empty_right(&c);
    let closed = {
        proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None), Tracked(None), right => Tracked(out) }
        c.close_if_empty()
    };
    proof! { assert(!closed ==> out.1 is Err); }
}
