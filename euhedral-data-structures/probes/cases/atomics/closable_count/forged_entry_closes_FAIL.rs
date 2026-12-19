// expect: error error: precondition not satisfied
// `Leaving::add` takes the entry tokens with the entries, so a verified caller cannot add an entry it never made, keep
// its token back and close a nonempty count with it, then reach `assert(false)`.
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
#[verus_spec(
    requires
        c.wf(),
        c.count_ns() == 0,
        c.authority_ns() == 1,
        c.issuer_ns() == 2,
)]
fn proves_false(c: &ClosableCount) {
    proof_decl! {
        let tracked mut vs = ViewSeen::new();
        let tracked none = c.no_entries();
        let tracked mut handle: LeavingHandle;
        let tracked forged: CountMachine::entries_multiset;
        let tracked out: (
            CountMachine::state_at,
            Result<CountMachine::closed_if_empty, CountMachine::close_if_empty_rights>,
            Option<CountMachine::closed_at>,
        );
    }
    let leaving = {
        proof_with! { Ghost(3int) => Tracked(handle) }
        Leaving::new(c)
    };
    {
        proof_with! { Tracked(none), Tracked(&mut handle) }
        leaving.add(1)
    };
    {
        proof_with! { Tracked(&mut handle) => Tracked(forged) }
        leaving.keep()
    };
    let right = close_if_empty_right(c);
    let closed = {
        proof_with! { Tracked(&mut vs), Ghost(None), Tracked(None), Tracked(Some(&forged)), right => Tracked(out) }
        c.close_if_empty()
    };
    if closed {
        proof! { assert(false); }
    }
}
