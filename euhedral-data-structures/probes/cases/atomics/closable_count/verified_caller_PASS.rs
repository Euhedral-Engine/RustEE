// expect: verified
// A verified caller in another crate uses the count's public methods, passing their ghost inputs and taking their ghost
// outputs: it enters with a right to enter for each entry, leaves only what it entered (directly and through a guard) and closes the count if it is empty;
// a false result hands its right back unspent.
use euhedral_data_structures::atomics::{ClosableCount, CountMachine, Leaving};
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;

#[verus_verify]
fn round_trip() {
    let c = ClosableCount::new();
    proof_decl! {
        let tracked mut vs = ViewSeen::new();
        let tracked first: (CountMachine::entries, CountMachine::joined);
        let tracked second: (CountMachine::entries, CountMachine::joined);
        let tracked receipt: CountMachine::left;
        let tracked again: CountMachine::left;
        let tracked out: (
            CountMachine::state_at,
            Result<CountMachine::closed_if_empty, CountMachine::close_if_empty_rights>,
            Option<CountMachine::closed_at>,
        );
    }
    let right_first = c.enter_right();
    let _ = {
        proof_with! { Tracked(&mut vs), right_first => Tracked(first) }
        c.enter()
    };
    proof_decl! { let tracked one = first.0; }
    {
        proof_with! { Tracked(&mut vs), Tracked(one) => Tracked(receipt) }
        c.leave(1)
    };
    let right_second = c.enter_right();
    let _ = {
        proof_with! { Tracked(&mut vs), right_second => Tracked(second) }
        c.enter()
    };
    let leaving = {
        proof_with! { Ghost(3int) }
        Leaving::new(&c)
    };
    proof_decl! { let tracked two = second.0; }
    {
        proof_with! { Tracked(two) }
        leaving.add(1)
    };
    {
        proof_with! { Tracked(&mut vs) => Tracked(again) }
        leaving.leave_now()
    };
    let right = c.close_if_empty_right();
    let closed = {
        proof_with! { Tracked(&mut vs), right => Tracked(out) }
        c.close_if_empty()
    };
    proof! { assert(!closed ==> out.1 is Err); }
}
