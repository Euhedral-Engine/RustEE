// expect: error error: precondition not satisfied
// A verified caller cannot add an entry to a guard without its token, so it cannot keep a token back and leave an
// entry it never entered.
use euhedral_data_structures::atomics::{ClosableCount, Leaving};
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;

#[verus_verify]
fn leaves_unentered() {
    let c = ClosableCount::new();
    proof_decl! {
        let tracked mut vs = ViewSeen::new();
        let tracked none = c.no_entries();
    }
    let leaving = verus_exec_expr! { Leaving::new_proved(&c, Ghost(3)) };
    {
        proof_with! { Tracked(none) }
        leaving.add(1)
    };
    verus_exec_expr! {{
        let (n, Tracked(forged)) = leaving.keep_proved();
        let _ = c.leave_proved(n, Tracked(&mut vs), Tracked(forged));
    }}
}
