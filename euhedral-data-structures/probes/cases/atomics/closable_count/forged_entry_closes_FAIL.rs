// expect: error error: precondition not satisfied
// The public `Leaving::add` takes the entry tokens with the entries, so a verified caller cannot add an entry it never
// made, keep its token back and close a nonempty count with it, then reach `assert(false)`.
use euhedral_data_structures::atomics::{ClosableCount, Leaving};
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;

#[verus_verify]
fn proves_false() {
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
        if n > 0 {
            let right = c.close_if_empty_right();
            let (closed, _, _, _, _) =
                c.close_if_empty_proved(Tracked(&mut vs), Tracked(Some(&forged)), Ghost(None), Tracked(None), right);
            if closed {
                assert(false);
            }
        }
    }}
}
