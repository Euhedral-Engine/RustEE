// expect: error error: precondition not satisfied
// The plain `Leaving::add` takes entries on the caller's word, so a verified caller must not reach it: it would hold a
// token for an entry never made and could close a count with it, then reach `assert(false)`.
use euhedral_data_structures::atomics::{ClosableCount, Leaving};
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;

verus! {

fn proves_false() {
    let c = ClosableCount::new();
    let tracked mut vs = ViewSeen::new();
    let leaving = Leaving::new_proved(&c);
    leaving.add(1);
    let (n, Tracked(forged)) = leaving.keep_proved();
    if n > 0 {
        let right = c.close_if_empty_right();
        let (closed, _, _, _, _) =
            c.close_if_empty_proved(Tracked(&mut vs), Tracked(Some(&forged)), Ghost(None), Tracked(None), right);
        if closed {
            assert(false);
        }
    }
}

} // verus!
