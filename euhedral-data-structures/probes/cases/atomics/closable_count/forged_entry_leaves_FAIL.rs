// expect: error error: precondition not satisfied
// A token kept back from the plain `Leaving::add` would let a verified caller leave an entry it never entered.
use euhedral_data_structures::atomics::{ClosableCount, Leaving};
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;

verus! {

fn leaves_unentered(c: &ClosableCount)
    requires
        c.wf(),
{
    let tracked mut vs = ViewSeen::new();
    let leaving = Leaving::new_proved(c);
    leaving.add(1);
    let (n, Tracked(forged)) = leaving.keep_proved();
    let _ = c.leave_proved(n, Tracked(&mut vs), Tracked(forged));
}

} // verus!
