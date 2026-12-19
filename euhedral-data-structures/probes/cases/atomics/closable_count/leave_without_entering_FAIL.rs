// expect: error error: precondition not satisfied
// A verified caller cannot take off an entry it never entered: it has no token for it.
use euhedral_data_structures::atomics::ClosableCount;
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;

verus! {

fn leave_unentered(c: &ClosableCount)
    requires
        c.wf(),
{
    let tracked mut vs = ViewSeen::new();
    let tracked none = c.no_entries();
    let _ = c.leave_proved(1, Tracked(&mut vs), Tracked(none));
}

} // verus!
