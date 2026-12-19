// expect: error error: precondition not satisfied
// The plain `leave` takes entries on the caller's word, so a verified caller cannot call it.
use euhedral_data_structures::atomics::ClosableCount;
use vstd::prelude::*;

verus! {

fn plain_leave_unentered(c: &ClosableCount)
    requires
        c.wf(),
{
    c.leave(1);
}

} // verus!
