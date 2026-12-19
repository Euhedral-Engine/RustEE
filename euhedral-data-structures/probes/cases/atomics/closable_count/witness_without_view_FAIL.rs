// expect: error error: precondition not satisfied
// A close witness without the closer's view does not meet the precondition of the real `is_closed`.
use euhedral_data_structures::atomics::ClosableCount;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

fn witness_without_view(c: &ClosableCount)
    requires
        c.wf(),
{
    let tracked mut va = ViewSeen::new();
    let (Ghost(w), Tracked(tok)) = c.close_proved(Tracked(&mut va));
    let tracked mut vb = ViewSeen::new();
    let _ = c.is_closed_proved(Tracked(&mut vb), Ghost(Some(w)), Tracked(Some(&tok)));
}

} // verus!
