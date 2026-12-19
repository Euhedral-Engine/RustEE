// expect: error error: assertion failed
// The real count's specification does not prove false after a close.
use euhedral_data_structures::atomics::ClosableCount;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

fn no_false(c: &ClosableCount)
    requires
        c.wf(),
{
    let tracked mut va = ViewSeen::new();
    let (Ghost(w), Tracked(tok)) = c.close_proved(Tracked(&mut va));
    let (closed, _, _) = c.is_closed_proved(Tracked(&mut va), Ghost(Some(w)), Tracked(Some(&tok)));
    assert(false);
}

} // verus!
