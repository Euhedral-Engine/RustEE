// expect: error error: assertion failed
// A thread that has not seen the close (empty view, no witness) cannot conclude that the real count is closed.
use euhedral_data_structures::atomics::ClosableCount;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

fn unsynchronized_reader(c: &ClosableCount)
    requires
        c.wf(),
{
    let tracked mut va = ViewSeen::new();
    let (Ghost(w), Tracked(tok)) = c.close_proved(Tracked(&mut va));
    let tracked mut vb = ViewSeen::new();
    let (closed, _, _) = c.is_closed_proved(Tracked(&mut vb), Ghost(None), Tracked(None));
    assert(closed);
}

} // verus!
