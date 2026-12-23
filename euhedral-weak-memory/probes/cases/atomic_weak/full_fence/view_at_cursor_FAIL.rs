// expect: error error: cannot move from exec place (`local`) in non-executable context
use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;
use euhedral_weak_memory::thread_view::ViewAt;
use vstd::prelude::*;

verus! {

fn cursor_cannot_enter_view_at() {
    let local = LocalOrder::begin();
    proof {
        let tracked _frozen = ViewAt::new(local);
    }
}

} // verus!
