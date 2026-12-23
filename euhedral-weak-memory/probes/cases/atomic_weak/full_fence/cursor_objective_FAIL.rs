// expect: error error[E0277]: the trait bound `vstd::thread::IsThread: euhedral_weak_memory::thread_view::Objective` is not satisfied in `euhedral_weak_memory::atomic_weak::full_fence::LocalOrder`
use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;
use euhedral_weak_memory::thread_view::Objective;
use vstd::prelude::*;

verus! {

fn require_objective<T: Objective>() {}

fn cursor_cannot_enter_objective_storage() {
    require_objective::<LocalOrder>();
}

} // verus!
