// expect: error error[E0277]: `vstd::thread::IsThread` cannot be sent between threads safely
use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;
use vstd::prelude::*;

verus! {

fn require_send<T: Send>() {}

fn cursor_cannot_move_to_another_thread() {
    require_send::<LocalOrder>();
}

} // verus!
