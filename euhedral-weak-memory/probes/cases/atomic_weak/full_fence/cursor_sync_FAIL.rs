// expect: error error[E0277]: `vstd::thread::IsThread` cannot be shared between threads safely
use euhedral_weak_memory::atomic_weak::full_fence::LocalOrder;
use vstd::prelude::*;

verus! {

fn require_sync<T: Sync>() {}

fn cursor_cannot_be_shared_with_another_thread() {
    require_sync::<LocalOrder>();
}

} // verus!
