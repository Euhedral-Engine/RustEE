// expect: error error: precondition not satisfied
use euhedral_weak_memory::atomic_weak::PAtomicWeakPtr;
use vstd::prelude::*;

verus! {

fn cannot_read_a_nonexistent_write(value: *mut u8) {
    let (mut atomic, point, _, Ghost(initial)) = PAtomicWeakPtr::new(value);
    atomic.read_for_drop(point, Ghost(initial + 1));
}

} // verus!
