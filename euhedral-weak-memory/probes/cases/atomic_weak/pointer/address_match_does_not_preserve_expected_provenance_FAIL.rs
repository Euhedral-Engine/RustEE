// expect: error error: assertion failed
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, PAtomicWeakPtr};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

fn cannot_replace_the_actual_pointer_with_the_expected_pointer(
    atomic: &PAtomicWeakPtr<u8>,
    expected: *mut u8,
    value: *mut u8,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(point): Tracked<&mut AtomicPointsTo<*mut u8>>,
)
    requires atomic.loc() == old(point).loc(),
{
    let (result, _) =
        atomic.compare_exchange_weak(expected, value, Ordering::AcqRel, Tracked(view), Tracked(point));
    if let Ok(previous) = result {
        assert(previous.addr() == expected.addr());
        assert(previous == expected);
    }
}

} // verus!
