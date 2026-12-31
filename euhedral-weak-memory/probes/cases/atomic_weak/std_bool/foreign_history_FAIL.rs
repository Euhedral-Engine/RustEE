// expect: error error: precondition not satisfied
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::std_bool::{load_bool, new_bool};
use vstd::prelude::*;

verus! {

fn an_equal_value_does_not_identify_a_location() {
    let (atomic, _) = new_bool(true);
    let (_, (Tracked(point), Tracked(mut reader), _)) = new_bool(true);
    let _ = load_bool(&atomic, Ordering::Acquire, Tracked(&mut reader), Tracked(&point));
}

} // verus!
