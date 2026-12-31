// expect: error error: precondition not satisfied
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::std_bool::{
    _VERUS_VERIFIED_load_bool, _VERUS_VERIFIED_new_bool,
};
use vstd::prelude::*;

verus! {

fn an_equal_value_does_not_identify_a_location() {
    let (atomic, _) = _VERUS_VERIFIED_new_bool(true);
    let (_, (Tracked(point), Tracked(mut reader), _)) = _VERUS_VERIFIED_new_bool(true);
    let _ = _VERUS_VERIFIED_load_bool(&atomic, Ordering::Acquire, Tracked(&mut reader), Tracked(&point));
}

} // verus!
