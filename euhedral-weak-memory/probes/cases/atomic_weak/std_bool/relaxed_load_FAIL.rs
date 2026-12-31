// expect: error error: precondition not satisfied
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::std_bool::{
    _VERUS_VERIFIED_load_bool, _VERUS_VERIFIED_new_bool,
};
use vstd::prelude::*;

verus! {

fn a_relaxed_read_does_not_meet_the_acquire_contract() {
    let (atomic, (Tracked(point), Tracked(mut reader), _)) = _VERUS_VERIFIED_new_bool(false);
    let _ = _VERUS_VERIFIED_load_bool(&atomic, Ordering::Relaxed, Tracked(&mut reader), Tracked(&point));
}

} // verus!
