// expect: error error: precondition not satisfied
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::std_bool::{
    _VERUS_VERIFIED_new_bool, _VERUS_VERIFIED_store_bool,
};
use vstd::prelude::*;

verus! {

fn a_relaxed_write_does_not_meet_the_release_contract() {
    let (atomic, (Tracked(mut point), Tracked(mut writer), _)) = _VERUS_VERIFIED_new_bool(false);
    let _ = _VERUS_VERIFIED_store_bool(&atomic, true, Ordering::Relaxed, Tracked(&mut writer), Tracked(&mut point));
}

} // verus!
