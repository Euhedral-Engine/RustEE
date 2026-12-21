// expect: error error: assertion failed
use euhedral_weak_memory::atomic_weak::full_fence::*;
use euhedral_weak_memory::atomic_weak::PAtomicWeakBool;
use vstd::prelude::*;

verus! {

fn failed_claim_cannot_publish() {
    let (flag, Tracked(mut points_to), Tracked(mut view), _) = PAtomicWeakBool::new(true);
    let mut order = LocalOrder::begin();
    let (result, _, Ghost(attempt), _) = flag.compare_exchange_sc_event(
        false, true, &mut order, Tracked(&mut view), Tracked(&mut points_to),
    );
    if result.is_err() {
        assert(attempt.kind() is Write);
    }
}

} // verus!
