// expect: error error: assertion failed
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::full_fence::*;
use euhedral_weak_memory::atomic_weak::PAtomicWeakBool;
use vstd::prelude::*;

verus! {

fn distinct_cursors_do_not_link_events() {
    let (flag, Tracked(mut points_to), Tracked(mut view), _) = PAtomicWeakBool::new(false);
    let mut publication_order = LocalOrder::begin();
    let mut claim_order = LocalOrder::begin();
    let (_, Ghost(publication), _) = flag.store_event(
        true, Ordering::SeqCst, &mut publication_order, Tracked(&mut view), Tracked(&mut points_to),
    );
    let (_, _, Ghost(claim), _) = flag.compare_exchange_sc_event(
        false, true, &mut claim_order, Tracked(&mut view), Tracked(&mut points_to),
    );
    assert(sequenced_before(publication, claim));
}

} // verus!
