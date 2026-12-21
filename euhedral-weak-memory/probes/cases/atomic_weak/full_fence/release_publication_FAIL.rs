// expect: error error: assertion failed
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::full_fence::*;
use euhedral_weak_memory::atomic_weak::PAtomicWeakBool;
use vstd::prelude::*;

verus! {

fn release_publication_has_no_sc_write() {
    let (flag, Tracked(mut points_to), Tracked(mut view), _) = PAtomicWeakBool::new(false);
    let mut order = LocalOrder::begin();
    let (Ghost(store), Ghost(publication), _) = flag.store_event(
        true, Ordering::Release, &mut order, Tracked(&mut view), Tracked(&mut points_to),
    );
    assert(publication.kind() == (EventKind::Write {
        location: flag.loc(), timestamp: store.timestamp, seq_cst: true,
    }));
}

} // verus!
