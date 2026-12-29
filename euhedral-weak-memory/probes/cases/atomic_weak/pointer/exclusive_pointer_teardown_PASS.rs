// expect: verified
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, LocalOrder};
use euhedral_weak_memory::atomic_weak::{PAtomicWeakPtr, group_view_history};
use vstd::prelude::*;

verus! {

#[allow(unused_variables, reason = "the proof receipts are erased in native code")]
fn ordered_pointer_teardown(first: *mut u8, latest: *mut u8) {
    broadcast use group_view_history;
    let (mut atomic, Tracked(mut point), Tracked(mut view), Ghost(initial)) = PAtomicWeakPtr::new(first);
    let mut order = LocalOrder::begin();
    let (before, Ghost(swap), Ghost(write), _) =
        atomic.swap_ordered::<true>(latest, &mut order, Tracked(&mut view), Tracked(&mut point));
    assert(before == first);
    assert(swap.load_timestamp == initial);
    let ghost tip = initial + 1;
    assert(write.unwrap().kind() == (EventKind::Write { location: atomic.loc(), timestamp: tip, seq_cst: true }));
    let (current, Ghost(read), Ghost(load), _) =
        atomic.load_ordered::<false>(&mut order, Tracked(&mut view), Tracked(&point));
    assert(load.is_none());
    assert(read.timestamp == tip);
    assert(current == latest);
    let ghost message = point.hist().thread_view(tip);
    let (contents, Tracked(seen)) = atomic.read_for_drop(Tracked(point), Ghost(tip));
    assert(contents == latest);
    assert(seen@.contains(message));
}

} // verus!
