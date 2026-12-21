// expect: verified
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, PAtomicWeakPtr, group_view_history};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

verus! {

struct AtLocation;

impl InvariantPredicate<CellId, AtomicPointsTo<*mut u8>> for AtLocation {
    closed spec fn inv(location: CellId, authority: AtomicPointsTo<*mut u8>) -> bool {
        authority.loc() == location
    }
}

type History = ObjectiveInvariant<CellId, AtomicPointsTo<*mut u8>, AtLocation>;

struct SharedPointer {
    raw: PAtomicWeakPtr<u8>,
    #[allow(dead_code, reason = "the authority is erased")]
    history: Tracked<History>,
}

fn require_send_sync<T: Send + Sync>() {}

#[allow(unused_variables, reason = "the history receipt is erased")]
fn shared_pointer_store(initial: *mut u8, next: *mut u8) {
    require_send_sync::<SharedPointer>();
    let (raw, Tracked(point), Tracked(mut view), _) = PAtomicWeakPtr::new(initial);
    let tracked inv = History::new(raw.loc(), point, 0);
    let shared = SharedPointer { raw, history: Tracked(inv) };
    open_atomic_invariant!(shared.history.borrow().inner() => authority => {
        let Ghost(write) = shared.raw.store(next, Ordering::Relaxed, Tracked(&mut view), Tracked(&mut authority));
        proof {
            broadcast use group_view_history;
            assert(write.order == Ordering::Relaxed);
            assert(authority.hist().get_value(write.timestamp) == Some(next));
        }
    });
}

} // verus!
