// expect: error error: precondition not satisfied
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{PAtomicWeakPtr, group_view_history};
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use vstd::prelude::*;

verus! {

/// Keep every message, including the relaxed clear, but discard the
/// clearing thread's full view before trying to certify the vacancy.
fn messages_alone_cannot_order_a_relaxed_clear(full: *mut u8, empty: *mut u8) {
    broadcast use {group_view_history, group_thread_view_axioms};
    let (slot, Tracked(mut point), Tracked(mut view), Ghost(first)) = PAtomicWeakPtr::new(full);
    let ghost initial = point;
    let tracked start = view;
    let Ghost(clear) = slot.store(empty, Ordering::Relaxed, Tracked(&mut view), Tracked(&mut point));
    proof {
        let messages = start@.join(clear.message_view);
        initial.covers_initial(first, full, start@, start@);
        assert(first < clear.timestamp);
        initial.preserves_prefix(point, first, start@, empty, clear.timestamp, clear.message_view);
        assert(point.writer_view(clear.timestamp) == view@);
        assert forall |t: nat| #[trigger] point.hist().contains_timestamp(t) implies
            messages.contains(point.hist().thread_view(t)) by {
            if t != clear.timestamp {
                assert(initial.hist().contains_timestamp(t));
                assert(t == first);
            }
        }
        assert forall |t: nat| #[trigger] point.hist().contains_timestamp(t) && first < t
            implies t == clear.timestamp by {
            if t != clear.timestamp {
                assert(initial.hist().contains_timestamp(t));
            }
        }
        point.covers_next(first, start@, clear.timestamp, messages);
    }
}

} // verus!
