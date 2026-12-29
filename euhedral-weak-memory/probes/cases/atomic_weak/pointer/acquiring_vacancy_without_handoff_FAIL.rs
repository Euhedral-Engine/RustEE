// expect: error error: assertion failed
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{PAtomicWeakPtr, group_view_history};
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use vstd::prelude::*;

verus! {

/// An Acquire that reads a relaxed clear learns its message. It cannot
/// replace the consumer handoff that carries the clearing thread's view.
fn acquiring_the_vacancy_does_not_import_its_writer(full: *mut u8, empty: *mut u8) {
    broadcast use {group_view_history, group_thread_view_axioms};
    let (slot, Tracked(mut point), Tracked(mut owner), Ghost(first)) = PAtomicWeakPtr::new(full);
    let ghost initial = point;
    let tracked start = owner;
    let Ghost(clear) = slot.store(empty, Ordering::Relaxed, Tracked(&mut owner), Tracked(&mut point));
    let tracked mut reader = start.join(owner.weaken(clear.message_view));
    let (_, Ghost(read)) = slot.load(Ordering::Acquire, Tracked(&mut reader), Tracked(&point));
    proof {
        assert(first < clear.timestamp);
        point.get_timestamp_monotonic(start@.join(clear.message_view), clear.message_view);
        assert(read.timestamp == clear.timestamp) by {
            if read.timestamp != clear.timestamp {
                assert(initial.hist().contains_timestamp(read.timestamp));
            }
        }
        assert(reader@.contains(read.message_view));
        assert(point.writer_view(read.timestamp) == owner@);
        assert(reader@.contains(point.writer_view(read.timestamp)));
    }
}

} // verus!
