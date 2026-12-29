// expect: verified
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{PAtomicWeakBool, PAtomicWeakPtr, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

/// The next owner starts with just the flag's initial view. A successful
/// checkout carries the full clear through a separate Release and Acquire.
fn the_new_owner_can_refill_and_borrow_the_word(full: *mut u8, empty: *mut u8, next: *mut u8) {
    broadcast use {group_view_history, group_thread_view_axioms};
    let (slot, Tracked(mut point), Tracked(source), Ghost(first)) = PAtomicWeakPtr::new(full);
    let (flag, Tracked(mut access), Tracked(mut reader), Ghost(start)) = PAtomicWeakBool::new(true);
    let ghost initial_access = access;
    let tracked mut owner = source.join(reader);
    let ghost initial = point;
    let ghost before = owner@;
    let Ghost(clear) = slot.store(empty, Ordering::Relaxed, Tracked(&mut owner), Tracked(&mut point));
    let ghost retired = owner@;
    proof {
        initial.covers_initial(first, full, source@, before);
        assert(first < clear.timestamp);
        initial.covers_retirement(point, first, before, retired, empty, clear.timestamp, clear.message_view);
        assert(point.hist().is_max_timestamp(clear.timestamp));
    }
    let Ghost(release) = flag.store(false, Ordering::Release, Tracked(&mut owner), Tracked(&mut access));
    let ghost available = access;
    let (result, Ghost(claim)) = flag.compare_exchange(
        false, true, Ordering::Acquire, Ordering::Relaxed, Tracked(&mut reader), Tracked(&mut access),
    );
    if result.is_ok() {
        proof {
            assert(start < release.timestamp);
            assert(claim.load_timestamp == release.timestamp) by {
                if claim.load_timestamp != release.timestamp {
                    assert(initial_access.hist().contains_timestamp(claim.load_timestamp));
                    assert(initial_access.hist().get(start) == available.hist().get(start));
                }
            }
            assert(claim.load_message_view == release.message_view);
            ThreadView::contains_trans(reader@, claim.store_message_view, release.message_view);
            ThreadView::contains_trans(reader@, release.message_view, retired);
            assert(reader@.contains(point.writer_view(clear.timestamp)));
        }
        let ghost vacant = point;
        let ghost acquired = reader@;
        let Tracked(publication) = slot.store_for_peek(next, Tracked(&mut point), Tracked(&mut reader));
        proof {
            assert(clear.timestamp < publication.timestamp());
            ThreadView::contains_trans(reader@, acquired, retired);
            vacant.covers_publication(point, clear.timestamp, retired, next, publication.timestamp(),
                publication.message_view(), reader@);
            assert(point.hist().is_max_timestamp(publication.timestamp()));
        }
        // SAFETY: The checkout ordered the prior clear. The word stays on loan through the borrow.
        let observed = unsafe { slot.borrow_word_for_peek(Tracked(&point), Tracked(&reader), Tracked(&publication)) };
        assert(*observed == next);
    }
}

} // verus!
