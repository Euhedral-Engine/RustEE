// expect: error error: precondition not satisfied
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, PAtomicWeakPtr, PeekPublication};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

/// A latest release alone says nothing about an earlier, independent writer.
unsafe fn the_latest_publication_alone_does_not_order_earlier_writes<'a>(
    slot: &'a PAtomicWeakPtr<u8>,
    Tracked(point): Tracked<&'a AtomicPointsTo<*mut u8>>,
    Tracked(seen): Tracked<&ViewSeen>,
    Tracked(publication): Tracked<&PeekPublication>,
) -> &'a *mut u8
    requires
        slot.loc() == point.loc(),
        publication.recorded_by(*point),
        point.hist().is_max_timestamp(publication.timestamp()),
        point.get_timestamp(seen@) matches Some(t) && publication.timestamp() <= t,
        seen@.contains(publication.message_view()),
{
    unsafe { slot.borrow_word_for_peek(Tracked(point), Tracked(seen), Tracked(publication)) }
}

} // verus!
