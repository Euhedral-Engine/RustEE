// verus: trusted
//! Native ownership transfer for the queue's boxed chunk allocation.

use super::{Chunk, SlotStorage};
use crate::box_lease::BoxLease;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;

verus! {

#[inline(always)]
#[verifier::external_body]
pub(super) fn expose<T, S: SlotStorage<T>>(owned: Box<Chunk<T, S>>)
    -> ((pointer, lease, points, ready): (
        *mut Chunk<T, S>,
        Tracked<BoxLease<Chunk<T, S>>>,
        Tracked<PointsTo<Chunk<T, S>>>,
        Tracked<ViewSeen>,
    ))
    ensures
        pointer.addr() != 0,
        lease@.pointer() == pointer,
        lease@.value() == *owned,
        points@.ptr() == pointer,
        points@.is_init(),
        points@.value() == *owned,
        lease@.initialized_at() == ready@@,
    opens_invariants none
    no_unwind
{
    (Box::into_raw(owned), Tracked::assume_new(), Tracked::assume_new(), Tracked::assume_new())
}

}

#[cfg(verus_keep_ghost)]
const _: fn() = || {
    use euhedral_weak_memory::thread_view::Objective;

    trait AmbiguousIfObjective<Marker> {
        fn check() {}
    }

    impl<T> AmbiguousIfObjective<()> for T {}
    impl<T: Objective> AmbiguousIfObjective<u8> for T {}

    let _ = <crate::queues::chunk::raw_owner::ChunkLease<u64> as AmbiguousIfObjective<_>>::check;
};
