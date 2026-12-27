// verus: proven
//! Startup custody for both sides of the real chunk recycler.

use super::{Chunk, Core, SlotStorage};
use crate::queues::chunk::vacancy::{live_accepts, live_required_view};
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
use vstd::shared::Shared;

verus! {

pub(in crate::queues) type RecyclerStart<T, S> = (
    Shared<RingInvariant<Chunk<T, S>>>, SideRight, SideRight, ViewSeen,
);

impl<T, S: SlotStorage<T>> Core<T, S> {
    pub(in crate::queues) open spec fn starts_recycler(
        &self, mp: bool, max: usize, start: RecyclerStart<T, S>,
    ) -> bool {
        let (ring, take, give, seen) = start;
        &&& self.growing_recycler().ring_matches(ring@)
        &&& self.growing_recycler().max_spec() == max
        &&& ring@.constant().accepts
            == live_accepts::<T, S>(mp, self.ring_layout().slots(), self.head_counter().loc())
        &&& ring@.constant().required_view == live_required_view::<T, S>()
        &&& ring@.namespace() == 1
        &&& ring@.constant().head_owner == take.id()
        &&& ring@.constant().tail_owner == give.id()
        &&& ring@.constant().head_owner != ring@.constant().tail_owner
        &&& take@.allocating && !give@.allocating
        &&& take@.position == 0 && give@.position == 0
        &&& take@.peer_position == 0 && give@.peer_position == 0
        &&& !take@.pending && !give@.pending
        &&& take@.view == seen@ && give@.view == seen@
    }
}

} // verus!
