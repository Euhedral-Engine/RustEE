// verus: proven
//! Samples and polls the physical front under the current bounded reader.

use super::SlotStorage;
use crate::queues::consumer_reader::PhysicalReader;
use crate::queues::core::Core;
use crate::queues::role_access::RoleRight;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

pub(in crate::queues::chunk) mod receipt;

pub(in crate::queues) use receipt::BoundedRead;
use receipt::ConsumeOutcome;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use receipt::{
    ObservedItem, bounded_poll_completed, compact_peek_agrees_with_enqueue, compact_poll_reload,
    compact_registry_matches_core, compact_reload_matches, tagged_poll_observes_full,
};
#[cfg(verus_keep_ghost)]
pub(in crate::queues::chunk) use receipt::{retain_compact_enqueue, retain_tagged_enqueue};

verus! {

pub(in crate::queues) trait BoundedConsume<T>: BoundedRead<T> {
    /// # Safety
    ///
    /// The caller owns the consumer role of this stationary bounded Core, and no prior
    /// payload borrow remains live.
    unsafe fn poll_bounded(
        core: &Core<T, Self>, Tracked(role): Tracked<&RoleRight>,
        Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: ConsumeOutcome<T, Self>)
        requires
            Self::matches_reader(core, *old(reader)),
            role.matches(&core.role_fields().consumer_flag()),
            old(reader)@.at_published_head(), !old(reader)@.parked,
            old(view)@.contains(role.required_view()), old(view)@.contains(old(reader)@.seen),
            core.initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
        ensures
            final(reader).id() == old(reader).id(),
            Self::matches_reader(core, *final(reader)),
            final(view)@.contains(old(view)@),
            bounded_poll_completed(core, old(reader)@, final(reader)@, out.0, out.1@, old(view)@, final(view)@),
        opens_invariants any;
}

} // verus!
