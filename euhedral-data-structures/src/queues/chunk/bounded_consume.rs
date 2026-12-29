// verus: proven
//! Samples and polls the physical front under the current bounded reader.

use super::{ReceiverFront, SlotStorage};
use crate::queues::consumer_reader::{PhysicalReader, ReaderLease};
use crate::queues::core::Core;
use crate::queues::role_access::RoleRight;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::invariant::OpenInvariantCredit;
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
    /// payload borrow remains live other than the held front passed with its credit. The poll
    /// consumes a held front: it returns exactly that front's item.
    unsafe fn poll_bounded(
        core: &Core<T, Self>, Tracked(role): Tracked<&RoleRight>,
        Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(held): Tracked<Option<ReceiverFront<Self>>>, Tracked(credit): Tracked<Option<OpenInvariantCredit>>,
    ) -> (out: ConsumeOutcome<T, Self>)
        requires
            Self::matches_reader(core, *old(reader)),
            role.matches(&core.role_fields().consumer_flag()),
            !old(reader)@.parked, !old(reader)@.taken, held.is_some() == credit.is_some(),
            if let Some(front) = held {
                Self::held_ready(core, front, *old(reader), old(view)@)
            } else {
                old(reader)@.at_published_head() && !old(reader)@.republished && !old(reader)@.front_parked
            },
            old(view)@.contains(role.required_view()), old(view)@.contains(old(reader)@.seen),
            core.initial_allocation_view() matches Some(initial) && old(view)@.contains(initial),
        ensures
            final(reader).id() == old(reader).id(),
            Self::matches_reader(core, *final(reader)),
            final(view)@.contains(old(view)@),
            held matches Some(front) ==> out.0 == Self::held_item(front),
            bounded_poll_completed(core, old(reader)@.unclaimed(), final(reader)@, out.0, out.1@, old(view)@, final(view)@),
        opens_invariants any;

    /// The state a checkout leaves for a handle whose previous holder parked a front: the lease
    /// carries a marked receipt and the reader is claimed. This takes the parked front back as
    /// the held front of the lease. A lease without a marked receipt is returned as it is.
    ///
    /// # Safety
    ///
    /// The caller owns the consumer role of this stationary bounded Core and no payload borrow
    /// of the previous holder remains live.
    unsafe fn resume_bounded(
        core: &Core<T, Self>, Tracked(role): Tracked<&RoleRight>, Tracked(lease): Tracked<ReaderLease>,
        Tracked(view): Tracked<&ViewSeen>, Tracked(credit): Tracked<OpenInvariantCredit>,
        Tracked(reissue_credit): Tracked<OpenInvariantCredit>,
    ) -> (out: Tracked<(ReaderLease, Option<ReceiverFront<Self>>)>)
        requires
            !core.without_bounded_protocol(),
            Self::matches_reader(core, lease.physical()),
            role.matches(&core.role_fields().consumer_flag()), role.reader_id() == Some(lease.physical().id()),
            lease.matches(core.role_fields().consumer_flag().id(), role.stamp()), lease.ready_to_return(),
            lease.parking_id() == Self::parking_id(core.bounded_state()),
            view@.contains(role.required_view()), view@.contains(lease.required_view()),
        ensures
            ({
                let next = out@.0;
                &&& Self::matches_reader(core, next.physical())
                &&& next.matches(core.role_fields().consumer_flag().id(), role.stamp())
                &&& next.head() == lease.head() &&& next.stamp() == lease.stamp()
                &&& next.parking_id() == lease.parking_id()
                &&& next.physical().id() == lease.physical().id()
                &&& next.physical()@.published == lease.physical()@.published
                &&& next.physical()@.ticket == lease.physical()@.ticket
                &&& next.physical()@.claim == lease.physical()@.claim
                &&& next.physical()@.front_parked == lease.physical()@.front_parked
                &&& next.physical()@.seen == lease.physical()@.seen
                &&& next.required_view() == lease.required_view()
                &&& if lease.parking_receipt() matches Some(receipt) && receipt.mark().is_some() {
                    &&& out@.1 matches Some(front)
                    &&& Self::held_ready(core, front, next.physical(), view@)
                    &&& Self::park_ready(core.bounded_state(), front, next.physical(), view@)
                    &&& next.held_idle_valid() &&& next.parking_receipt().is_some()
                } else {
                    &&& out@.1.is_none()
                    &&& next == lease
                }
            }),
        opens_invariants any;
}

} // verus!
