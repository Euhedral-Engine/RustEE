// verus: proven
//! The objective tuple representation of a bounded window.

use super::{BoundedKey, Claim, ReservedTicket, Window};
use crate::queues::sp_access::verus::{HeadParts, HeadRight, ProducerParts, ProducerTickets};
use crate::queues::verus::bounded_reuse_view::SlotRetirement;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::Objective;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;

verus! {

pub(in crate::queues) type WindowParts<R> = (
    (HeadParts, ProducerParts),
    (
        (Ghost<(Option<ReservedTicket>, nat, nat, Option<Claim>, bool, Option<SlotRetirement>, Option<int>)>, Map<int, (R, Ghost<nat>)>),
        Map<int, Ghost<SlotRetirement>>,
    ),
);

pub(in crate::queues) struct BoundedInterval;

impl<R: Objective> InvariantPredicate<BoundedKey, WindowParts<R>> for BoundedInterval {
    closed spec fn inv(key: BoundedKey, parts: WindowParts<R>) -> bool {
        Window::from_parts(parts).valid(key)
    }
}

impl<R: Objective> Window<R> {
    pub(in crate::queues) closed spec fn from_parts(parts: WindowParts<R>) -> Self {
        let ((head, tickets), ((phase, rights), retired)) = parts;
        let (reserved, released, cleared, claim, parked_claim, taken, republished) = phase@;
        Self {
            head: HeadRight::from_parts(head), tickets: ProducerTickets::from_parts(tickets),
            reserved, released, cleared, claim, parked_claim, taken, republished, rights, retired,
        }
    }

    pub(in crate::queues) proof fn original_head(parts: WindowParts<R>)
        ensures
            Self::from_parts(parts).head == HeadRight::from_parts(parts.0.0),
            Self::from_parts(parts).head.word() == parts.0.0.0,
    {
        HeadRight::original_word(parts.0.0);
    }

    pub(in crate::queues) proof fn packed_tickets(parts: WindowParts<R>)
        ensures Self::from_parts(parts).tickets == ProducerTickets::from_parts(parts.0.1),
    {}

    pub(in crate::queues) proof fn unpack(tracked parts: WindowParts<R>, key: BoundedKey)
        -> (tracked window: Self)
        requires Self::from_parts(parts).valid(key),
        ensures window.valid(key), window == Self::from_parts(parts),
    {
        let tracked ((head, tickets), ((Ghost(phase), rights), retired)) = parts;
        let (reserved, released, cleared, claim, parked_claim, taken, republished) = phase;
        Self {
            head: HeadRight::unpack(head), tickets: ProducerTickets::unpack(tickets),
            reserved, released, cleared, claim, parked_claim, taken, republished, rights, retired,
        }
    }

    /// Unpacks the contents of the standalone bounded window invariant.
    pub(in crate::queues) proof fn unpack_invariant(tracked parts: WindowParts<R>, key: BoundedKey)
        -> (tracked window: Self)
        requires BoundedInterval::inv(key, parts),
        ensures window.valid(key), window == Self::from_parts(parts),
    {
        Self::unpack(parts, key)
    }

    pub(in crate::queues) proof fn pack(tracked self, key: BoundedKey)
        -> (tracked parts: WindowParts<R>)
        requires self.valid(key),
        ensures BoundedInterval::inv(key, parts), Self::from_parts(parts) == self,
    {
        ((self.head.pack(), self.tickets.pack()),
            ((Ghost((self.reserved, self.released, self.cleared, self.claim, self.parked_claim, self.taken, self.republished)), self.rights), self.retired))
    }

    pub(in crate::queues) proof fn into_invariant(tracked self, key: BoundedKey, namespace: int)
        -> (tracked shared: BoundedInvariant<R>)
        requires self.valid(key),
        ensures shared.constant() == key, shared.namespace() == namespace,
    {
        ObjectiveInvariant::new(key, self.pack(key), namespace)
    }
}

pub(in crate::queues) type BoundedInvariant<R> = ObjectiveInvariant<BoundedKey, WindowParts<R>, BoundedInterval>;

} // verus!
