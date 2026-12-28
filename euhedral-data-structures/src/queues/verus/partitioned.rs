// verus: proven
//! Evidence of the individual queue operations behind a partition scan.

use crate::queues::{
    Consumer, MpDequeue, MpHeadObservation, MpOfferReceipt, MpRead, Role, SlotStorage, SpscDequeue,
    SpscEmptyFront,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

/// The acquired release or stopping condition of one actual visit.
/// Single consumers carry their cursor in the handle. Shared consumers record
/// the position they observed after winning the claim, or a refused attempt.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct PartitionPoll<T, S: SlotStorage<T>> {
    pub ghost before: ThreadView,
    pub ghost after: ThreadView,
    pub tracked spsc: Option<SpscDequeue<T, S>>,
    pub tracked empty: Option<SpscEmptyFront>,
    pub tracked mp: Option<MpDequeue<T, S>>,
    pub tracked head: Option<MpHeadObservation>,
    pub tracked read: Option<MpRead<T, S>>,
}

impl<T, S: SlotStorage<T>> PartitionPoll<T, S> {
    pub open spec fn observed<C: Role>(
        &self, prior: &Consumer<T, C, S>, next: &Consumer<T, C, S>, item: Option<T>,
        front: Option<&MpOfferReceipt<T, S>>,
    ) -> bool {
        let sp = if C::MULTI { prior.spsc_ready() } else { prior.spsc_attached_at(self.before) };
        let mp = if C::MULTI { prior.mp_ready() } else { prior.mp_attached_at(self.before) };
        &&& sp || mp
        &&& self.after.contains(self.before)
        &&& self.spsc.is_some() == (sp && item.is_some())
        &&& self.empty.is_some() == (!C::MULTI && sp && item.is_none())
        &&& self.mp.is_some() == (mp && item.is_some())
        &&& self.head.is_some() == self.mp.is_some()
        &&& self.read.is_some() == (mp || C::MULTI)
        &&& (self.spsc matches Some(deq) ==> {
            &&& deq.registry() == prior.spsc_registry()
            &&& item == Some(deq.item())
            &&& self.after.contains(deq.published_view())
            &&& if C::MULTI { self.read.unwrap().position() == Some(deq.ticket()) }
                else { deq.ticket() == prior.spsc_ticket() }
        })
        &&& (self.empty matches Some(empty) ==> {
            &&& empty.registry() == prior.spsc_registry()
            &&& empty.ticket() == prior.spsc_ticket()
            &&& empty.observed_from().contains(self.before)
            &&& self.after.contains(empty.observed_from())
        })
        &&& (self.mp matches Some(deq) ==> {
            &&& deq.matches_consumer(next)
            &&& self.read.unwrap().position() == Some(deq.position())
            &&& item == Some(deq.item())
            &&& self.after.contains(deq.published_view())
            &&& self.head matches Some(head)
            &&& head.matches_consumer(next)
            &&& head.position() == 2 * (deq.position() + 1)
            &&& head.prior_position() == Some(2 * deq.position())
            &&& head.release_before() matches Some(b) && b.contains(self.before)
            &&& self.after.contains(head.seen_at())
        })
        &&& (sp && C::MULTI ==> self.read.unwrap().spsc_observed(prior, self.before, self.after, item))
        &&& (mp ==> {
            let read = self.read.unwrap();
            &&& read.issued_for(prior, self.before, self.after)
            &&& read.item() == item
            &&& read.busy() == read.position().is_none()
            &&& !(read.busy() && read.unavailable())
            &&& item.is_none() == (read.busy() || read.unavailable())
            &&& (!C::MULTI ==> read.position() == Some(prior.mp_consumed()))
        })
        &&& (front matches Some(offer) ==> {
            &&& mp && offer.visible_to(prior, self.before)
            &&& (self.read.unwrap().position() == Some(offer.slot_position())
                ==> item.is_some() && item == offer.item())
        })
        &&& (!C::MULTI ==> {
            let step = if item.is_some() { 1int } else { 0int };
            &&& next.same_handle_as(prior)
            &&& (sp ==> next.spsc_attached_at(self.after)
                && next.spsc_registry() == prior.spsc_registry()
                && next.spsc_ticket() == prior.spsc_ticket() + step
                && !next.spsc_held_peek() && !next.spsc_front_ready()
                && (prior.spsc_front_ready() || prior.spsc_held_peek() ==> item.is_some()))
            &&& (mp ==> next.mp_attached_at(self.after)
                && next.mp_consumed() == prior.mp_consumed() + step
                && !next.mp_held_peek() && (prior.mp_held_peek() ==> item.is_some()))
        })
    }
}

} // verus!
