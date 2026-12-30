// verus: proven
//! Evidence of the individual queue operations behind a partition scan.

pub mod credits;

use crate::queues::consumer_claim::McIdle;
use crate::queues::{
    Consumer, MpDequeue, MpHeadObservation, MpOfferReceipt, MpPublications, MpRead, Multi, Role,
    SlotStorage, SpscDequeue, SpscEmptyFront, SpscRollback,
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

/// An actual front read. A scan can retain its witness after the reference expires.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct PartitionPeek<T, S: SlotStorage<T>> {
    pub ghost before: ThreadView,
    pub ghost item: Option<T>,
    pub tracked spsc: Option<SpscRollback<T, S>>,
    pub tracked empty: Option<SpscEmptyFront>,
    pub tracked read: Option<MpRead<T, S>>,
}

impl<T, S: SlotStorage<T>> PartitionPeek<T, S> {
    pub open spec fn observed<C: Role>(
        &self, prior: &Consumer<T, C, S>, after: ThreadView, front: Option<&MpOfferReceipt<T, S>>,
    ) -> bool {
        let sp = if C::MULTI { prior.spsc_ready() } else { prior.spsc_attached_at(self.before) };
        let mp = if C::MULTI { prior.mp_ready() } else { prior.mp_attached_at(self.before) };
        &&& sp || mp
        &&& (!C::MULTI ==> !(sp && mp))
        &&& after.contains(self.before)
        &&& self.spsc.is_some() == (!C::MULTI && sp && self.item.is_some())
        &&& self.empty.is_some() == (!C::MULTI && sp && self.item.is_none())
        &&& self.read.is_some() == (mp || C::MULTI)
        &&& (self.spsc matches Some(pk) ==> {
            &&& pk.registry() == prior.spsc_registry()
            &&& pk.ticket() == prior.spsc_ticket()
            &&& self.item == Some(pk.item())
            &&& after.contains(pk.published_view())
        })
        &&& (self.empty matches Some(empty) ==> {
            &&& empty.registry() == prior.spsc_registry()
            &&& empty.ticket() == prior.spsc_ticket()
            &&& empty.observed_from().contains(self.before)
            &&& after.contains(empty.observed_from())
        })
        &&& (sp && C::MULTI ==> self.read.unwrap().spsc_observed(prior, self.before, after, self.item))
        &&& (mp ==> {
            let read = self.read.unwrap();
            &&& read.issued_for(prior, self.before, after)
            &&& read.item() == self.item
            &&& read.busy() == read.position().is_none()
            &&& !(read.busy() && read.unavailable())
            &&& self.item.is_none() == (read.busy() || read.unavailable())
            &&& (!C::MULTI ==> read.position() == Some(prior.mp_consumed()))
        })
        &&& (front matches Some(offer) ==> {
            &&& mp && offer.visible_to(prior, self.before)
            &&& (self.read.unwrap().position() == Some(offer.slot_position())
                ==> self.item.is_some() && self.item == offer.item())
        })
        &&& (!C::MULTI && sp ==> {
            &&& (prior.spsc_front_ready() || prior.spsc_held_peek() ==> self.item.is_some())
            &&& (prior.spsc_held_item() is Some ==> self.item == prior.spsc_held_item())
        })
        &&& (!C::MULTI && mp ==> {
            &&& (prior.mp_held_peek() ==> self.item.is_some())
            &&& (prior.mp_held_item() is Some ==> self.item == prior.mp_held_item())
        })
    }

    pub open spec fn retained<C: Role>(
        &self, prior: &Consumer<T, C, S>, next: &Consumer<T, C, S>,
    ) -> bool {
        &&& (!C::MULTI && prior.spsc_attached_at(self.before) ==> {
            &&& next.spsc_registry() == prior.spsc_registry()
            &&& next.spsc_ticket() == prior.spsc_ticket()
            &&& next.spsc_held_peek() == self.item.is_some()
            &&& next.spsc_front_ready() == self.item.is_some()
            &&& (self.item.is_some() ==> next.spsc_held_item() == self.item)
        })
        &&& (!C::MULTI && prior.mp_attached_at(self.before) ==> {
            &&& next.mp_consumed() == prior.mp_consumed()
            &&& next.mp_held_peek() == self.item.is_some()
            &&& next.mp_held_item() == self.item
        })
    }
}

/// The FIFO prefix delivered by one visit and the reason that visit finished.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct PartitionBatch<T, S: SlotStorage<T>> {
    pub ghost before: ThreadView,
    pub ghost after: ThreadView,
    pub ghost items: Seq<T>,
    pub ghost stopped: Option<T>,
    pub tracked spsc: Map<int, SpscDequeue<T, S>>,
    pub tracked mp: Map<int, MpDequeue<T, S>>,
    pub tracked head: Option<MpHeadObservation>,
    pub tracked empty: Option<SpscEmptyFront>,
    pub tracked held: Option<SpscRollback<T, S>>,
    pub tracked miss: Option<MpRead<T, S>>,
    pub tracked stop: Option<MpRead<T, S>>,
}

impl<T, S: SlotStorage<T>> PartitionBatch<T, S> {
    #[verifier::prophetic]
    pub open spec fn delivered<C: FnMut(T)>(&self, consume: C) -> bool {
        forall |j: int| 0 <= j < self.items.len() ==>
            #[trigger] call_ensures(consume, (self.items[j],), ())
    }

    #[verifier::prophetic]
    pub open spec fn tested<F: FnMut(&T) -> bool>(&self, stop: Option<F>) -> bool {
        if let Some(test) = stop {
            &&& forall |j: int| 0 <= j < self.items.len() ==> {
                let item = #[trigger] self.items[j];
                exists |v: &T| *v == item && #[trigger] call_ensures(test, (v,), false)
            }
            &&& (self.stopped matches Some(item) ==>
                exists |v: &T| *v == item && #[trigger] call_ensures(test, (v,), true))
        } else { self.stopped.is_none() }
    }

    pub open spec fn reserved(
        &self, handle: &Consumer<T, Multi, S>, before: McIdle, after: McIdle,
    ) -> bool {
        &&& after.published() == before.published() + self.items.len()
        &&& (handle.mp_ready() ==> forall |j: int| 0 <= j < self.items.len() ==>
            (#[trigger] self.mp[j]).position() == before.published() + j)
        &&& (handle.spsc_ready() ==> forall |j: int| 0 <= j < self.items.len() ==>
            (#[trigger] self.spsc[j]).ticket() == before.published() + j)
        &&& (self.miss matches Some(read) ==> read.position() == Some(after.published()))
        &&& (self.stop matches Some(read) ==> read.position() == Some(after.published()))
    }

    pub open spec fn observed<C: Role>(
        &self, prior: &Consumer<T, C, S>, next: &Consumer<T, C, S>,
        limit: u64, count: u64, prefix: Option<MpPublications<T>>,
    ) -> bool {
        let sp = if C::MULTI { prior.spsc_ready() } else { prior.spsc_attached_at(self.before) };
        let mp = if C::MULTI { prior.mp_ready() } else { prior.mp_attached_at(self.before) };
        &&& sp || mp
        &&& self.after.contains(self.before)
        &&& self.items.len() == count <= limit
        &&& (self.stopped.is_some() ==> count < limit)
        &&& self.held.is_some() == (sp && !C::MULTI && self.stopped.is_some())
        &&& self.empty.is_some() == (sp && !C::MULTI && count < limit && self.stopped.is_none())
        &&& self.stop.is_some() == ((mp || C::MULTI) && self.stopped.is_some())
        &&& self.miss.is_some() == ((mp || C::MULTI) && count < limit && self.stopped.is_none())
        &&& (sp ==> {
            &&& forall |i: int| #[trigger] self.spsc.contains_key(i) == (0 <= i < count)
            &&& forall |i: int| 0 <= i < count ==> {
                let d = #[trigger] self.spsc[i];
                &&& d.registry() == prior.spsc_registry()
                &&& self.after.contains(d.published_view())
                &&& d.item() == self.items[i]
                &&& (!C::MULTI ==> d.ticket() == prior.spsc_ticket() + i)
            }
            &&& (C::MULTI ==> forall |i: int, j: int| 0 <= i < j < count ==>
                (#[trigger] self.spsc[i]).ticket() < (#[trigger] self.spsc[j]).ticket())
            &&& (!C::MULTI ==> {
                &&& next.spsc_attached_at(self.after)
                &&& next.spsc_registry() == prior.spsc_registry()
                &&& next.spsc_ticket() == prior.spsc_ticket() + count as int
                &&& (limit == 0 ==> next.spsc_front_preserved(prior))
                &&& (limit > 0 && prior.spsc_front_ready() ==> count > 0 || self.stopped.is_some())
            })
        })
        &&& (!sp ==> self.spsc.dom().is_empty())
        &&& (self.held matches Some(hit) ==> {
            &&& hit.registry() == prior.spsc_registry()
            &&& hit.ticket() == prior.spsc_ticket() + count as int
            &&& self.after.contains(hit.published_view())
            &&& Some(hit.item()) == self.stopped
            &&& next.spsc_front_ready() && next.spsc_held_peek()
            &&& next.spsc_held_item() == self.stopped
        })
        &&& (self.empty matches Some(empty) ==> {
            &&& empty.registry() == prior.spsc_registry()
            &&& empty.ticket() == prior.spsc_ticket() + count as int
            &&& empty.observed_from().contains(self.before)
            &&& self.after.contains(empty.observed_from())
            &&& !next.spsc_front_ready() && !next.spsc_held_peek()
        })
        &&& (mp ==> {
            &&& forall |i: int| #[trigger] self.mp.contains_key(i) == (0 <= i < count)
            &&& forall |i: int| 0 <= i < count ==> {
                let d = #[trigger] self.mp[i];
                &&& d.matches_consumer(next)
                &&& self.after.contains(d.published_view())
                &&& d.item() == self.items[i]
                &&& (!C::MULTI ==> d.position() == prior.mp_consumed() + i)
            }
            &&& (C::MULTI ==> forall |i: int, j: int| 0 <= i < j < count ==>
                (#[trigger] self.mp[i]).position() < (#[trigger] self.mp[j]).position())
            &&& (!C::MULTI ==> {
                &&& next.mp_attached_at(self.after)
                &&& (limit == 0 ==> next.mp_front_preserved(prior))
                &&& (limit > 0 && prior.mp_held_peek() ==> count > 0 || self.stopped.is_some())
                &&& next.mp_consumed() == prior.mp_consumed() + count as int
                &&& (self.stopped.is_some() ==> next.mp_held_peek() && next.mp_held_item() == self.stopped)
                &&& (limit > 0 && self.stopped.is_none() ==> !next.mp_held_peek() && next.mp_held_item().is_none())
                &&& self.head matches Some(head)
                &&& head.position() == 2 * next.mp_consumed()
                &&& head.prior_position() == Some(2 * prior.mp_consumed())
                &&& head.seen_at() == self.after
                &&& head.release_before() == Some(self.before)
            })
            &&& (count > 0 ==> self.head.is_some())
            &&& (self.head matches Some(head) ==> {
                &&& head.matches_consumer(next)
                &&& (C::MULTI ==> {
                    &&& head.release_before() matches Some(b) && b.contains(self.before)
                    &&& self.after.contains(head.seen_at())
                    &&& head.prior_position() matches Some(pos) && 0 <= pos && pos + 2 * count as int <= head.position()
                    &&& (count > 0 ==> head.prior_position().unwrap() <= 2 * self.mp[0].position()
                        && 2 * (self.mp[count as int - 1].position() + 1) <= head.position())
                })
            })
        })
        &&& (!mp ==> self.mp.dom().is_empty() && self.head.is_none())
        &&& (self.stop matches Some(hit) ==> {
            &&& hit.item() == self.stopped
            &&& !hit.busy() && !hit.unavailable() && hit.position().is_some()
            &&& (mp ==> hit.issued_for(prior, self.before, self.after))
            &&& (mp && C::MULTI ==> (prefix matches Some(pubs)
                ==> pubs.visible(prior, hit.position().unwrap(), self.before) ==> pubs.item(hit.position().unwrap()) == self.stopped))
            &&& (sp ==> hit.spsc_observed(prior, self.before, self.after, self.stopped))
            &&& (C::MULTI ==> hit.after_deliveries(prior, count, self.spsc, self.mp))
            &&& (!C::MULTI ==> hit.position() == Some(next.mp_consumed()))
        })
        &&& (self.miss matches Some(read) ==> {
            &&& (C::MULTI ==> {
                &&& read.after_deliveries(prior, count, self.spsc, self.mp)
                &&& (mp ==> read.stopped_during(prior, self.before, self.after))
                &&& (sp ==> read.spsc_stopped_during(prior, self.before, self.after))
            })
            &&& (!C::MULTI ==> {
                &&& read.issued_for(prior, self.before, self.after)
                &&& read.unavailable() && !read.busy() && read.item().is_none()
                &&& read.position() == Some(next.mp_consumed())
            })
            &&& (mp ==> (read.position() matches Some(pos) ==> (prefix matches Some(pubs)
                ==> !pubs.visible(prior, pos, self.before))))
        })
    }
}

} // verus!
