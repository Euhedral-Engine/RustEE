// verus: proven
//! Published intervals discarded under a shared claim or by a single consumer.

use crate::queues::chunk::SlotStorage;
use crate::queues::chunk::mp_consumer_window::MpVacancy;
use crate::queues::chunk::spsc_ops_types::SpscClaimed;
use crate::queues::consumer_claim::FlagReleased;
use crate::queues::queue::role_types::wrap_dequeue_map;
use crate::queues::queue::role_types::{
    MpDequeue, MpHeadObservation, SpscDequeue, SpscDrainTrace, SpscEmptyFront, wrap_mp_dequeue_map,
};
use crate::queues::queue::{Consumer, MpPublications, Multi};
use crate::queues::queue::{MpRead, Producer, Single};
use crate::queues::sp_access::verus::multi_producer::live::HeadRead;
use crate::queues::sp_access::verus::multi_producer::observations::{self, PubReceipt, StartBound};
use crate::queues::verus::publication_registry::EmptyObservation;
use crate::queues::verus::sp_credit::represents;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

/// A single consumer can repeat a full drain. The last pass observes a vacant
/// front. Its result covers every discarded ticket across all passes.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct SingleClear<T, S: SlotStorage<T>> {
    pub ghost before: ThreadView,
    pub ghost after: ThreadView,
    pub ghost count: int,
    pub tracked single: Map<int, SpscDequeue<T, S>>,
    pub tracked empty: Option<SpscEmptyFront>,
    pub tracked multi: Map<int, MpDequeue<T, S>>,
    pub tracked head: Option<MpHeadObservation>,
    pub tracked vacant: Option<MpRead<T, S>>,
}

impl<T, S: SlotStorage<T>> SingleClear<T, S> {
    pub open spec fn observed(
        &self, prior: &Consumer<T, Single, S>, next: &Consumer<T, Single, S>,
        known: Option<&MpPublications<T>>,
    ) -> bool {
        let sp = prior.spsc_attached_at(self.before);
        let mp = prior.mp_attached_at(self.before);
        &&& sp || mp
        &&& next.same_handle_as(prior)
        &&& self.after.contains(self.before)
        &&& 0 <= self.count
        &&& (sp ==> {
            &&& next.spsc_registry() == prior.spsc_registry()
            &&& next.spsc_attached_at(self.after)
            &&& next.spsc_ticket() == prior.spsc_ticket() + self.count
            &&& !next.spsc_held_peek() && !next.spsc_front_ready()
            &&& (prior.spsc_front_ready() ==> self.count > 0)
            &&& self.empty matches Some(e)
                && e.registry() == prior.spsc_registry()
                && e.ticket() == next.spsc_ticket()
                && e.observed_from().contains(self.before)
                && self.after.contains(e.observed_from())
            &&& (forall |i: int| #[trigger] self.single.contains_key(i) <==> 0 <= i < self.count)
            &&& (forall |i: int| 0 <= i < self.count ==> {
                let d = #[trigger] self.single[i];
                &&& d.registry() == prior.spsc_registry()
                &&& d.ticket() == prior.spsc_ticket() + i
                &&& self.after.contains(d.published_view())
            })
            &&& self.multi.dom().is_empty() && self.head.is_none() && self.vacant.is_none()
        })
        &&& (mp ==> {
            &&& next.mp_attached_at(self.after) && next.mp_cursor_active()
            &&& next.mp_consumed() == prior.mp_consumed() + self.count
            &&& !next.mp_held_peek() && next.mp_held_item().is_none()
            &&& (prior.mp_held_peek() ==> self.count > 0)
            &&& self.single.dom().is_empty() && self.empty.is_none()
            &&& (forall |i: int| #[trigger] self.multi.contains_key(i) <==> 0 <= i < self.count)
            &&& (forall |i: int| 0 <= i < self.count ==> {
                let d = #[trigger] self.multi[i];
                &&& d.matches_consumer(next)
                &&& self.after.contains(d.published_view())
                &&& d.position() == prior.mp_consumed() + i
            })
            &&& self.head matches Some(ho)
                && ho.matches_consumer(next)
                && ho.position() == 2 * next.mp_consumed()
                && ho.seen_at() == self.after
                && ho.release_before() == Some(self.before)
                && ho.prior_position() == Some(2 * prior.mp_consumed())
            &&& self.vacant matches Some(miss)
                && miss.issued_for(prior, self.before, self.after)
                && miss.position() == Some(next.mp_consumed())
                && miss.unavailable() && !miss.busy() && miss.item().is_none()
            &&& (known matches Some(pubs) ==> !pubs.visible(prior, next.mp_consumed(), self.before))
        })
    }
}

/// Item positions count logical slots. A multi-producer head uses two counter units per slot.
/// A clear receipt authenticates this prefix against the original claim and its release.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct ClearedPrefix<T, S: SlotStorage<T>> {
    pub ghost start: int,
    pub ghost end: int,
    pub ghost before: ThreadView,
    pub ghost after: ThreadView,
    pub ghost count: u64,
    pub ghost items: Seq<T>,
    pub tracked single: Map<int, SpscDequeue<T, S>>,
    pub tracked multi: Map<int, MpDequeue<T, S>>,
    pub tracked empty: Option<SpscEmptyFront>,
    pub tracked vacant: Option<MpRead<T, S>>,
    pub tracked head: Option<MpHeadObservation>,
}

impl<T, S: SlotStorage<T>> ClearedPrefix<T, S> {
    /// Each item was passed to the discard callback. A short drain observed the next ticket
    /// before releasing the claim, even when no items were available.
    pub open spec fn contiguous(&self, consumer: &Consumer<T, Multi, S>) -> bool {
        &&& self.end == self.start + self.count as int
        &&& self.items.len() == self.count as int
        &&& self.after.contains(self.before)
        &&& (forall |i: int| #[trigger] self.single.contains_key(i)
            <==> consumer.spsc_ready() && 0 <= i < self.items.len())
        &&& (forall |i: int| #[trigger] self.multi.contains_key(i)
            <==> consumer.mp_ready() && 0 <= i < self.items.len())
        &&& self.empty.is_some() == (consumer.spsc_ready() && self.count < u64::MAX)
        &&& self.vacant.is_some() == (consumer.mp_ready() && self.count < u64::MAX)
        &&& self.head.is_some() == consumer.mp_ready()
        &&& (consumer.spsc_ready() ==> {
            &&& (forall |i: int| 0 <= i < self.items.len() ==> {
                let d = #[trigger] self.single[i];
                &&& d.registry() == consumer.spsc_registry()
                &&& d.ticket() == self.start + i
                &&& d.item() == self.items[i]
                &&& self.after.contains(d.published_view())
            })
            &&& (self.empty matches Some(e) ==> {
                &&& e.registry() == consumer.spsc_registry()
                &&& e.ticket() == self.end
                &&& e.observed_from().contains(self.before)
                &&& self.after.contains(e.observed_from())
            })
        })
        &&& (consumer.mp_ready() ==> {
            let h = self.head.unwrap();
            &&& h.matches_consumer(consumer)
            &&& h.release_before() == Some(self.before)
            &&& h.seen_at() == self.after
            &&& h.prior_position() == Some(2 * self.start)
            &&& h.position() == 2 * self.end
            &&& (forall |i: int| 0 <= i < self.items.len() ==> {
                let d = #[trigger] self.multi[i];
                &&& d.matches_consumer(consumer)
                &&& d.position() == self.start + i
                &&& d.item() == self.items[i]
                &&& self.after.contains(d.published_view())
            })
            &&& (self.vacant matches Some(miss) ==> {
                &&& miss.issued_for(consumer, self.before, self.after)
                &&& miss.unavailable() && !miss.busy()
                &&& miss.position() == Some(self.end) && miss.item().is_none()
            })
        })
    }

    /// A stationary writer bounds the last discarded ticket. If every publication from the
    /// checked-out head to that bound was visible, clear discards exactly that interval.
    pub proof fn cleared_visible_range(
        tracked &self,
        consumer: &Consumer<T, Multi, S>,
        tracked writer: &Producer<T, Single, S>,
        visible: ThreadView,
        tracked credit: vstd::invariant::OpenInvariantCredit,
    )
        requires
            self.contiguous(consumer), consumer.spsc_ready(),
            writer.spsc_attached_at(visible),
            consumer.spsc_registry() == writer.spsc_registry(),
            self.before.contains(visible),
            self.start <= writer.spsc_ticket() <= self.start + u64::MAX as int,
            forall |t: int| self.start <= t < writer.spsc_ticket() ==>
                (#[trigger] writer.enqueued_ticket(t) matches Some(e)
                    && e.registry() == writer.spsc_registry()
                    && e.ticket() == t && visible.contains(e.published_view())),
        ensures
            self.end == writer.spsc_ticket(),
            forall |i: int| 0 <= i < self.items.len() ==> {
                let enq = writer.enqueued_ticket(self.start + i).unwrap();
                &&& #[trigger] self.items[i] == enq.item()
                &&& self.after.contains(enq.published_view())
            },
        opens_invariants [writer.spsc_slot_namespace()]
    {
        if self.count > 0 {
            let tracked last = self.single.tracked_borrow(self.count as int - 1);
            last.before_writer(writer, credit, visible);
        }
        assert(self.end <= writer.spsc_ticket());
        if self.end < writer.spsc_ticket() {
            assert(self.count < u64::MAX);
            let tracked e = writer.borrow_enqueue(self.end);
            let tracked miss = self.empty.tracked_borrow();
            ThreadView::contains_trans(miss.observed_from(), self.before, visible);
            miss.excludes_visible(e, visible);
            assert(false);
        }
        // Borrow the actual pair at any proposed mismatch.
        let matches_offer = |i: int| {
            let enq = writer.enqueued_ticket(self.start + i).unwrap();
            self.items[i] == enq.item() && self.after.contains(enq.published_view())
        };
        if exists |i: int| 0 <= i < self.items.len() && !(#[trigger] matches_offer(i)) {
            let i = choose |i: int| 0 <= i < self.items.len() && !(#[trigger] matches_offer(i));
            let tracked d = self.single.tracked_borrow(i);
            let tracked e = writer.borrow_enqueue(self.start + i);
            d.agrees_with(e);
            assert(false);
        }
        assert forall |i: int| 0 <= i < self.items.len() implies {
            let enq = writer.enqueued_ticket(self.start + i).unwrap();
            &&& #[trigger] self.items[i] == enq.item()
            &&& self.after.contains(enq.published_view())
        } by {
            assert(matches_offer(i));
        };
    }

    pub(in crate::queues) open spec fn stopped_before_unseen(
        &self, consumer: &Consumer<T, Multi, S>, known: Option<&MpPublications<T>>, view: ThreadView,
    ) -> bool {
        consumer.mp_ready() && self.count < u64::MAX && known.is_some()
            ==> !known.unwrap().visible(consumer, self.end, view)
    }

    pub(in crate::queues) proof fn carry_stop(
        &self, consumer: &Consumer<T, Multi, S>, known: Option<&MpPublications<T>>, start: ThreadView,
    )
        requires self.before.contains(start), self.stopped_before_unseen(consumer, known, self.before),
        ensures self.stopped_before_unseen(consumer, known, start),
    {
        if consumer.mp_ready() && self.count < u64::MAX {
            if let Some(pubs) = known {
                pubs.carry_visibility(consumer, self.end, start, self.before);
            }
        }
    }

    pub(in crate::queues) open spec fn released(&self, receipt: FlagReleased) -> bool {
        &&& receipt.spsc_progress() matches Some(p) && p.0 == self.end
        &&& receipt.store().message_view.contains(self.after)
    }

    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn from_drain<F, G>(
        consumer: &Consumer<T, Multi, S>, start: int, count: u64, before: ThreadView, after: ThreadView,
        trace: SpscDrainTrace<T, F, G>, tracked claims: Map<int, SpscClaimed<S>>,
        tracked empty: Option<EmptyObservation>, tracked pubs: Map<int, PubReceipt<T>>,
        tracked vacancy: Option<MpVacancy<T, S>>, tracked head: Option<(HeadRead, StartBound)>,
    ) -> (tracked batch: Self)
        requires
            after.contains(before),
            trace.deliveries.len() == count as int,
            consumer.spsc_ready() ==> {
                &&& (forall |i: int| #[trigger] claims.contains_key(i) <==> 0 <= i < count as int)
                &&& (forall |i: int| 0 <= i < count as int ==> {
                    let c = #[trigger] claims[i];
                    &&& c.registry() == consumer.spsc_registry()
                    &&& c.record().ticket == start + i
                    &&& after.contains(c.record().message.message)
                    &&& trace.deliveries[i].1 == S::item(c.record().payload)
                })
                &&& empty.is_some() == (count < u64::MAX)
                &&& (empty matches Some(e) ==> {
                    &&& e.registry() == consumer.spsc_registry()
                    &&& e.ticket() == start + count as int
                    &&& e.observed_from().contains(before)
                    &&& after.contains(e.observed_from())
                })
            },
            consumer.mp_ready() ==> {
                let key = consumer.arc().mp_live_shared().constant();
                &&& 0 <= start
                &&& (forall |i: int| #[trigger] pubs.contains_key(i) <==> 0 <= i < count as int)
                &&& (forall |i: int| 0 <= i < count as int ==> {
                    let r = #[trigger] pubs[i];
                    &&& observations::pub_issued(r, key.pub_log)
                    &&& r.1@.0 == start + i
                    &&& after.contains(r.1@.4)
                    &&& trace.deliveries[i].1 == r.1@.3
                })
                &&& vacancy.is_some() == (count < u64::MAX)
                &&& (vacancy matches Some(v) ==> {
                    &&& v.observed(key)
                    &&& v.position() == start + count as int
                    &&& v.observed_from().contains(before)
                    &&& after.contains(v.observed_at())
                })
                &&& head matches Some((hr, hb))
                    && observations::issued(hr, key.head_reads)
                    && hr.1@.0.observation().word == key.words.head()
                    && hr.1@.0.observation().seen == after
                    && after.contains(key.base) && after.contains(hr.1@.0.observation().message)
                    && represents(hr.1@.0.observation().ticket, hr.1@.1)
                    && hr.1@.1 == 2 * (start + count as int)
                    && observations::start_bound_issued(hb, key.head_bounds)
                    && hb.1@.0 == before && hb.1@.2 == 2 * start
            },
        ensures
            batch.start == start, batch.count == count,
            batch.before == before, batch.after == after,
            batch.contiguous(consumer),
            forall |i: int| 0 <= i < count as int ==> (#[trigger] batch.items[i]) == trace.deliveries[i].1,
    {
        let items = Seq::new(count as nat, |i: int| trace.deliveries[i].1);
        let end = start + count as int;
        let tracked single;
        let tracked stop;
        if consumer.spsc_ready() {
            single = wrap_dequeue_map(claims, count as int, consumer.spsc_registry(), start);
            stop = if count < u64::MAX { Some(SpscEmptyFront::wrap(empty.tracked_unwrap())) } else { None };
            assert forall |i: int| 0 <= i < count as int implies (#[trigger] single[i]).item() == items[i] by {
                assert(items[i] == trace.deliveries[i].1);
                assert(claims[i].record().ticket == start + i);
            };
        } else {
            single = Map::tracked_empty();
            stop = None;
        }
        let tracked multi;
        let tracked vacant;
        let tracked published;
        if consumer.mp_ready() {
            consumer.bind_mp_ready();
            multi = wrap_mp_dequeue_map(consumer, pubs, count as int, start);
            vacant = if count < u64::MAX {
                Some(MpRead::single(consumer, before, after, end, vacancy, None))
            } else { None };
            let tracked (hr, hb) = head.tracked_unwrap();
            published = Some(MpHeadObservation::from_head_release(consumer, hr, Some(hb)));
            assert forall |i: int| 0 <= i < count as int implies (#[trigger] multi[i]).item() == items[i] by {
                assert(items[i] == trace.deliveries[i].1);
                assert(pubs[i].1@.0 == start + i);
            };
        } else {
            multi = Map::tracked_empty();
            vacant = None;
            published = None;
        }
        Self { start, end, count, before, after, items, single, multi, empty: stop, vacant, head: published }
    }
}

} // verus!
