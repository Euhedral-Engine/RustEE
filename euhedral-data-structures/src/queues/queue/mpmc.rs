// verus: proven
//! Multi-producer and multi-consumer handle operations.

#[cfg(verus_keep_ghost)]
mod reads;

use super::{Consumer, Multi, Queue, Role, SlotStorage};
use crate::queues::core::consumer_lock;
use crate::queues::core::trusted_drop::set_unique_core_max_consume_batch;
#[cfg(verus_keep_ghost)]
pub use reads::MpRead;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::role_types::single_consumer::{
    SpscDequeue, append_dequeue_map_increasing, wrap_dequeue_map,
};
#[cfg(verus_keep_ghost)]
use super::role_types::{
    MpDequeue, MpHeadObservation, MpOfferReceipt, append_mp_dequeue_map, head_bound_order_in_core,
    wrap_mp_dequeue_map,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_ops_types::SpscClaimed;
use crate::queues::consumer_claim::Checkout;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_claim::{FlagReleased, McIdle};
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::activation::{BoundedHandleStart, GrowingStart};
#[cfg(verus_keep_ghost)]
use crate::queues::erased_queue_types::ErasedMcBatchState as McBatchState;
use crate::queues::erased_queue_types::{
    ErasedMcBatchState, ErasedMpDequeueMap, ErasedSpscDequeueMap,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::{
    HeadRead, authenticate_pub_unique, clone_publication,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::observations::{self, StartBound};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::ConsumerMode;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

verus! {

broadcast use group_thread_view_axioms;

#[cfg(verus_keep_ghost)]
spec fn mp_batch_head_inv<T, S: SlotStorage<T>>(
    consumer: &Consumer<T, Multi, S>,
    orig_view: ThreadView,
    cur_view: ThreadView,
    total: u64,
    mp_deqs: Map<int, MpDequeue<T, S>>,
    first_bound: Option<StartBound>,
    last_read: Option<HeadRead>,
) -> bool {
    let key = consumer.arc().mp_live_shared().constant();
    &&& first_bound.is_some() == last_read.is_some()
    &&& (total > 0 ==> first_bound.is_some())
    &&& (first_bound matches Some(fb) ==> {
        let hr = last_read.unwrap();
        &&& observations::start_bound_issued(fb, key.head_bounds)
        &&& fb.1@.0.contains(orig_view)
        &&& 0 <= fb.1@.2
        &&& fb.1@.2 % 2 == 0
        &&& observations::issued(hr, key.head_reads)
        &&& hr.1@.0.observation().word == key.words.head()
        &&& hr.1@.0.observation().seen.contains(key.base)
        &&& hr.1@.0.observation().seen.contains(hr.1@.0.observation().message)
        &&& represents(hr.1@.0.observation().ticket, hr.1@.1)
        &&& hr.1@.1 % 2 == 0
        &&& cur_view.contains(hr.1@.0.observation().seen)
        &&& fb.1@.2 + 2 * total as int <= hr.1@.1
        &&& (total > 0 ==> {
            &&& fb.1@.2 <= 2 * mp_deqs[0].position()
            &&& 2 * (mp_deqs[total as int - 1].position() + 1) <= hr.1@.1
        })
    })
}

/// Join one claim's deliveries to earlier claims, retaining ticket and payload identity.
#[cfg(verus_keep_ghost)]
proof fn append_spsc_batch<T, S: SlotStorage<T>>(
    tracked prior: &mut Map<int, SpscDequeue<T, S>>,
    tracked raw: Map<int, SpscClaimed<S>>,
    reg: InstanceId,
    first: int,
    base: int,
    items: Seq<T>,
)
    requires
        0 <= base,
        0 <= first,
        forall |i: int| #[trigger] old(prior).contains_key(i) <==> 0 <= i < first,
        forall |i: int| 0 <= i < first ==> {
            let d = #[trigger] old(prior)[i];
            &&& d.registry() == reg
            &&& 0 <= d.ticket()
        },
        forall |i: int, j: int| 0 <= i < j < first ==>
            (#[trigger] old(prior)[i]).ticket() < (#[trigger] old(prior)[j]).ticket(),
        first > 0 ==> old(prior)[first - 1].ticket() < base,
        forall |i: int| #[trigger] raw.contains_key(i) <==> 0 <= i < items.len(),
        forall |i: int| 0 <= i < items.len() ==> {
            let c = #[trigger] raw[i];
            &&& c.registry() == reg
            &&& c.record().ticket == base + i
            &&& S::item(c.record().payload) == items[i]
        },
    ensures
        forall |i: int| #[trigger] final(prior).contains_key(i) <==> 0 <= i < first + items.len(),
        forall |i: int| 0 <= i < first ==> final(prior)[i] == old(prior)[i],
        forall |i: int| 0 <= i < items.len() ==> final(prior)[first + i].item() == items[i],
        forall |i: int| 0 <= i < first + items.len() ==> {
            let d = #[trigger] final(prior)[i];
            &&& d.registry() == reg
            &&& 0 <= d.ticket()
        },
        forall |i: int, j: int| 0 <= i < j < first + items.len() ==>
            (#[trigger] final(prior)[i]).ticket() < (#[trigger] final(prior)[j]).ticket(),
        first + items.len() > 0 ==> final(prior)[first + items.len() - 1].ticket() < base + items.len(),
{
    let tracked wrapped = wrap_dequeue_map(raw, items.len() as int, reg, base);
    append_dequeue_map_increasing(prior, first, wrapped, items.len() as int, reg, base);
    assert forall |i: int| 0 <= i < first + items.len() implies
        0 <= (#[trigger] prior[i]).ticket() by {
        if i < first {
            assert(prior[i] == old(prior)[i]);
        } else {
            assert(prior[i] == wrapped[i - first]);
        }
    };
    assert forall |i: int| 0 <= i < items.len() implies
        prior[first + i].item() == items[i] by {
        assert(prior[first + i] == wrapped[i]);
        assert(S::item(raw[i].record().payload) == items[i]);
    };
    if items.len() != 0 {
        assert(prior[first + items.len() - 1] == wrapped[items.len() - 1]);
    }
}

/// Per-batch multi-consumer drain step kept in a `verus!` trait so `drain_while` carries no
/// non-standard loop attributes in native builds.
trait McDrainBatch<T, S: SlotStorage<T>> {
    #[allow(
        clippy::too_many_arguments,
        reason = "erased ghost witnesses vanish from native code"
    )]
    fn drain_while_batch<F: FnMut(T), G: FnMut(&T) -> bool>(
        consumer: &Consumer<T, Multi, S>,
        consume: &mut F,
        stop: &mut G,
        total: &mut u64,
        limit: u64,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(spsc_deqs): Tracked<&mut ErasedSpscDequeueMap<T, S>>,
        Tracked(mp_deqs): Tracked<&mut ErasedMpDequeueMap<T, S>>,
        Tracked(state): Tracked<&mut ErasedMcBatchState>,
        Tracked(extra): Tracked<Option<&Checkout>>,
        Ghost(orig_view): Ghost<ThreadView>,
    ) -> (out: (bool, Ghost<Seq<T>>, Ghost<Option<T>>))
        requires
            consumer.permits_shared(extra),
            *old(total) < limit,
            old(view)@.contains(orig_view),
            forall |x: T| #[trigger] call_requires(*old(consume), (x,)),
            forall |x: &T| #[trigger] call_requires(*old(stop), (x,)),
            old(state).last_rel matches Some(rel) ==> {
                &&& rel.flag() == consumer.arc().claim_flag()
                &&& rel.history() == consumer.arc().claim_history()
                &&& rel.monotonic()
                &&& old(view)@.contains(rel.store().message_view)
                &&& rel.spsc_progress() matches Some((p, _, _))
                &&& (consumer.spsc_ready() && *old(total) > 0 ==>
                    old(spsc_deqs)[*old(total) as int - 1].ticket() < p)
            },
            *old(total) > 0 ==> old(state).last_rel.is_some(),
            consumer.spsc_ready() ==> {
                &&& (forall |i: int| #[trigger] old(spsc_deqs).contains_key(i) <==> 0 <= i < *old(total) as int)
                &&& (forall |i: int| 0 <= i < *old(total) as int ==> {
                    let d = #[trigger] old(spsc_deqs)[i];
                    &&& d.registry() == consumer.spsc_registry()
                    &&& 0 <= d.ticket()
                })
                &&& (forall |i: int, j: int| 0 <= i < j < *old(total) as int ==>
                    (#[trigger] old(spsc_deqs)[i]).ticket() < (#[trigger] old(spsc_deqs)[j]).ticket())
            },
            !consumer.spsc_ready() ==> old(spsc_deqs).dom().is_empty(),
            consumer.mp_ready() ==> {
                &&& (forall |i: int| #[trigger] old(mp_deqs).contains_key(i) <==> 0 <= i < *old(total) as int)
                &&& (forall |i: int| 0 <= i < *old(total) as int ==>
                    (#[trigger] old(mp_deqs)[i]).matches_consumer(consumer))
                &&& (forall |i: int, j: int| 0 <= i < j < *old(total) as int ==>
                    (#[trigger] old(mp_deqs)[i]).position() < (#[trigger] old(mp_deqs)[j]).position())
                &&& mp_batch_head_inv(
                    consumer, orig_view, old(view)@, *old(total),
                    *old(mp_deqs), old(state).mp_first_bound, old(state).mp_last_read,
                )
            },
            !consumer.mp_ready() ==> {
                &&& old(mp_deqs).dom().is_empty()
                &&& old(state).mp_first_bound.is_none()
                &&& old(state).mp_last_read.is_none()
            },
        ensures
            final(view)@.contains(old(view)@),
            *old(total) <= *final(total) <= limit,
            out.0 ==> *final(total) > *old(total),
            *final(consume) == *old(consume),
            *final(stop) == *old(stop),
            forall |x: T| #[trigger] call_requires(*final(consume), (x,)),
            forall |x: &T| #[trigger] call_requires(*final(stop), (x,)),
            out.1@.len() == (*final(total) - *old(total)) as int,
            forall |i: int| 0 <= i < out.1@.len() ==> {
                let item = #[trigger] out.1@[i];
                &&& call_ensures(*old(consume), (item,), ())
                &&& call_ensures(*old(stop), (&item,), false)
            },
            out.2@ matches Some(stopped_item) ==> {
                &&& !out.0
                &&& *final(total) < limit
                &&& (exists |v: &T| *v == stopped_item && #[trigger] call_ensures(*old(stop), (v,), true))
            },
            *final(total) > 0 ==> final(state).last_rel.is_some(),
            final(state).last_rel matches Some(rel) ==> {
                &&& rel.flag() == consumer.arc().claim_flag()
                &&& rel.history() == consumer.arc().claim_history()
                &&& rel.monotonic()
                &&& final(view)@.contains(rel.store().message_view)
                &&& rel.spsc_progress() matches Some((p, _, _))
                &&& (consumer.spsc_ready() && *final(total) > 0 ==>
                    final(spsc_deqs)[*final(total) as int - 1].ticket() < p)
            },
            consumer.spsc_ready() ==> {
                &&& (forall |i: int| #[trigger] final(spsc_deqs).contains_key(i) <==> 0 <= i < *final(total) as int)
                &&& (forall |i: int| 0 <= i < *old(total) as int ==> final(spsc_deqs)[i] == old(spsc_deqs)[i])
                &&& (forall |i: int| 0 <= i < out.1@.len() ==>
                    final(spsc_deqs)[*old(total) as int + i].item() == out.1@[i])
                &&& (forall |i: int| 0 <= i < *final(total) as int ==> {
                    let d = #[trigger] final(spsc_deqs)[i];
                    &&& d.registry() == consumer.spsc_registry()
                    &&& 0 <= d.ticket()
                })
                &&& (forall |i: int, j: int| 0 <= i < j < *final(total) as int ==>
                    (#[trigger] final(spsc_deqs)[i]).ticket() < (#[trigger] final(spsc_deqs)[j]).ticket())
            },
            !consumer.spsc_ready() ==> final(spsc_deqs).dom().is_empty(),
            consumer.mp_ready() ==> {
                &&& (forall |i: int| #[trigger] final(mp_deqs).contains_key(i) <==> 0 <= i < *final(total) as int)
                &&& (forall |i: int| 0 <= i < *old(total) as int ==> final(mp_deqs)[i] == old(mp_deqs)[i])
                &&& (forall |i: int| 0 <= i < out.1@.len() ==>
                    final(mp_deqs)[*old(total) as int + i].item() == out.1@[i])
                &&& (forall |i: int| 0 <= i < *final(total) as int ==>
                    (#[trigger] final(mp_deqs)[i]).matches_consumer(consumer))
                &&& (forall |i: int, j: int| 0 <= i < j < *final(total) as int ==>
                    (#[trigger] final(mp_deqs)[i]).position() < (#[trigger] final(mp_deqs)[j]).position())
                &&& mp_batch_head_inv(
                    consumer, orig_view, final(view)@, *final(total),
                    *final(mp_deqs), final(state).mp_first_bound, final(state).mp_last_read,
                )
            },
            !consumer.mp_ready() ==> {
                &&& final(mp_deqs).dom().is_empty()
                &&& final(state).mp_first_bound.is_none()
                &&& final(state).mp_last_read.is_none()
            },
        opens_invariants any;
}

} // verus!

#[verus_verify]
impl<T, P: Role, S: SlotStorage<T>> Queue<T, P, Multi, S> {
    /// Caps how many elements one consumer takes per lock hold. A `drain` above the cap releases the
    /// lock between batches so other consumers can interleave.
    ///
    /// # Panics
    ///
    /// Panics if `batch` is zero, or if a producer or consumer handle has already been created.
    #[verus_spec(out =>
        requires
            batch > 0,
        ensures
            out.max_consume_batch_spec() == batch,
            out.queue_id() == self.queue_id(),
            out.requested_bounded_capacity() == self.requested_bounded_capacity(),
            out.configured_ring_slots() == self.configured_ring_slots(),
            out.pool_limit() == self.pool_limit(),
            out.spsc_ready() == self.spsc_ready(),
            self.spsc_ready() ==> out.spsc_registry() == self.spsc_registry(),
            out.mp_ready() == self.mp_ready(),
            out.has_shared_checkout() == self.has_shared_checkout(),
            out.shared_consumption() == self.shared_consumption(),
            forall |idle: McIdle| #[trigger] out.reserved_consumption(idle)
                == self.reserved_consumption(idle),
            forall |view: ThreadView| #[trigger] out.consumer_checkout_ready(view)
                == self.consumer_checkout_ready(view),
            forall |view: ThreadView| #[trigger] out.producer_checkout_ready(view)
                == self.producer_checkout_ready(view),
            forall |max: usize, start: GrowingStart<T, S>|
                #[trigger] out.starts_growing(max, start) == self.starts_growing(max, start),
            forall |cap: u64, start: BoundedHandleStart<T, S>|
                #[trigger] out.starts_bounded_free(cap, start) == self.starts_bounded_free(cap, start),
    )]
    pub fn with_max_consume_batch(self, batch: u64) -> Self {
        proof_decl! {
            let ghost orig = self;
            Multi::permits_shared_ownership();
            self.expose_mc_protocol();
            self.bind_arc();
            (&*self.core).with_batch_limit_preserves(batch);
        }
        let Self {
            mut core,
            roles,
            checkout,
        } = self;
        assert!(batch > 0, "max consume batch must be positive");
        set_unique_core_max_consume_batch(&mut core, batch);
        let out = Self {
            core,
            roles,
            checkout,
        };
        proof_decl! {
            out.bind_arc();
            Self::preserve_queue_with_batch(&orig, &out, batch);
        }
        out
    }

    #[verus_spec(batch =>
        ensures
            batch == self.max_consume_batch_spec(),
            batch > 0,
        opens_invariants none
        no_unwind
    )]
    pub fn max_consume_batch(&self) -> u64 {
        proof! {
            self.bind_arc();
            self.bind_queue_fields();
        }
        self.core.max_consume_batch()
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Consumer<T, Multi, S> {
    /// Removes and returns the first item if it has been published.
    /// Returns `None` if the front item is unavailable or another consumer is active.
    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(extra): Tracked<Option<&Checkout>>,
            Tracked(idle): Tracked<Option<McIdle>>,
            Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>
            -> out: (
                Tracked<Option<SpscDequeue<T, S>>>,
                Tracked<Option<MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Tracked<Option<McIdle>>,
                Tracked<MpRead<T, S>>,
            )
        requires
            idle matches Some(token) ==> self.reserved_consumption(token),
            idle.is_none() ==> self.permits_shared(extra),
            front matches Some(offer) ==> self.mp_ready() && offer.visible_to(self, old(view)@),
        ensures
            self.mp_ready() ==> {
                let read = out.4@;
                &&& read.issued_for(self, old(view)@, final(view)@)
                &&& read.item() == result
                &&& read.busy() == read.position().is_none()
                &&& !(read.busy() && read.unavailable())
                &&& result.is_none() == (read.busy() || read.unavailable())
                &&& (idle matches Some(token) ==> read.position() == Some(token.published()))
                &&& (front matches Some(offer) ==> read.position() == Some(offer.slot_position())
                    ==> result.is_some() && result == offer.item())
            },
            out.3@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& out.3@ matches Some(next)
                &&& self.reserved_consumption(next)
                &&& next.published() == token.published() + (if result.is_some() { 1int } else { 0int })
                &&& (front matches Some(offer) ==> offer.slot_position() == token.published() ==> {
                    &&& result.is_some()
                    &&& result == offer.item()
                    &&& out.1@.unwrap().position() == offer.slot_position()
                })
            },
            final(view)@.contains(old(view)@),
            self.spsc_ready() ==> (result.is_some() == out.0@.is_some()),
            !self.spsc_ready() ==> out.0@.is_none(),
            self.mp_ready() ==> (result.is_some() == out.1@.is_some()),
            !self.mp_ready() ==> out.1@.is_none(),
            self.mp_ready() ==> (result.is_some() == out.2@.is_some()),
            !self.mp_ready() ==> out.2@.is_none(),
            result matches Some(v) ==> {
                &&& (self.spsc_ready() ==> {
                    &&& out.0@ matches Some(deq)
                    &&& deq.registry() == self.spsc_registry()
                    &&& 0 <= deq.ticket()
                    &&& deq.item() == v
                })
                &&& (self.mp_ready() ==> {
                    &&& out.1@ matches Some(deq)
                    &&& deq.matches_consumer(self)
                    &&& 0 <= deq.position()
                    &&& out.4@.position() == Some(deq.position())
                    &&& deq.item() == v
                    &&& out.2@ matches Some(obs)
                    &&& obs.matches_consumer(self)
                    &&& obs.position() == 2 * (deq.position() + 1)
                    &&& obs.prior_position() == Some(2 * deq.position())
                    &&& obs.release_before() matches Some(b) && b.contains(old(view)@)
                    &&& final(view)@.contains(obs.seen_at())
                })
            },
        opens_invariants any
    )]
    pub fn poll(&self) -> Option<T> {
        proof_decl! {
            Multi::permits_shared_ownership();
            self.bind_arc();
            self.expose_mc_protocol();
            self.expose_ready_flags();
            (&*self.core).expose_consumer_mode();
            let ghost orig_view = view@;
            self.expose_consumption(extra);
            let tracked mut exclusive;
            let tracked mut next = None;
            let tracked right_opt;
            let tracked mut vacant = None;
            let tracked mut published = None;
            let tracked _refused;
            let tracked mut out_spsc: Option<SpscDequeue<T, S>> = None;
            let tracked mut out_mp: Option<MpDequeue<T, S>> = None;
            let tracked mut out_head: Option<MpHeadObservation> = None;
        }
        let acquired = {
            proof_with! { Tracked(&mut *view), Tracked(extra), Tracked(idle), Tracked(None) => (Tracked(right_opt), Tracked(_refused), Tracked(exclusive)) }
            self.core.try_acquire_consumer_lock_at()
        };
        let item = if acquired {
            let lock = self.core.consumer_lock_guard();
            proof_decl! {
                let tracked right = right_opt.tracked_unwrap();
                let tracked c1 = create_open_invariant_credit();
                let tracked c2 = create_open_invariant_credit();
                let tracked c3 = create_open_invariant_credit();
                let tracked c4 = create_open_invariant_credit();
                let tracked (claim, mut op_view, Ghost(head_id), mut active, mut reader) =
                    (&*self.core).unpark_mc_active(right, c1, c2, c3, c4);
                let ghost after_lock = op_view@;
                let ghost orig_head = right.2.unwrap().physical()@.published;
                if let Some(offer) = front {
                    offer.expose_visible(self, orig_view);
                    let tracked proto = self.core.borrow_mp_protocol();
                    let tracked pr = clone_publication(
                        proto.shared.borrow(), create_open_invariant_credit(), offer.pub_receipt.tracked_borrow(),
                    );
                    ThreadView::contains_trans(after_lock, orig_view, pr.1@.4);
                    active.mp.tracked_borrow_mut().cursor.expected = Some(pr);
                    if offer.slot_position() == orig_head {
                        assert(active.mp.unwrap().cursor.visible_front(self.arc().mp_live_shared().constant(), after_lock));
                    }
                }
                let tracked raw_claim;
                let tracked _raw_empty;
                let tracked raw_mp;
                let tracked raw_head;
            }
            // SAFETY: `lock` keeps this caller the sole active consumer until released.
            let item = unsafe {
                proof_with! {
                    Tracked(&mut active), Tracked(&mut reader), Tracked(&mut op_view)
                    => (Tracked(raw_claim), Tracked(_raw_empty), Tracked(raw_mp), Tracked(raw_head))
                }
                self.core.sc_poll()
            };
            proof_decl! {
                let ghost after_poll = op_view@;
                if let Some(offer) = front {
                    if offer.slot_position() == orig_head {
                        let tracked proto = self.core.borrow_mp_protocol();
                        authenticate_pub_unique(
                            proto.shared.borrow(), create_open_invariant_credit(),
                            raw_mp.tracked_borrow(), offer.pub_receipt.tracked_borrow(),
                        );
                    }
                }
                if self.mp_ready() {
                    if item.is_some() {
                        let tracked proto = self.core.borrow_mp_protocol();
                        published = Some(clone_publication(
                            proto.shared.borrow(), create_open_invariant_credit(), raw_mp.tracked_borrow(),
                        ));
                    } else {
                        let tracked read = active.mp.tracked_borrow_mut().cursor.vacancy.tracked_take();
                        ThreadView::contains_trans(read.observed_from(), after_lock, orig_view);
                        vacant = Some(read);
                    }
                }
                ThreadView::contains_trans(after_poll, after_lock, claim@.2);
                let tracked p1 = create_open_invariant_credit();
                let tracked p2 = create_open_invariant_credit();
                let tracked p3 = create_open_invariant_credit();
                let tracked returned = (&*self.core).park_mc_active(
                    claim, head_id, active, reader, &mut op_view, p1, p2, p3,
                );
                *view = op_view;
                let tracked _released;
            }
            {
                proof_with! { Tracked(returned), Tracked(&mut *view), Tracked(&mut exclusive) => Tracked(_released) }
                consumer_lock::finish_consumer_lock_with_right(lock);
            }
            proof_decl! {
                if exclusive.is_some() {
                    next = Some(McIdle::after_release(exclusive.tracked_unwrap(), *view, _released));
                    assert(self.reserved_consumption(next.unwrap()));
                    assert(next.unwrap().published() == orig_head + (if item.is_some() { 1int } else { 0int }));
                }
                ThreadView::contains_trans(view@, op_view@, after_poll);
                ThreadView::contains_trans(view@, after_poll, after_lock);
                ThreadView::contains_trans(view@, after_lock, orig_view);
                if raw_claim.is_some() {
                    out_spsc = Some(SpscDequeue::wrap(raw_claim.tracked_unwrap()));
                }
                if raw_mp.is_some() {
                    out_mp = Some(MpDequeue::from_pub_receipt(self, raw_mp.tracked_unwrap()));
                }
                if raw_head.is_some() {
                    let tracked (hr, hb) = raw_head.tracked_unwrap();
                    out_head = Some(MpHeadObservation::from_head_release(self, hr, Some(hb)));
                }
            }
            item
        } else {
            None
        };
        proof_decl! {
            let tracked read = MpRead { refused: _refused, vacant, published };
            read.expose(self, orig_view, view@);
        }
        proof_with! { |= (Tracked(out_spsc), Tracked(out_mp), Tracked(out_head), Tracked(next), Tracked(read)) }
        item
    }

    /// Runs `look` on the first item if it has been published, returning `Err(look)` untouched if
    /// the front item is unavailable or another consumer is active.
    #[inline(always)]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(extra): Tracked<Option<&Checkout>>,
            Tracked(idle): Tracked<Option<McIdle>>,
            Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>
            -> out: (Ghost<Option<T>>, Tracked<Option<McIdle>>, Tracked<MpRead<T, S>>)
        requires
            idle matches Some(token) ==> self.reserved_consumption(token),
            idle.is_none() ==> self.permits_shared(extra),
            front matches Some(offer) ==> self.mp_ready() && offer.visible_to(self, old(view)@),
            forall |x: &T| #[trigger] call_requires(look, (x,)),
        ensures
            self.mp_ready() ==> {
                let read = out.2@;
                &&& read.issued_for(self, old(view)@, final(view)@)
                &&& read.item() == out.0@
                &&& read.busy() == read.position().is_none()
                &&& !(read.busy() && read.unavailable())
                &&& out.0@.is_none() == (read.busy() || read.unavailable())
                &&& (idle matches Some(token) ==> read.position() == Some(token.published()))
                &&& (front matches Some(offer) ==> read.position() == Some(offer.slot_position())
                    ==> out.0@.is_some() && out.0@ == offer.item())
            },
            out.1@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& out.1@ matches Some(next)
                &&& self.reserved_consumption(next)
                &&& next.published() == token.published()
                &&& (front matches Some(offer) ==> offer.slot_position() == token.published() ==> {
                    &&& out.0@.is_some()
                    &&& out.0@ == offer.item()
                })
            },
            final(view)@.contains(old(view)@),
            out.0@.is_some() == result.is_ok(),
            result matches Ok(r) ==> out.0@ matches Some(item)
                && (exists |v: &T| *v == item && #[trigger] call_ensures(look, (v,), r)),
            result matches Err(back) ==> back == look,
        opens_invariants any
    )]
    pub(in crate::queues) fn peek_with_inner<R, F: FnOnce(&T) -> R>(
        &self,
        look: F,
    ) -> Result<R, F> {
        proof_decl! {
            Multi::permits_shared_ownership();
            self.bind_arc();
            self.expose_mc_protocol();
            self.expose_ready_flags();
            (&*self.core).expose_consumer_mode();
            let ghost orig_view = view@;
            self.expose_consumption(extra);
            let tracked mut exclusive;
            let tracked mut next = None;
            let tracked right_opt;
            let tracked mut vacant = None;
            let tracked mut published = None;
            let tracked _refused;
            let ghost mut obs: Option<T> = None;
        }
        let acquired = {
            proof_with! { Tracked(&mut *view), Tracked(extra), Tracked(idle), Tracked(None) => (Tracked(right_opt), Tracked(_refused), Tracked(exclusive)) }
            self.core.try_acquire_consumer_lock_at()
        };
        let outcome = if acquired {
            let lock = self.core.consumer_lock_guard();
            proof_decl! {
                let tracked right = right_opt.tracked_unwrap();
                let tracked c1 = create_open_invariant_credit();
                let tracked c2 = create_open_invariant_credit();
                let tracked c3 = create_open_invariant_credit();
                let tracked c4 = create_open_invariant_credit();
                let tracked (claim, mut op_view, Ghost(head_id), mut active, mut reader) =
                    (&*self.core).unpark_mc_active(right, c1, c2, c3, c4);
                let ghost after_lock = op_view@;
                let ghost orig_head = right.2.unwrap().physical()@.published;
                if let Some(offer) = front {
                    offer.expose_visible(self, orig_view);
                    let tracked proto = self.core.borrow_mp_protocol();
                    let tracked pr = clone_publication(
                        proto.shared.borrow(), create_open_invariant_credit(), offer.pub_receipt.tracked_borrow(),
                    );
                    ThreadView::contains_trans(after_lock, orig_view, pr.1@.4);
                    active.mp.tracked_borrow_mut().cursor.expected = Some(pr);
                    if offer.slot_position() == orig_head {
                        assert(active.mp.unwrap().cursor.visible_front(self.arc().mp_live_shared().constant(), after_lock));
                    }
                }
            }
            // SAFETY: `lock` keeps this caller the sole active consumer until released below.
            let outcome = unsafe {
                proof_with! {
                    Tracked(&mut active), Tracked(&mut reader), Tracked(&mut op_view)
                    => Ghost(obs)
                }
                self.core.sc_peek_with(look)
            };
            proof_decl! {
                let ghost after_peek = op_view@;
                if let Some(offer) = front {
                    if offer.slot_position() == orig_head {
                        let tracked proto = self.core.borrow_mp_protocol();
                        authenticate_pub_unique(
                            proto.shared.borrow(), create_open_invariant_credit(),
                            &active.mp.tracked_borrow().held.tracked_borrow().meta.receipt, offer.pub_receipt.tracked_borrow(),
                        );
                    }
                }
                if self.mp_ready() {
                    if outcome.is_ok() {
                        let tracked proto = self.core.borrow_mp_protocol();
                        published = Some(clone_publication(
                            proto.shared.borrow(), create_open_invariant_credit(), &active.mp.tracked_borrow().held.tracked_borrow().meta.receipt,
                        ));
                    } else {
                        let tracked read = active.mp.tracked_borrow_mut().cursor.vacancy.tracked_take();
                        ThreadView::contains_trans(read.observed_from(), after_lock, orig_view);
                        vacant = Some(read);
                    }
                }
                ThreadView::contains_trans(after_peek, after_lock, claim@.2);
                if (&*self.core).consumer_mode() is LiveMp {
                    ThreadView::contains_trans(after_peek, after_lock, reader.unwrap()@.seen);
                }
                let tracked p1 = create_open_invariant_credit();
                let tracked p2 = create_open_invariant_credit();
                let tracked p3 = create_open_invariant_credit();
                let tracked returned = (&*self.core).park_mc_active(
                    claim, head_id, active, reader, &mut op_view, p1, p2, p3,
                );
                *view = op_view;
                let tracked _released;
            }
            {
                proof_with! { Tracked(returned), Tracked(&mut *view), Tracked(&mut exclusive) => Tracked(_released) }
                consumer_lock::finish_consumer_lock_with_right(lock);
            }
            proof_decl! {
                if exclusive.is_some() {
                    next = Some(McIdle::after_release(exclusive.tracked_unwrap(), *view, _released));
                    assert(self.reserved_consumption(next.unwrap()));
                    assert(next.unwrap().published() == orig_head);
                }
                ThreadView::contains_trans(view@, op_view@, after_peek);
                ThreadView::contains_trans(view@, after_peek, after_lock);
                ThreadView::contains_trans(view@, after_lock, orig_view);
            }
            outcome
        } else {
            Err(look)
        };
        proof_decl! {
            let tracked read = MpRead { refused: _refused, vacant, published };
            read.expose(self, orig_view, view@);
        }
        proof_with! { |= (Ghost(obs), Tracked(next), Tracked(read)) }
        outcome
    }

    /// Runs `look` on the first item if it has been published, leaving it queued.
    /// Returns `None` if the front item is unavailable or another consumer is active.
    #[inline]
    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(extra): Tracked<Option<&Checkout>>,
            Tracked(idle): Tracked<Option<McIdle>>,
            Tracked(front): Tracked<Option<&MpOfferReceipt<T, S>>>
            -> out: (Ghost<Option<T>>, Tracked<Option<McIdle>>, Tracked<MpRead<T, S>>)
        requires
            idle matches Some(token) ==> self.reserved_consumption(token),
            idle.is_none() ==> self.permits_shared(extra),
            front matches Some(offer) ==> self.mp_ready() && offer.visible_to(self, old(view)@),
            forall |x: &T| #[trigger] call_requires(look, (x,)),
        ensures
            self.mp_ready() ==> {
                let read = out.2@;
                &&& read.issued_for(self, old(view)@, final(view)@)
                &&& read.item() == out.0@
                &&& read.busy() == read.position().is_none()
                &&& !(read.busy() && read.unavailable())
                &&& out.0@.is_none() == (read.busy() || read.unavailable())
                &&& (idle matches Some(token) ==> read.position() == Some(token.published()))
                &&& (front matches Some(offer) ==> read.position() == Some(offer.slot_position())
                    ==> out.0@.is_some() && out.0@ == offer.item())
            },
            out.1@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& out.1@ matches Some(next)
                &&& self.reserved_consumption(next)
                &&& next.published() == token.published()
                &&& (front matches Some(offer) ==> offer.slot_position() == token.published() ==> {
                    &&& out.0@.is_some()
                    &&& out.0@ == offer.item()
                })
            },
            final(view)@.contains(old(view)@),
            out.0@.is_some() == result.is_some(),
            result matches Some(r) ==> out.0@ matches Some(item)
                && (exists |v: &T| *v == item && #[trigger] call_ensures(look, (v,), r)),
        opens_invariants any
    )]
    pub fn peek_with<R>(&self, look: impl FnOnce(&T) -> R) -> Option<R> {
        proof_decl! {
            let ghost orig_look = look;
            let ghost obs;
            let tracked next;
            let tracked read;
        }
        let outcome = {
            proof_with! { Tracked(view), Tracked(extra), Tracked(idle), Tracked(front) => (Ghost(obs), Tracked(next), Tracked(read)) }
            self.peek_with_inner(look)
        };
        proof_decl! {
            let ghost outcome_snap = outcome;
        }
        let result = outcome.ok();
        proof_decl! {
            if result is Some {
                let ghost r = result->Some_0;
                assert(outcome_snap is Ok && outcome_snap->Ok_0 == r);
                let ghost w = choose |v: &T| *v == obs.unwrap() && #[trigger] call_ensures(orig_look, (v,), r);
                assert(*w == obs.unwrap() && call_ensures(orig_look, (w,), r));
            }
        }
        proof_with! { |= (Ghost(obs), Tracked(next), Tracked(read)) }
        result
    }

    /// Hands up to `limit` elements to `consume` in FIFO order and returns how many.
    /// Stops at the first unavailable item or when another consumer is active.
    /// Publishes progress at chunk crossings and when each batch ends.
    #[inline]
    #[verus_spec(total =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(extra): Tracked<Option<&Checkout>>
            -> out: (
                Tracked<Map<int, SpscDequeue<T, S>>>,
                Tracked<Map<int, MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Ghost<Seq<T>>,
            )
        requires
            self.permits_shared(extra),
            limit == 0 || (forall |x: T| #[trigger] call_requires(consume, (x,))),
        ensures
            final(view)@.contains(old(view)@),
            total <= limit,
            out.3@.len() == total as int,
            forall |i: int| 0 <= i < total as int ==>
                call_ensures(consume, (#[trigger] out.3@[i],), ()),
            self.spsc_ready() ==> {
                &&& (forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < total as int)
                &&& (forall |i: int| 0 <= i < total as int ==> {
                    let d = #[trigger] out.0@[i];
                    &&& d.registry() == self.spsc_registry()
                    &&& 0 <= d.ticket()
                    &&& d.item() == out.3@[i]
                })
                &&& (forall |i: int, j: int| 0 <= i < j < total as int ==>
                    (#[trigger] out.0@[i]).ticket() < (#[trigger] out.0@[j]).ticket())
            },
            !self.spsc_ready() ==> out.0@.dom().is_empty(),
            self.mp_ready() ==> {
                &&& (forall |i: int| #[trigger] out.1@.contains_key(i) <==> 0 <= i < total as int)
                &&& (forall |i: int| 0 <= i < total as int ==> {
                    let d = #[trigger] out.1@[i];
                    &&& d.matches_consumer(self)
                    &&& d.item() == out.3@[i]
                })
                &&& (forall |i: int, j: int| 0 <= i < j < total as int ==>
                    (#[trigger] out.1@[i]).position() < (#[trigger] out.1@[j]).position())
                &&& (total > 0 ==> out.2@.is_some())
                &&& (out.2@ matches Some(obs) ==> {
                    &&& obs.matches_consumer(self)
                    &&& obs.release_before() matches Some(b) && b.contains(old(view)@)
                    &&& final(view)@.contains(obs.seen_at())
                    &&& obs.prior_position() matches Some(p0) && 0 <= p0 && p0 + 2 * total as int <= obs.position()
                    &&& (total > 0 ==> {
                        &&& obs.prior_position().unwrap() <= 2 * out.1@[0].position()
                        &&& 2 * (out.1@[total as int - 1].position() + 1) <= obs.position()
                    })
                })
            },
            !self.mp_ready() ==> out.1@.dom().is_empty() && out.2@.is_none(),
        opens_invariants any
    )]
    pub fn drain(&self, consume: impl FnMut(T), limit: u64) -> u64 {
        proof_decl! {
            let tracked spsc_deqs;
            let tracked mp_deqs;
            let tracked head_obs;
            let ghost items;
            let ghost _stopped;
        }
        let never_stop = verus_exec_expr! { |_x: &T| -> (res: bool) ensures !res { false } };
        let total = {
            proof_with! {
                Tracked(view), Tracked(extra) => (Tracked(spsc_deqs), Tracked(mp_deqs), Tracked(head_obs), Ghost(items), Ghost(_stopped))
            }
            self.drain_while(consume, never_stop, limit)
        };
        proof_with! { |= (Tracked(spsc_deqs), Tracked(mp_deqs), Tracked(head_obs), Ghost(items)) }
        total
    }

    /// [`drain`](Self::drain) without a limit.
    #[inline]
    #[verus_spec(total =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(extra): Tracked<Option<&Checkout>>
            -> out: (
                Tracked<Map<int, SpscDequeue<T, S>>>,
                Tracked<Map<int, MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Ghost<Seq<T>>,
            )
        requires
            self.permits_shared(extra),
            forall |x: T| #[trigger] call_requires(consume, (x,)),
        ensures
            final(view)@.contains(old(view)@),
            out.3@.len() == total as int,
            forall |i: int| 0 <= i < total as int ==>
                call_ensures(consume, (#[trigger] out.3@[i],), ()),
            self.spsc_ready() ==> {
                &&& (forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < total as int)
                &&& (forall |i: int| 0 <= i < total as int ==> {
                    let d = #[trigger] out.0@[i];
                    &&& d.registry() == self.spsc_registry()
                    &&& 0 <= d.ticket()
                    &&& d.item() == out.3@[i]
                })
                &&& (forall |i: int, j: int| 0 <= i < j < total as int ==>
                    (#[trigger] out.0@[i]).ticket() < (#[trigger] out.0@[j]).ticket())
            },
            !self.spsc_ready() ==> out.0@.dom().is_empty(),
            self.mp_ready() ==> {
                &&& (forall |i: int| #[trigger] out.1@.contains_key(i) <==> 0 <= i < total as int)
                &&& (forall |i: int| 0 <= i < total as int ==> {
                    let d = #[trigger] out.1@[i];
                    &&& d.matches_consumer(self)
                    &&& d.item() == out.3@[i]
                })
                &&& (forall |i: int, j: int| 0 <= i < j < total as int ==>
                    (#[trigger] out.1@[i]).position() < (#[trigger] out.1@[j]).position())
                &&& (total > 0 ==> out.2@.is_some())
                &&& (out.2@ matches Some(obs) ==> {
                    &&& obs.matches_consumer(self)
                    &&& obs.release_before() matches Some(b) && b.contains(old(view)@)
                    &&& final(view)@.contains(obs.seen_at())
                    &&& obs.prior_position() matches Some(p0) && 0 <= p0 && p0 + 2 * total as int <= obs.position()
                    &&& (total > 0 ==> {
                        &&& obs.prior_position().unwrap() <= 2 * out.1@[0].position()
                        &&& 2 * (out.1@[total as int - 1].position() + 1) <= obs.position()
                    })
                })
            },
            !self.mp_ready() ==> out.1@.dom().is_empty() && out.2@.is_none(),
        opens_invariants any
    )]
    pub fn drain_all(&self, consume: impl FnMut(T)) -> u64 {
        proof_decl! {
            let tracked spsc_deqs;
            let tracked mp_deqs;
            let tracked head_obs;
            let ghost items;
        }
        let total = {
            proof_with! {
                Tracked(view), Tracked(extra) => (Tracked(spsc_deqs), Tracked(mp_deqs), Tracked(head_obs), Ghost(items))
            }
            self.drain(consume, u64::MAX)
        };
        proof_with! { |= (Tracked(spsc_deqs), Tracked(mp_deqs), Tracked(head_obs), Ghost(items)) }
        total
    }

    /// Like [`drain`](Self::drain), but stops before the first element for which `stop` returns true,
    /// leaving it queued.
    #[inline]
    #[verus_spec(total =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(extra): Tracked<Option<&Checkout>>
            -> out: (
                Tracked<Map<int, SpscDequeue<T, S>>>,
                Tracked<Map<int, MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Ghost<Seq<T>>,
                Ghost<Option<T>>,
            )
        requires
            self.permits_shared(extra),
            limit == 0 || (forall |x: T| #[trigger] call_requires(consume, (x,))),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(stop, (x,))),
        ensures
            final(view)@.contains(old(view)@),
            total <= limit,
            out.3@.len() == total as int,
            forall |i: int| 0 <= i < total as int ==> {
                let item = #[trigger] out.3@[i];
                &&& call_ensures(consume, (item,), ())
                &&& call_ensures(stop, (&item,), false)
            },
            out.4@ matches Some(stopped_item) ==> {
                &&& total < limit
                &&& (exists |v: &T| *v == stopped_item && #[trigger] call_ensures(stop, (v,), true))
            },
            self.spsc_ready() ==> {
                &&& (forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < total as int)
                &&& (forall |i: int| 0 <= i < total as int ==> {
                    let d = #[trigger] out.0@[i];
                    &&& d.registry() == self.spsc_registry()
                    &&& 0 <= d.ticket()
                    &&& d.item() == out.3@[i]
                })
                &&& (forall |i: int, j: int| 0 <= i < j < total as int ==>
                    (#[trigger] out.0@[i]).ticket() < (#[trigger] out.0@[j]).ticket())
            },
            !self.spsc_ready() ==> out.0@.dom().is_empty(),
            self.mp_ready() ==> {
                &&& (forall |i: int| #[trigger] out.1@.contains_key(i) <==> 0 <= i < total as int)
                &&& (forall |i: int| 0 <= i < total as int ==> {
                    let d = #[trigger] out.1@[i];
                    &&& d.matches_consumer(self)
                    &&& d.item() == out.3@[i]
                })
                &&& (forall |i: int, j: int| 0 <= i < j < total as int ==>
                    (#[trigger] out.1@[i]).position() < (#[trigger] out.1@[j]).position())
                &&& (total > 0 ==> out.2@.is_some())
                &&& (out.2@ matches Some(obs) ==> {
                    &&& obs.matches_consumer(self)
                    &&& obs.release_before() matches Some(b) && b.contains(old(view)@)
                    &&& final(view)@.contains(obs.seen_at())
                    &&& obs.prior_position() matches Some(p0) && 0 <= p0 && p0 + 2 * total as int <= obs.position()
                    &&& (total > 0 ==> {
                        &&& obs.prior_position().unwrap() <= 2 * out.1@[0].position()
                        &&& 2 * (out.1@[total as int - 1].position() + 1) <= obs.position()
                    })
                })
            },
            !self.mp_ready() ==> out.1@.dom().is_empty() && out.2@.is_none(),
        opens_invariants any
    )]
    pub fn drain_while(
        &self,
        mut consume: impl FnMut(T),
        mut stop: impl FnMut(&T) -> bool,
        limit: u64,
    ) -> u64 {
        proof_decl! {
            let tracked spsc_deqs;
            let tracked mp_deqs;
            let tracked out_head;
            let ghost items;
            let ghost stopped_item;
        }
        let total = {
            proof_with! {
                Tracked(view), Tracked(extra) => (Tracked(spsc_deqs), Tracked(mp_deqs), Tracked(out_head), Ghost(items), Ghost(stopped_item))
            }
            self.drain_while_mut(&mut consume, &mut stop, limit)
        };
        proof_with! { |= (Tracked(spsc_deqs), Tracked(mp_deqs), Tracked(out_head), Ghost(items), Ghost(stopped_item)) }
        total
    }

    /// Borrowed-callback implementation shared by [`Self::drain_while`] and partitioned drains.
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(total =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(extra): Tracked<Option<&Checkout>>
            -> out: (
                Tracked<Map<int, SpscDequeue<T, S>>>,
                Tracked<Map<int, MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Ghost<Seq<T>>,
                Ghost<Option<T>>,
            )
        requires
            self.permits_shared(extra),
            limit == 0 || (forall |x: T| #[trigger] call_requires(*old(consume), (x,))),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(*old(stop), (x,))),
        ensures
            final(view)@.contains(old(view)@),
            *final(consume) == *old(consume),
            *final(stop) == *old(stop),
            total <= limit,
            out.3@.len() == total as int,
            forall |i: int| 0 <= i < total as int ==> {
                let item = #[trigger] out.3@[i];
                &&& call_ensures(*old(consume), (item,), ())
                &&& call_ensures(*old(stop), (&item,), false)
            },
            out.4@ matches Some(stopped_item) ==> {
                &&& total < limit
                &&& (exists |v: &T| *v == stopped_item && #[trigger] call_ensures(*old(stop), (v,), true))
            },
            self.spsc_ready() ==> {
                &&& (forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < total as int)
                &&& (forall |i: int| 0 <= i < total as int ==> {
                    let d = #[trigger] out.0@[i];
                    &&& d.registry() == self.spsc_registry()
                    &&& 0 <= d.ticket()
                    &&& d.item() == out.3@[i]
                })
                &&& (forall |i: int, j: int| 0 <= i < j < total as int ==>
                    (#[trigger] out.0@[i]).ticket() < (#[trigger] out.0@[j]).ticket())
            },
            !self.spsc_ready() ==> out.0@.dom().is_empty(),
            self.mp_ready() ==> {
                &&& (forall |i: int| #[trigger] out.1@.contains_key(i) <==> 0 <= i < total as int)
                &&& (forall |i: int| 0 <= i < total as int ==> {
                    let d = #[trigger] out.1@[i];
                    &&& d.matches_consumer(self)
                    &&& d.item() == out.3@[i]
                })
                &&& (forall |i: int, j: int| 0 <= i < j < total as int ==>
                    (#[trigger] out.1@[i]).position() < (#[trigger] out.1@[j]).position())
                &&& (total > 0 ==> out.2@.is_some())
                &&& (out.2@ matches Some(obs) ==> {
                    &&& obs.matches_consumer(self)
                    &&& obs.release_before() matches Some(b) && b.contains(old(view)@)
                    &&& final(view)@.contains(obs.seen_at())
                    &&& obs.prior_position() matches Some(p0) && 0 <= p0 && p0 + 2 * total as int <= obs.position()
                    &&& (total > 0 ==> {
                        &&& obs.prior_position().unwrap() <= 2 * out.1@[0].position()
                        &&& 2 * (out.1@[total as int - 1].position() + 1) <= obs.position()
                    })
                })
            },
            !self.mp_ready() ==> out.1@.dom().is_empty() && out.2@.is_none(),
        opens_invariants any
    )]
    pub(in crate::queues) fn drain_while_mut<F: FnMut(T), G: FnMut(&T) -> bool>(
        &self,
        consume: &mut F,
        stop: &mut G,
        limit: u64,
    ) -> u64 {
        proof_decl! {
            let ghost orig_view = view@;
            let ghost orig_consume = *consume;
            let ghost orig_stop = *stop;
            let tracked mut spsc_deqs = Map::<int, SpscDequeue<T, S>>::tracked_empty();
            let tracked mut mp_deqs = Map::<int, MpDequeue<T, S>>::tracked_empty();
            let tracked mut batch_state = McBatchState {
                last_rel: None,
                mp_first_bound: None,
                mp_last_read: None,
            };
            let ghost mut items = Seq::<T>::empty();
            let ghost mut stopped_item: Option<T> = None;
            ThreadView::contains_refl(orig_view);
        }
        let mut total = 0u64;
        verus_exec_expr! {
            while total < limit
                invariant_except_break
                    stopped_item.is_none(),
                invariant
                    self.permits_shared(extra),
                    total <= limit,
                    view@.contains(orig_view),
                    *consume == orig_consume,
                    *stop == orig_stop,
                    limit == 0 || (forall |x: T| #[trigger] call_requires(*consume, (x,))),
                    limit == 0 || (forall |x: &T| #[trigger] call_requires(*stop, (x,))),
                    items.len() == total as int,
                    forall |i: int| 0 <= i < total as int ==> {
                        let item = #[trigger] items[i];
                        &&& call_ensures(orig_consume, (item,), ())
                        &&& call_ensures(orig_stop, (&item,), false)
                    },
                    stopped_item matches Some(si) ==> {
                        &&& total < limit
                        &&& (exists |v: &T| *v == si && #[trigger] call_ensures(orig_stop, (v,), true))
                    },
                    total > 0 ==> batch_state.last_rel.is_some(),
                    batch_state.last_rel matches Some(rel) ==> {
                        &&& rel.flag() == self.arc().claim_flag()
                        &&& rel.history() == self.arc().claim_history()
                        &&& rel.monotonic()
                        &&& view@.contains(rel.store().message_view)
                        &&& rel.spsc_progress() matches Some((p, _, _))
                        &&& (self.spsc_ready() && total > 0 ==>
                            spsc_deqs[total as int - 1].ticket() < p)
                    },
                    self.spsc_ready() ==> {
                        &&& (forall |i: int| #[trigger] spsc_deqs.contains_key(i) <==> 0 <= i < total as int)
                        &&& (forall |i: int| 0 <= i < total as int ==> {
                            let d = #[trigger] spsc_deqs[i];
                            &&& d.registry() == self.spsc_registry()
                            &&& 0 <= d.ticket()
                            &&& d.item() == items[i]
                        })
                        &&& (forall |i: int, j: int| 0 <= i < j < total as int ==>
                            (#[trigger] spsc_deqs[i]).ticket() < (#[trigger] spsc_deqs[j]).ticket())
                    },
                    !self.spsc_ready() ==> spsc_deqs.dom().is_empty(),
                    self.mp_ready() ==> {
                        &&& (forall |i: int| #[trigger] mp_deqs.contains_key(i) <==> 0 <= i < total as int)
                        &&& (forall |i: int| 0 <= i < total as int ==> {
                            let d = #[trigger] mp_deqs[i];
                            &&& d.matches_consumer(self)
                            &&& d.item() == items[i]
                        })
                        &&& (forall |i: int, j: int| 0 <= i < j < total as int ==>
                            (#[trigger] mp_deqs[i]).position() < (#[trigger] mp_deqs[j]).position())
                        &&& mp_batch_head_inv(
                            self, orig_view, view@, total, mp_deqs,
                            batch_state.mp_first_bound, batch_state.mp_last_read,
                        )
                    },
                    !self.mp_ready() ==> {
                        &&& mp_deqs.dom().is_empty()
                        &&& batch_state.mp_first_bound.is_none()
                        &&& batch_state.mp_last_read.is_none()
                    },
                decreases limit - total,
            {
                let ghost prev_view = view@;
                let ghost prev_total = total;
                let ghost prev_items = items;
                let ghost prev_consume = *consume;
                let ghost prev_stop = *stop;
                let (completed, _batch_items, _batch_stopped) = Self::drain_while_batch(
                    self, consume, stop, &mut total, limit,
                    Tracked(&mut *view),
                    Tracked(&mut spsc_deqs),
                    Tracked(&mut mp_deqs),
                    Tracked(&mut batch_state),
                    Tracked(extra),
                    Ghost(orig_view),
                );
                proof {
                    ThreadView::contains_trans(view@, prev_view, orig_view);
                    items = prev_items + _batch_items@;
                    stopped_item = _batch_stopped@;
                    assert forall |i: int| 0 <= i < total as int implies {
                        let item = #[trigger] items[i];
                        &&& call_ensures(orig_consume, (item,), ())
                        &&& call_ensures(orig_stop, (&item,), false)
                    } by {
                        if i < prev_total as int {
                            let ghost pi = prev_items[i];
                            assert(items[i] == pi);
                            assert(call_ensures(orig_consume, (pi,), ()));
                            assert(call_ensures(orig_stop, (&pi,), false));
                        } else {
                            let j = i - prev_total as int;
                            let ghost bi = _batch_items@[j];
                            assert(0 <= j < _batch_items@.len());
                            assert(items[i] == bi);
                            assert(prev_consume == orig_consume && prev_stop == orig_stop);
                            assert(call_ensures(prev_consume, (bi,), ()));
                            assert(call_ensures(prev_stop, (&bi,), false));
                            assert(call_ensures(orig_stop, (&items[i],), false));
                        }
                    };
                    if self.spsc_ready() {
                        assert forall |i: int| 0 <= i < total as int implies
                            (#[trigger] spsc_deqs[i]).item() == items[i] by {
                            if i < prev_total as int {
                                assert(items[i] == prev_items[i]);
                            } else {
                                let j = i - prev_total as int;
                                assert(items[i] == _batch_items@[j]);
                            }
                        };
                    }
                    if self.mp_ready() {
                        assert forall |i: int| 0 <= i < total as int implies
                            (#[trigger] mp_deqs[i]).item() == items[i] by {
                            if i < prev_total as int {
                                assert(items[i] == prev_items[i]);
                            } else {
                                let j = i - prev_total as int;
                                assert(items[i] == _batch_items@[j]);
                            }
                        };
                    }
                }
                if !completed {
                    break;
                }
            }
        }
        proof_decl! {
            let tracked out_head = if self.mp_ready() && batch_state.mp_last_read.is_some() {
                self.bind_mp_ready();
                let tracked hr = batch_state.mp_last_read.tracked_unwrap();
                let tracked fb = batch_state.mp_first_bound.tracked_unwrap();
                Some(MpHeadObservation::from_head_release(self, hr, Some(fb)))
            } else {
                None
            };
        }
        proof_with! { |= (Tracked(spsc_deqs), Tracked(mp_deqs), Tracked(out_head), Ghost(items), Ghost(stopped_item)) }
        total
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> McDrainBatch<T, S> for Consumer<T, Multi, S> {
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    fn drain_while_batch<F: FnMut(T), G: FnMut(&T) -> bool>(
        consumer: &Consumer<T, Multi, S>,
        consume: &mut F,
        stop: &mut G,
        total: &mut u64,
        limit: u64,
        _view: Tracked<&mut ViewSeen>,
        _spsc_deqs: Tracked<&mut ErasedSpscDequeueMap<T, S>>,
        _mp_deqs: Tracked<&mut ErasedMpDequeueMap<T, S>>,
        _state: Tracked<&mut ErasedMcBatchState>,
        _extra: Tracked<Option<&Checkout>>,
        _orig_view: Ghost<ThreadView>,
    ) -> (bool, Ghost<Seq<T>>, Ghost<Option<T>>) {
        proof_decl! {
            let tracked view = _view.get();
            let tracked spsc_deqs = _spsc_deqs.get();
            let tracked mp_deqs = _mp_deqs.get();
            let tracked state = _state.get();
            let tracked extra = _extra.get();
            consumer.expose_consumption(extra);
            let ghost orig_view = _orig_view@;
            let ghost start_view = view@;
            let ghost prev_total = *total;
            let ghost orig_consume = *consume;
            let ghost orig_stop = *stop;
            let ghost old_rel = state.last_rel;
            let ghost old_spsc_deqs = *spsc_deqs;
            Multi::permits_shared_ownership();
            consumer.bind_arc();
            consumer.expose_mc_protocol();
            consumer.expose_ready_flags();
            (&*consumer.core).expose_consumer_mode();
            let tracked prev_rel_ref = match &state.last_rel {
                Some(rel) => Some(rel),
                None => None,
            };
            let tracked mut exclusive;
            let tracked right_opt;
            let tracked _refused;
        }
        let acquired = {
            proof_with! { Tracked(&mut *view), Tracked(extra), Tracked(None), Tracked(prev_rel_ref) => (Tracked(right_opt), Tracked(_refused), Tracked(exclusive)) }
            consumer.core.try_acquire_consumer_lock_at()
        };
        if !acquired {
            proof_decl! {
                if let Some(rel) = &state.last_rel {
                    ThreadView::contains_trans(view@, start_view, rel.store().message_view);
                }
                if consumer.mp_ready() {
                    if let Some(hr) = &state.mp_last_read {
                        ThreadView::contains_trans(view@, start_view, hr.1@.0.observation().seen);
                    }
                }
            }
            return (
                false,
                verus_exec_expr! { Ghost(Seq::empty()) },
                verus_exec_expr! { Ghost(None) },
            );
        }
        let lock = consumer.core.consumer_lock_guard();
        proof_decl! {
            let tracked right = right_opt.tracked_unwrap();
            let tracked c1 = create_open_invariant_credit();
            let tracked c2 = create_open_invariant_credit();
            let tracked c3 = create_open_invariant_credit();
            let tracked c4 = create_open_invariant_credit();
            let tracked (claim, mut op_view, Ghost(head_id), mut active, mut reader) =
                (&*consumer.core).unpark_mc_active(right, c1, c2, c3, c4);
            let ghost after_lock = op_view@;
            ThreadView::contains_trans(after_lock, start_view, orig_view);
            let ghost batch_base = crate::queues::core::assembly::unified_front_ticket(
                &*consumer.core, active, reader,
            );
            if consumer.spsc_ready() && prev_total > 0 {
                let ghost pr = old_rel.unwrap();
                let ghost old_p = pr.spsc_progress().unwrap().0;
                assert(old_spsc_deqs[prev_total as int - 1].ticket() < old_p);
                assert(old_p <= batch_base);
            }
            if consumer.spsc_ready() {
                assert(0 <= batch_base);
            }
            let tracked batch_claims;
            let ghost drain_trace;
            let tracked _batch_empty;
            let tracked batch_mp_rcpts;
            let tracked batch_mp_head;
        }
        let batch = (limit - *total).min(consumer.core.max_consume_batch());
        // SAFETY: `lock` keeps this caller the sole active consumer until released.
        let drained = unsafe {
            proof_with! {
                Tracked(&mut active), Tracked(&mut reader), Tracked(&mut op_view)
                => (Tracked(batch_claims), Ghost(drain_trace), Tracked(_batch_empty), Tracked(batch_mp_rcpts), Tracked(batch_mp_head))
            }
            consumer.core.sc_drain(consume, stop, batch)
        };
        *total += drained;
        let done = drained >= batch;
        proof_decl! {
            let ghost after_drain = op_view@;
            ThreadView::contains_trans(after_drain, after_lock, claim@.2);
            let tracked p1 = create_open_invariant_credit();
            let tracked p2 = create_open_invariant_credit();
            let tracked p3 = create_open_invariant_credit();
            let tracked returned = (&*consumer.core).park_mc_active(
                claim, head_id, active, reader, &mut op_view, p1, p2, p3,
            );
            *view = op_view;
            let tracked rel;
        }
        {
            proof_with! { Tracked(returned), Tracked(&mut *view), Tracked(&mut exclusive) => Tracked(rel) }
            consumer_lock::finish_consumer_lock_with_right(lock);
        }
        proof_decl! {
            ThreadView::contains_trans(view@, op_view@, after_drain);
            ThreadView::contains_trans(view@, after_drain, after_lock);
            ThreadView::contains_trans(view@, after_lock, start_view);
            ThreadView::contains_refl(view@);
            state.last_rel = Some(rel);
            let ghost batch_items = Seq::new(drained as nat, |i: int| drain_trace.deliveries[i].1);
            assert forall |i: int| 0 <= i < batch_items.len() implies {
                let item = #[trigger] batch_items[i];
                &&& call_ensures(orig_consume, (item,), ())
                &&& call_ensures(orig_stop, (&item,), false)
            } by {
                let ghost d = drain_trace.deliveries[i];
                let ghost c = drain_trace.checked[i];
                assert(batch_items[i] == d.1 && c.1 == d.1 && !c.2);
                assert(d.0 == orig_consume && c.0 == orig_stop);
                let ghost v = choose |v: &T| *v == c.1 && #[trigger] call_ensures(c.0, (v,), false);
                assert(v == &batch_items[i]);
                assert(call_ensures(orig_stop, (&batch_items[i],), false));
            };
            let ghost batch_stopped: Option<T> = if drain_trace.checked.len() == drained as int + 1 {
                Some(drain_trace.checked[drained as int].1)
            } else {
                None
            };
            if consumer.spsc_ready() {
                consumer.bind_spsc_ready();
                let ghost reg = consumer.spsc_registry();
                assert forall |i: int| 0 <= i < batch_items.len() implies
                    S::item((#[trigger] batch_claims[i]).record().payload) == batch_items[i] by {
                    assert(batch_items[i] == drain_trace.deliveries[i].1);
                };
                append_spsc_batch(spsc_deqs, batch_claims, reg, prev_total as int, batch_base, batch_items);
                assert(rel.spsc_progress().unwrap().0 == batch_base + drained as int);
            }
            if consumer.mp_ready() {
                consumer.bind_mp_ready();
                let ghost old_mp_deqs = *mp_deqs;
                let tracked (hr, hb) = batch_mp_head.tracked_unwrap();
                let tracked wrapped_mp = wrap_mp_dequeue_map(consumer, batch_mp_rcpts, drained as int, batch_base);
                if state.mp_last_read.is_some() {
                    let tracked prev_hr = state.mp_last_read.tracked_borrow();
                    let ghost prev_hr_pos = prev_hr.1@.1;
                    ThreadView::contains_trans(after_lock, start_view, prev_hr.1@.0.observation().seen);
                    let tracked ord_credit = create_open_invariant_credit();
                    head_bound_order_in_core(&*consumer.core, ord_credit, prev_hr, &hb);
                    assert(prev_hr_pos <= 2 * batch_base);
                    if prev_total > 0 {
                        assert(2 * (old_mp_deqs[prev_total as int - 1].position() + 1) <= prev_hr_pos);
                        assert(old_mp_deqs[prev_total as int - 1].position() < batch_base);
                    }
                    state.mp_last_read = Some(hr);
                    append_mp_dequeue_map(
                        consumer, mp_deqs, prev_total as int, wrapped_mp, drained as int, batch_base,
                    );
                    let ghost fb = state.mp_first_bound.unwrap();
                    assert(fb.1@.2 + 2 * prev_total as int <= prev_hr_pos);
                    assert(fb.1@.2 + 2 * (*total as int) <= hr.1@.1);
                    if *total > 0 {
                        if prev_total == 0 {
                            assert(mp_deqs[0] == wrapped_mp[0]);
                            assert(fb.1@.2 <= prev_hr_pos <= 2 * batch_base);
                        } else {
                            assert(mp_deqs[0] == old_mp_deqs[0]);
                        }
                        if drained == 0 {
                            assert(mp_deqs[*total as int - 1] == old_mp_deqs[prev_total as int - 1]);
                            assert(2 * (mp_deqs[*total as int - 1].position() + 1) <= prev_hr_pos <= hr.1@.1);
                        } else {
                            assert(mp_deqs[*total as int - 1] == wrapped_mp[drained as int - 1]);
                            assert(2 * (mp_deqs[*total as int - 1].position() + 1) == hr.1@.1);
                        }
                    }
                } else {
                    state.mp_first_bound = Some(hb);
                    state.mp_last_read = Some(hr);
                    append_mp_dequeue_map(
                        consumer, mp_deqs, prev_total as int, wrapped_mp, drained as int, batch_base,
                    );
                    if *total > 0 {
                        assert(prev_total == 0);
                        assert(mp_deqs[0] == wrapped_mp[0]);
                        assert(mp_deqs[*total as int - 1] == wrapped_mp[drained as int - 1]);
                    }
                }
                assert forall |i: int| 0 <= i < drained as int implies
                    mp_deqs[prev_total as int + i].item() == batch_items[i] by {
                    assert(mp_deqs[prev_total as int + i] == wrapped_mp[i]);
                    assert(drain_trace.deliveries[i].1 == batch_items[i]);
                };
            }
        }
        (
            done,
            verus_exec_expr! { Ghost(batch_items) },
            verus_exec_expr! { Ghost(batch_stopped) },
        )
    }
}
