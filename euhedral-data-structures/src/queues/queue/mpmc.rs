// verus: proven
//! Multi-producer and multi-consumer handle operations.

#[cfg(verus_keep_ghost)]
mod reads;

use super::{Consumer, Multi, Queue, Role, SlotStorage};
#[cfg(verus_keep_ghost)]
use crate::queues::core::assembly::drain_guard::Payment;
use crate::queues::core::consumer_lock;
use crate::queues::core::trusted_drop::set_unique_core_max_consume_batch;
#[cfg(verus_keep_ghost)]
pub use reads::{MpPublications, MpRead};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::role_types::single_consumer::{
    SpscDequeue, SpscEmptyFront, SpscRollback, append_dequeue_map_increasing, wrap_spsc_batch,
};
#[cfg(verus_keep_ghost)]
use super::role_types::{
    MpDequeue, MpHeadObservation, MpOfferReceipt, append_mp_dequeue_map, head_bound_order_in_core,
    wrap_mp_batch,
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
    HeadRead, authenticate_pub_unique, clone_publication, visible_at,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::observations::{self, StartBound};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::ConsumerMode;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::release_marks::passed_set as Passes;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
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
    consumer: &Consumer<T, Multi, S>,
    tracked passed: Passes,
    tracked prior: &mut Map<int, SpscDequeue<T, S>>,
    tracked raw: Map<int, SpscClaimed<S>>,
    reg: InstanceId,
    first: int,
    base: int,
    items: Seq<T>,
)
    requires
        passed.instance_id() == consumer.arc().claim_history(),
        forall |p: int| base <= p < base + items.len() ==> #[trigger] passed.contains(p),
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
        forall |i: int| first <= i < first + items.len() ==> {
            let added = #[trigger] final(prior)[i];
            &&& added.removed_by(consumer)
            &&& added.ticket() == base + i - first
            &&& added.published_view() == raw[i - first].record().message.message
        },
        forall |i: int| 0 <= i < first + items.len() ==> {
            let d = #[trigger] final(prior)[i];
            &&& d.registry() == reg
            &&& 0 <= d.ticket()
        },
        forall |i: int, j: int| 0 <= i < j < first + items.len() ==>
            (#[trigger] final(prior)[i]).ticket() < (#[trigger] final(prior)[j]).ticket(),
        first + items.len() > 0 ==> final(prior)[first + items.len() - 1].ticket() < base + items.len(),
{
    let tracked wrapped = wrap_spsc_batch(Some(consumer), raw, items.len() as int, reg, base, Some(passed));
    append_dequeue_map_increasing(prior, first, wrapped, items.len() as int, reg, base);
    assert forall |i: int| first <= i < first + items.len() implies {
        let added = #[trigger] prior[i];
        &&& added.removed_by(consumer)
        &&& added.ticket() == base + i - first
        &&& added.published_view() == raw[i - first].record().message.message
    } by {
        let j = i - first;
        assert(prior[first + j] == wrapped[j]);
        assert(wrapped[j].ticket() == base + j);
        assert(wrapped[j].published_view() == raw[j].record().message.message);
    };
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

/// Order consecutive claims by the head observed before and after each batch.
#[cfg(verus_keep_ghost)]
#[verifier::spinoff_prover]
proof fn append_mp_batch<T, S: SlotStorage<T>>(
    tracked consumer: &Consumer<T, Multi, S>,
    tracked credit: OpenInvariantCredit,
    tracked prior: &mut Map<int, MpDequeue<T, S>>,
    tracked state: &mut McBatchState<T, S>,
    start: u64,
    total: u64,
    tracked batch: Map<int, MpDequeue<T, S>>,
    base: int,
    tracked hr: HeadRead,
    tracked hb: StartBound,
    orig: ThreadView,
    before: ThreadView,
    after: ThreadView,
    items: Seq<T>,
)
    requires
        consumer.mp_ready(),
        start <= total,
        items.len() == total as int - start as int,
        forall |i: int| #[trigger] old(prior).contains_key(i) <==> 0 <= i < start as int,
        forall |i: int| 0 <= i < start as int ==> (#[trigger] old(prior)[i]).matches_consumer(consumer),
        forall |i: int, j: int| 0 <= i < j < start as int ==>
            (#[trigger] old(prior)[i]).position() < (#[trigger] old(prior)[j]).position(),
        mp_batch_head_inv(consumer, orig, before, start, *old(prior), old(state).mp_first_bound, old(state).mp_last_read),
        forall |i: int| #[trigger] batch.contains_key(i) <==> 0 <= i < items.len(),
        forall |i: int| 0 <= i < items.len() ==> {
            let d = #[trigger] batch[i];
            &&& d.matches_consumer(consumer)
            &&& d.position() == base + i
            &&& d.item() == items[i]
        },
        0 <= base,
        hb.1@.0.contains(before),
        hb.1@.0.contains(orig),
        hb.1@.2 == 2 * base,
        observations::start_bound_issued(hb, consumer.arc().mp_live_shared().constant().head_bounds),
        observations::issued(hr, consumer.arc().mp_live_shared().constant().head_reads),
        hr.1@.0.observation().word == consumer.arc().mp_live_shared().constant().words.head(),
        hr.1@.0.observation().seen.contains(consumer.arc().mp_live_shared().constant().base),
        hr.1@.0.observation().seen.contains(hr.1@.0.observation().message),
        after.contains(hr.1@.0.observation().seen),
        represents(hr.1@.0.observation().ticket, hr.1@.1),
        hr.1@.1 == 2 * (base + items.len()),
    ensures
        final(state).prefix == old(state).prefix,
        final(state).idle == old(state).idle,
        final(state).stopped == old(state).stopped,
        final(state).miss == old(state).miss,
        final(state).last_rel == old(state).last_rel,
        final(state).mp_last_read == Some(hr),
        forall |i: int| #[trigger] final(prior).contains_key(i) <==> 0 <= i < total as int,
        forall |i: int| 0 <= i < start as int ==> final(prior)[i] == old(prior)[i],
        forall |i: int| 0 <= i < items.len() ==> final(prior)[start as int + i].item() == items[i],
        forall |i: int| 0 <= i < items.len() ==> final(prior)[start as int + i] == batch[i],
        forall |i: int| start as int <= i < total as int ==>
            (#[trigger] final(prior)[i]).position() == base + i - start as int,
        forall |i: int| 0 <= i < total as int ==> (#[trigger] final(prior)[i]).matches_consumer(consumer),
        forall |i: int, j: int| 0 <= i < j < total as int ==>
            (#[trigger] final(prior)[i]).position() < (#[trigger] final(prior)[j]).position(),
        mp_batch_head_inv(consumer, orig, after, total, *final(prior), final(state).mp_first_bound, final(state).mp_last_read),
    opens_invariants any
{
    if let Some(prev) = &state.mp_last_read {
        consumer.bind_arc();
        consumer.bind_mp_ready();
        ThreadView::contains_trans(hb.1@.0, before, prev.1@.0.observation().seen);
        head_bound_order_in_core(&*consumer.core, credit, prev, &hb);
        assert(prev.1@.1 <= 2 * base);
    } else {
        state.mp_first_bound = Some(hb);
    }
    state.mp_last_read = Some(hr);
    append_mp_dequeue_map(consumer, prior, start as int, batch, items.len() as int, base);
    assert forall |i: int| start as int <= i < total as int implies
        (#[trigger] prior[i]).position() == base + i - start as int by {
        assert(prior[i] == batch[i - start as int]);
    };
    assert forall |i: int| 0 <= i < items.len() implies
        prior[start as int + i].item() == items[i] by {
        assert(prior[start as int + i] == batch[i]);
    };
    if start == 0 && total > 0 {
        assert(prior[0] == batch[0]);
    }
    if total > 0 && start == total {
        assert(prior[total as int - 1] == old(prior)[total as int - 1]);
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
        has_next_partition: bool,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(spsc_deqs): Tracked<&mut ErasedSpscDequeueMap<T, S>>,
        Tracked(mp_deqs): Tracked<&mut ErasedMpDequeueMap<T, S>>,
        Tracked(state): Tracked<&mut ErasedMcBatchState<T, S>>,
        Tracked(extra): Tracked<Option<&Checkout>>,
        Ghost(orig_view): Ghost<ThreadView>,
    ) -> (out: (bool, Ghost<Seq<T>>, Ghost<Option<T>>))
        requires
            old(state).idle.is_some() ==> old(state).last_rel.is_none(),
            old(state).stopped.is_none(),
            old(state).miss.is_none(),
            old(state).idle.is_none() ==> consumer.permits_shared(extra),
            old(state).idle matches Some(token) ==> {
                &&& consumer.mp_ready() || consumer.spsc_ready()
                &&& consumer.reserved_consumption(token)
                &&& (consumer.spsc_ready() && *old(total) > 0 ==>
                    old(spsc_deqs)[*old(total) as int - 1].ticket() < token.published())
            },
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
            *old(total) > 0 && old(state).idle.is_none() ==> old(state).last_rel.is_some(),
            consumer.spsc_ready() ==> {
                &&& (forall |i: int| #[trigger] old(spsc_deqs).contains_key(i) <==> 0 <= i < *old(total) as int)
                &&& (forall |i: int| 0 <= i < *old(total) as int ==> {
                    let d = #[trigger] old(spsc_deqs)[i];
                    &&& d.registry() == consumer.spsc_registry()
                    &&& d.removed_by(consumer)
                    &&& 0 <= d.ticket()
                    &&& old(view)@.contains(d.published_view())
                })
                &&& (forall |i: int, j: int| 0 <= i < j < *old(total) as int ==>
                    (#[trigger] old(spsc_deqs)[i]).ticket() < (#[trigger] old(spsc_deqs)[j]).ticket())
            },
            !consumer.spsc_ready() ==> old(spsc_deqs).dom().is_empty(),
            consumer.mp_ready() ==> {
                &&& (forall |i: int| #[trigger] old(mp_deqs).contains_key(i) <==> 0 <= i < *old(total) as int)
                &&& (forall |i: int| 0 <= i < *old(total) as int ==>
                    (#[trigger] old(mp_deqs)[i]).matches_consumer(consumer))
                &&& (forall |i: int| 0 <= i < *old(total) as int ==>
                    (#[trigger] old(mp_deqs)[i]).removed_by(consumer))
                &&& (forall |i: int| 0 <= i < *old(total) as int ==>
                    old(view)@.contains((#[trigger] old(mp_deqs)[i]).published_view()))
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
            final(state).prefix == old(state).prefix,
            final(state).idle.is_some() ==> final(state).last_rel.is_none(),
            final(state).idle.is_some() == old(state).idle.is_some(),
            old(state).idle matches Some(token) ==> {
                &&& consumer.reserved_consumption(final(state).idle.unwrap())
                &&& final(state).idle.unwrap().published()
                    == token.published() + *final(total) as int - *old(total) as int
                &&& (consumer.mp_ready() ==> forall |i: int| *old(total) as int <= i < *final(total) as int ==>
                    (#[trigger] final(mp_deqs)[i]).position() == token.published() + i - *old(total) as int)
                &&& (consumer.spsc_ready() ==> forall |i: int| *old(total) as int <= i < *final(total) as int ==>
                    (#[trigger] final(spsc_deqs)[i]).ticket() == token.published() + i - *old(total) as int)
            },
            consumer.mp_ready() && out.2@.is_some() && final(state).idle.is_some() && final(state).prefix.is_some() ==> {
                let pos = final(state).idle.unwrap().published();
                let pubs = final(state).prefix.unwrap();
                pubs.visible(consumer, pos, orig_view) ==> pubs.item(pos) == out.2@
            },
            final(state).stopped.is_some() == ((consumer.mp_ready() || consumer.spsc_ready()) && out.2@.is_some()),
            final(state).stopped matches Some(read) ==> {
                &&& read.after_deliveries(consumer, *final(total), *final(spsc_deqs), *final(mp_deqs))
                &&& (consumer.mp_ready() ==> read.issued_for(consumer, orig_view, final(view)@))
                &&& (consumer.spsc_ready() ==> read.spsc_observed(consumer, orig_view, final(view)@, out.2@))
                &&& read.item() == out.2@
                &&& read.position() matches Some(pos)
                &&& !read.busy() && !read.unavailable()
                &&& (final(state).idle matches Some(token) ==> pos == token.published())
                &&& (consumer.mp_ready() ==> (final(state).prefix matches Some(pubs) ==> pubs.visible(consumer, pos, orig_view)
                    ==> pubs.item(pos) == out.2@))
            },
            final(state).miss.is_some() == ((consumer.mp_ready() || consumer.spsc_ready()) && !out.0 && out.2@.is_none()),
            final(state).miss matches Some(read) ==> {
                &&& read.after_deliveries(consumer, *final(total), *final(spsc_deqs), *final(mp_deqs))
                &&& *final(total) < limit
                &&& (consumer.mp_ready() ==> read.stopped_during(consumer, orig_view, final(view)@))
                &&& (consumer.spsc_ready() ==> read.spsc_stopped_during(consumer, orig_view, final(view)@))
                &&& (final(state).idle matches Some(token) ==> read.position() == Some(token.published()))
                &&& (consumer.mp_ready() ==> (read.position() matches Some(pos) ==> final(state).prefix matches Some(pubs)
                    ==> !pubs.visible(consumer, pos, orig_view)))
            },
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
            *final(total) > 0 && final(state).idle.is_none() ==> final(state).last_rel.is_some(),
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
                    &&& d.removed_by(consumer)
                    &&& 0 <= d.ticket()
                    &&& final(view)@.contains(d.published_view())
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
                &&& (forall |i: int| 0 <= i < *final(total) as int ==>
                    (#[trigger] final(mp_deqs)[i]).removed_by(consumer))
                &&& (forall |i: int| 0 <= i < *final(total) as int ==>
                    final(view)@.contains((#[trigger] final(mp_deqs)[i]).published_view()))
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
            self.spsc_ready() ==> {
                let read = out.4@;
                &&& read.spsc_observed(self, old(view)@, final(view)@, result)
                &&& (idle matches Some(token) ==> read.position() == Some(token.published()))
            },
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
                    &&& deq.removed_by(self)
                    &&& deq.registry() == self.spsc_registry()
                    &&& 0 <= deq.ticket()
                    &&& out.4@.position() == Some(deq.ticket())
                    &&& out.4@.published_view() == Some(deq.published_view())
                    &&& final(view)@.contains(deq.published_view())
                    &&& deq.item() == v
                })
                &&& (self.mp_ready() ==> {
                    &&& out.1@ matches Some(deq)
                    &&& deq.removed_by(self)
                    &&& deq.matches_consumer(self)
                    &&& 0 <= deq.position()
                    &&& out.4@.position() == Some(deq.position())
                    &&& final(view)@.contains(deq.published_view())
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
            let tracked mut sp_empty: Option<SpscEmptyFront> = None;
            let tracked mut sp_hit: Option<SpscRollback<T, S>> = None;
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
                let tracked raw_empty;
                let tracked raw_mp;
                let tracked raw_head;
            }
            // SAFETY: `lock` keeps this caller the sole active consumer until released.
            let item = unsafe {
                proof_with! {
                    Tracked(&mut active), Tracked(&mut reader), Tracked(&mut op_view)
                    => (Tracked(raw_claim), Tracked(raw_empty), Tracked(raw_mp), Tracked(raw_head))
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
                if self.spsc_ready() {
                    if item.is_some() {
                        let tracked registry = self.core.borrow_unified_invs().5.tracked_unwrap();
                        let tracked publication = raw_claim.tracked_borrow();
                        sp_hit = Some(SpscRollback::wrap(publication.observe(registry)));
                    } else {
                        let tracked empty = raw_empty.tracked_unwrap();
                        ThreadView::contains_trans(empty.observed_from(), after_lock, orig_view);
                        sp_empty = Some(SpscEmptyFront::wrap(empty));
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
                assert(claim@.5 == Some(orig_head));
                let tracked (_released, mut positions) = _released.split_passed(
                    orig_head, if item.is_some() { 1int } else { 0int },
                );
                assert(_released.spsc_progress().unwrap().0 == orig_head + (if item.is_some() { 1int } else { 0int }));
                assert forall |p: int| #[trigger] positions.contains(p) implies
                    item.is_some() && p == orig_head by {};
                if exclusive.is_some() {
                    next = Some(McIdle::after_release(exclusive.tracked_unwrap(), *view, _released));
                    assert(self.reserved_consumption(next.unwrap()));
                    assert(next.unwrap().published() == orig_head + (if item.is_some() { 1int } else { 0int }));
                }
                ThreadView::contains_trans(view@, op_view@, after_poll);
                if let Some(empty) = &sp_empty {
                    ThreadView::contains_trans(view@, after_poll, empty.observed_from());
                }
                if let Some(hit) = &sp_hit {
                    ThreadView::contains_trans(view@, after_poll, hit.published_view());
                }
                if let Some(pr) = &published {
                    ThreadView::contains_trans(view@, after_poll, pr.1@.4);
                }
                ThreadView::contains_trans(view@, after_poll, after_lock);
                ThreadView::contains_trans(view@, after_lock, orig_view);
                if raw_claim.is_some() {
                    let tracked mut taken = SpscDequeue::wrap(raw_claim.tracked_unwrap());
                    taken.record_removal(self, positions.remove(orig_head));
                    out_spsc = Some(taken);
                }
                if raw_mp.is_some() {
                    let tracked mut taken = MpDequeue::from_pub_receipt(self, raw_mp.tracked_unwrap());
                    taken.record_removal(self, positions.remove(orig_head));
                    out_mp = Some(taken);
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
            let tracked read = MpRead { refused: _refused, vacant, published, sp_empty, sp_hit };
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
            self.spsc_ready() ==> {
                let read = out.2@;
                &&& read.spsc_observed(self, old(view)@, final(view)@, out.0@)
                &&& (idle matches Some(token) ==> read.position() == Some(token.published()))
            },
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
            let tracked mut sp_empty: Option<SpscEmptyFront> = None;
            let tracked mut sp_hit: Option<SpscRollback<T, S>> = None;
            let tracked _refused;
            let tracked raw_empty;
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
                    => (Ghost(obs), Tracked(raw_empty))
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
                if self.spsc_ready() {
                    if outcome.is_ok() {
                        let tracked registry = self.core.borrow_unified_invs().5.tracked_unwrap();
                        let tracked publication = &active.spsc.tracked_borrow().held.tracked_borrow().front.claim;
                        sp_hit = Some(SpscRollback::wrap(publication.observe(registry)));
                    } else {
                        let tracked empty = raw_empty.tracked_unwrap();
                        ThreadView::contains_trans(empty.observed_from(), after_lock, orig_view);
                        sp_empty = Some(SpscEmptyFront::wrap(empty));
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
                assert(claim@.5 == Some(orig_head));
                let tracked (_released, positions) = _released.split_passed(orig_head, 0);
                assert(_released.spsc_progress().unwrap().0 == orig_head);
                assert forall |p: int| !(#[trigger] positions.contains(p)) by {};
                if exclusive.is_some() {
                    next = Some(McIdle::after_release(exclusive.tracked_unwrap(), *view, _released));
                    assert(self.reserved_consumption(next.unwrap()));
                    assert(next.unwrap().published() == orig_head);
                }
                ThreadView::contains_trans(view@, op_view@, after_peek);
                if let Some(empty) = &sp_empty {
                    ThreadView::contains_trans(view@, after_peek, empty.observed_from());
                }
                if let Some(hit) = &sp_hit {
                    ThreadView::contains_trans(view@, after_peek, hit.published_view());
                }
                if let Some(pr) = &published {
                    ThreadView::contains_trans(view@, after_peek, pr.1@.4);
                }
                ThreadView::contains_trans(view@, after_peek, after_lock);
                ThreadView::contains_trans(view@, after_lock, orig_view);
            }
            outcome
        } else {
            Err(look)
        };
        proof_decl! {
            let tracked read = MpRead { refused: _refused, vacant, published, sp_empty, sp_hit };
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
            self.spsc_ready() ==> {
                let read = out.2@;
                &&& read.spsc_observed(self, old(view)@, final(view)@, out.0@)
                &&& (idle matches Some(token) ==> read.position() == Some(token.published()))
            },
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
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(extra): Tracked<Option<&Checkout>>,
            Tracked(idle): Tracked<Option<McIdle>>, Tracked(prefix): Tracked<Option<MpPublications<T>>>
            -> out: (
                Tracked<Map<int, SpscDequeue<T, S>>>,
                Tracked<Map<int, MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Ghost<Seq<T>>,
                Tracked<Option<McIdle>>,
                Tracked<Option<MpRead<T, S>>>,
            )
        requires
            idle.is_none() ==> self.permits_shared(extra),
            idle matches Some(token) ==> (self.mp_ready() || self.spsc_ready()) && self.reserved_consumption(token),
            limit == 0 || (forall |x: T| #[trigger] call_requires(consume, (x,))),
        ensures
            out.4@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& self.reserved_consumption(out.4@.unwrap())
                &&& out.4@.unwrap().published() == token.published() + total as int
                &&& (self.mp_ready() ==> forall |i: int| 0 <= i < total as int ==>
                    (#[trigger] out.1@[i]).position() == token.published() + i)
                &&& (self.spsc_ready() ==> forall |i: int| 0 <= i < total as int ==>
                    (#[trigger] out.0@[i]).ticket() == token.published() + i)
            },
            out.5@.is_some() == ((self.mp_ready() || self.spsc_ready()) && total < limit),
            out.5@ matches Some(read) ==> {
                &&& read.after_deliveries(self, total, out.0@, out.1@)
                &&& (self.mp_ready() ==> read.stopped_during(self, old(view)@, final(view)@))
                &&& (self.spsc_ready() ==> read.spsc_stopped_during(self, old(view)@, final(view)@))
                &&& (out.4@ matches Some(token) ==> read.position() == Some(token.published()))
                &&& (self.mp_ready() ==> (read.position() matches Some(pos) ==> prefix matches Some(pubs)
                    ==> !pubs.visible(self, pos, old(view)@)))
            },
            final(view)@.contains(old(view)@),
            total <= limit,
            out.3@.len() == total as int,
            forall |i: int| 0 <= i < total as int ==>
                call_ensures(consume, (#[trigger] out.3@[i],), ()),
            self.spsc_ready() ==> {
                &&& (forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < total as int)
                &&& (forall |i: int| 0 <= i < total as int ==> {
                    let d = #[trigger] out.0@[i];
                    &&& d.removed_by(self)
                    &&& d.registry() == self.spsc_registry()
                    &&& 0 <= d.ticket()
                    &&& final(view)@.contains(d.published_view())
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
                    &&& d.removed_by(self)
                    &&& d.matches_consumer(self)
                    &&& final(view)@.contains(d.published_view())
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
            let tracked next;
            let tracked miss;
            let tracked spsc_deqs;
            let tracked mp_deqs;
            let tracked head_obs;
            let ghost items;
            let ghost _stopped;
        }
        let never_stop = verus_exec_expr! { |_x: &T| -> (res: bool) ensures !res { false } };
        let total = {
            proof_with! {
                Tracked(view), Tracked(extra), Tracked(idle), Tracked(prefix)
                    => (Tracked(spsc_deqs), Tracked(mp_deqs), Tracked(head_obs), Ghost(items), Ghost(_stopped), Tracked(next), Tracked(miss), _)
            }
            self.drain_while(consume, never_stop, limit)
        };
        proof_with! { |= (Tracked(spsc_deqs), Tracked(mp_deqs), Tracked(head_obs), Ghost(items), Tracked(next), Tracked(miss)) }
        total
    }

    /// [`drain`](Self::drain) without a limit.
    #[inline]
    #[verus_spec(total =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(extra): Tracked<Option<&Checkout>>,
            Tracked(idle): Tracked<Option<McIdle>>, Tracked(prefix): Tracked<Option<MpPublications<T>>>
            -> out: (
                Tracked<Map<int, SpscDequeue<T, S>>>,
                Tracked<Map<int, MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Ghost<Seq<T>>,
                Tracked<Option<McIdle>>,
                Tracked<Option<MpRead<T, S>>>,
            )
        requires
            idle.is_none() ==> self.permits_shared(extra),
            idle matches Some(token) ==> (self.mp_ready() || self.spsc_ready()) && self.reserved_consumption(token),
            forall |x: T| #[trigger] call_requires(consume, (x,)),
        ensures
            out.4@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& self.reserved_consumption(out.4@.unwrap())
                &&& out.4@.unwrap().published() == token.published() + total as int
                &&& (self.mp_ready() ==> forall |i: int| 0 <= i < total as int ==>
                    (#[trigger] out.1@[i]).position() == token.published() + i)
                &&& (self.spsc_ready() ==> forall |i: int| 0 <= i < total as int ==>
                    (#[trigger] out.0@[i]).ticket() == token.published() + i)
            },
            out.5@.is_some() == ((self.mp_ready() || self.spsc_ready()) && total < u64::MAX),
            out.5@ matches Some(read) ==> {
                &&& read.after_deliveries(self, total, out.0@, out.1@)
                &&& (self.mp_ready() ==> read.stopped_during(self, old(view)@, final(view)@))
                &&& (self.spsc_ready() ==> read.spsc_stopped_during(self, old(view)@, final(view)@))
                &&& (out.4@ matches Some(token) ==> read.position() == Some(token.published()))
                &&& (self.mp_ready() ==> (read.position() matches Some(pos) ==> prefix matches Some(pubs)
                    ==> !pubs.visible(self, pos, old(view)@)))
            },
            final(view)@.contains(old(view)@),
            out.3@.len() == total as int,
            forall |i: int| 0 <= i < total as int ==>
                call_ensures(consume, (#[trigger] out.3@[i],), ()),
            self.spsc_ready() ==> {
                &&& (forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < total as int)
                &&& (forall |i: int| 0 <= i < total as int ==> {
                    let d = #[trigger] out.0@[i];
                    &&& d.removed_by(self)
                    &&& d.registry() == self.spsc_registry()
                    &&& 0 <= d.ticket()
                    &&& final(view)@.contains(d.published_view())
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
                    &&& d.removed_by(self)
                    &&& d.matches_consumer(self)
                    &&& final(view)@.contains(d.published_view())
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
            let tracked next;
            let tracked miss;
            let tracked spsc_deqs;
            let tracked mp_deqs;
            let tracked head_obs;
            let ghost items;
        }
        let total = {
            proof_with! {
                Tracked(view), Tracked(extra), Tracked(idle), Tracked(prefix)
                    => (Tracked(spsc_deqs), Tracked(mp_deqs), Tracked(head_obs), Ghost(items), Tracked(next), Tracked(miss))
            }
            self.drain(consume, u64::MAX)
        };
        proof_with! { |= (Tracked(spsc_deqs), Tracked(mp_deqs), Tracked(head_obs), Ghost(items), Tracked(next), Tracked(miss)) }
        total
    }

    /// Like [`drain`](Self::drain), but stops before the first element for which `stop` returns true,
    /// leaving it queued.
    #[inline]
    #[verus_spec(total =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(extra): Tracked<Option<&Checkout>>,
            Tracked(idle): Tracked<Option<McIdle>>, Tracked(prefix): Tracked<Option<MpPublications<T>>>
            -> out: (
                Tracked<Map<int, SpscDequeue<T, S>>>,
                Tracked<Map<int, MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Ghost<Seq<T>>,
                Ghost<Option<T>>,
                Tracked<Option<McIdle>>,
                Tracked<Option<MpRead<T, S>>>,
                Tracked<Option<MpRead<T, S>>>,
            )
        requires
            idle.is_none() ==> self.permits_shared(extra),
            idle matches Some(token) ==> (self.mp_ready() || self.spsc_ready()) && self.reserved_consumption(token),
            limit == 0 || (forall |x: T| #[trigger] call_requires(consume, (x,))),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(stop, (x,))),
        ensures
            out.5@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& self.reserved_consumption(out.5@.unwrap())
                &&& out.5@.unwrap().published() == token.published() + total as int
                &&& (self.mp_ready() ==> forall |i: int| 0 <= i < total as int ==>
                    (#[trigger] out.1@[i]).position() == token.published() + i)
                &&& (self.spsc_ready() ==> forall |i: int| 0 <= i < total as int ==>
                    (#[trigger] out.0@[i]).ticket() == token.published() + i)
            },
            self.mp_ready() && out.4@.is_some() && out.5@.is_some() && prefix.is_some() ==> {
                let pos = out.5@.unwrap().published();
                let pubs = prefix.unwrap();
                pubs.visible(self, pos, old(view)@) ==> pubs.item(pos) == out.4@
            },
            out.7@.is_some() == ((self.mp_ready() || self.spsc_ready()) && out.4@.is_some()),
            out.7@ matches Some(read) ==> {
                &&& read.after_deliveries(self, total, out.0@, out.1@)
                &&& (self.mp_ready() ==> read.issued_for(self, old(view)@, final(view)@))
                &&& (self.spsc_ready() ==> read.spsc_observed(self, old(view)@, final(view)@, out.4@))
                &&& read.item() == out.4@
                &&& read.position() matches Some(pos)
                &&& !read.busy() && !read.unavailable()
                &&& (out.5@ matches Some(token) ==> pos == token.published())
                &&& (self.mp_ready() ==> (prefix matches Some(pubs) ==> pubs.visible(self, pos, old(view)@)
                    ==> pubs.item(pos) == out.4@))
            },
            out.6@.is_some() == ((self.mp_ready() || self.spsc_ready()) && total < limit && out.4@.is_none()),
            out.6@ matches Some(read) ==> {
                &&& read.after_deliveries(self, total, out.0@, out.1@)
                &&& (self.mp_ready() ==> read.stopped_during(self, old(view)@, final(view)@))
                &&& (self.spsc_ready() ==> read.spsc_stopped_during(self, old(view)@, final(view)@))
                &&& (out.5@ matches Some(token) ==> read.position() == Some(token.published()))
                &&& (self.mp_ready() ==> (read.position() matches Some(pos) ==> prefix matches Some(pubs)
                    ==> !pubs.visible(self, pos, old(view)@)))
            },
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
                    &&& d.removed_by(self)
                    &&& d.registry() == self.spsc_registry()
                    &&& 0 <= d.ticket()
                    &&& final(view)@.contains(d.published_view())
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
                    &&& d.removed_by(self)
                    &&& d.matches_consumer(self)
                    &&& final(view)@.contains(d.published_view())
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
            let tracked next;
            let tracked miss;
            let tracked stopped;
            let tracked spsc_deqs;
            let tracked mp_deqs;
            let tracked out_head;
            let ghost items;
            let ghost stopped_item;
        }
        let total = {
            proof_with! {
                Tracked(view), Tracked(extra), Tracked(idle), Tracked(prefix)
                    => (Tracked(spsc_deqs), Tracked(mp_deqs), Tracked(out_head), Ghost(items), Ghost(stopped_item), Tracked(next), Tracked(miss), Tracked(stopped))
            }
            self.drain_while_mut(&mut consume, &mut stop, limit, false)
        };
        proof_with! { |= (Tracked(spsc_deqs), Tracked(mp_deqs), Tracked(out_head), Ghost(items), Ghost(stopped_item), Tracked(next), Tracked(miss), Tracked(stopped)) }
        total
    }

    /// Borrowed-callback implementation shared by [`Self::drain_while`] and partitioned drains.
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(total =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(extra): Tracked<Option<&Checkout>>,
            Tracked(idle): Tracked<Option<McIdle>>, Tracked(prefix): Tracked<Option<MpPublications<T>>>
            -> out: (
                Tracked<Map<int, SpscDequeue<T, S>>>,
                Tracked<Map<int, MpDequeue<T, S>>>,
                Tracked<Option<MpHeadObservation>>,
                Ghost<Seq<T>>,
                Ghost<Option<T>>,
                Tracked<Option<McIdle>>,
                Tracked<Option<MpRead<T, S>>>,
                Tracked<Option<MpRead<T, S>>>,
            )
        requires
            idle.is_none() ==> self.permits_shared(extra),
            idle matches Some(token) ==> (self.mp_ready() || self.spsc_ready()) && self.reserved_consumption(token),
            limit == 0 || (forall |x: T| #[trigger] call_requires(*old(consume), (x,))),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(*old(stop), (x,))),
        ensures
            out.5@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& self.reserved_consumption(out.5@.unwrap())
                &&& out.5@.unwrap().published() == token.published() + total as int
                &&& (self.mp_ready() ==> forall |i: int| 0 <= i < total as int ==>
                    (#[trigger] out.1@[i]).position() == token.published() + i)
                &&& (self.spsc_ready() ==> forall |i: int| 0 <= i < total as int ==>
                    (#[trigger] out.0@[i]).ticket() == token.published() + i)
            },
            self.mp_ready() && out.4@.is_some() && out.5@.is_some() && prefix.is_some() ==> {
                let pos = out.5@.unwrap().published();
                let pubs = prefix.unwrap();
                pubs.visible(self, pos, old(view)@) ==> pubs.item(pos) == out.4@
            },
            out.7@.is_some() == ((self.mp_ready() || self.spsc_ready()) && out.4@.is_some()),
            out.7@ matches Some(read) ==> {
                &&& read.after_deliveries(self, total, out.0@, out.1@)
                &&& (self.mp_ready() ==> read.issued_for(self, old(view)@, final(view)@))
                &&& (self.spsc_ready() ==> read.spsc_observed(self, old(view)@, final(view)@, out.4@))
                &&& read.item() == out.4@
                &&& read.position() matches Some(pos)
                &&& !read.busy() && !read.unavailable()
                &&& (out.5@ matches Some(token) ==> pos == token.published())
                &&& (self.mp_ready() ==> (prefix matches Some(pubs) ==> pubs.visible(self, pos, old(view)@)
                    ==> pubs.item(pos) == out.4@))
            },
            out.6@.is_some() == ((self.mp_ready() || self.spsc_ready()) && total < limit && out.4@.is_none()),
            out.6@ matches Some(read) ==> {
                &&& read.after_deliveries(self, total, out.0@, out.1@)
                &&& (self.mp_ready() ==> read.stopped_during(self, old(view)@, final(view)@))
                &&& (self.spsc_ready() ==> read.spsc_stopped_during(self, old(view)@, final(view)@))
                &&& (out.5@ matches Some(token) ==> read.position() == Some(token.published()))
                &&& (self.mp_ready() ==> (read.position() matches Some(pos) ==> prefix matches Some(pubs)
                    ==> !pubs.visible(self, pos, old(view)@)))
            },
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
                    &&& d.removed_by(self)
                    &&& d.registry() == self.spsc_registry()
                    &&& 0 <= d.ticket()
                    &&& final(view)@.contains(d.published_view())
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
                    &&& d.removed_by(self)
                    &&& d.matches_consumer(self)
                    &&& final(view)@.contains(d.published_view())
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
        has_next_partition: bool,
    ) -> u64 {
        proof_decl! {
            let ghost orig_view = view@;
            let ghost orig_consume = *consume;
            let ghost orig_stop = *stop;
            let tracked mut spsc_deqs = Map::<int, SpscDequeue<T, S>>::tracked_empty();
            let tracked mut mp_deqs = Map::<int, MpDequeue<T, S>>::tracked_empty();
            let tracked mut batch_state = McBatchState {
                idle,
                prefix,
                stopped: None,
                miss: None,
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
                    batch_state.stopped.is_none(),
                    batch_state.miss.is_none(),
                invariant
                    idle.is_none() ==> self.permits_shared(extra),
                    batch_state.prefix == prefix,
                    batch_state.idle.is_some() ==> batch_state.last_rel.is_none(),
                    batch_state.idle.is_some() == idle.is_some(),
                    idle matches Some(token) ==> {
                        &&& self.mp_ready() || self.spsc_ready()
                        &&& self.reserved_consumption(batch_state.idle.unwrap())
                        &&& batch_state.idle.unwrap().published() == token.published() + total as int
                        &&& (self.mp_ready() ==> forall |i: int| 0 <= i < total as int ==>
                            (#[trigger] mp_deqs[i]).position() == token.published() + i)
                        &&& (self.spsc_ready() ==> forall |i: int| 0 <= i < total as int ==>
                            (#[trigger] spsc_deqs[i]).ticket() == token.published() + i)
                    },
                    self.mp_ready() && stopped_item.is_some() && batch_state.idle.is_some() && prefix.is_some() ==> {
                        let pos = batch_state.idle.unwrap().published();
                        let pubs = prefix.unwrap();
                        pubs.visible(self, pos, orig_view) ==> pubs.item(pos) == stopped_item
                    },
                    batch_state.stopped.is_some() == ((self.mp_ready() || self.spsc_ready()) && stopped_item.is_some()),
                    batch_state.stopped matches Some(read) ==> {
                        &&& read.after_deliveries(self, total, spsc_deqs, mp_deqs)
                        &&& (self.mp_ready() ==> read.issued_for(self, orig_view, view@))
                        &&& (self.spsc_ready() ==> read.spsc_observed(self, orig_view, view@, stopped_item))
                        &&& read.item() == stopped_item
                        &&& read.position() matches Some(pos)
                        &&& !read.busy() && !read.unavailable()
                        &&& (batch_state.idle matches Some(token) ==> pos == token.published())
                        &&& (self.mp_ready() ==> (prefix matches Some(pubs) ==> pubs.visible(self, pos, orig_view)
                            ==> pubs.item(pos) == stopped_item))
                    },
                    batch_state.miss matches Some(read) ==> {
                        &&& read.after_deliveries(self, total, spsc_deqs, mp_deqs)
                        &&& total < limit
                        &&& stopped_item.is_none()
                        &&& (self.mp_ready() ==> read.stopped_during(self, orig_view, view@))
                        &&& (self.spsc_ready() ==> read.spsc_stopped_during(self, orig_view, view@))
                        &&& (batch_state.idle matches Some(token) ==> read.position() == Some(token.published()))
                        &&& (self.mp_ready() ==> (read.position() matches Some(pos) ==> prefix matches Some(pubs)
                            ==> !pubs.visible(self, pos, orig_view)))
                    },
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
                    total > 0 && batch_state.idle.is_none() ==> batch_state.last_rel.is_some(),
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
                            &&& d.removed_by(self)
                            &&& d.registry() == self.spsc_registry()
                            &&& 0 <= d.ticket()
                            &&& view@.contains(d.published_view())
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
                            &&& d.removed_by(self)
                            &&& d.matches_consumer(self)
                            &&& view@.contains(d.published_view())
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
                ensures
                    batch_state.miss.is_some() == ((self.mp_ready() || self.spsc_ready()) && total < limit && stopped_item.is_none()),
                decreases limit - total,
            {
                let ghost prev_view = view@;
                let ghost prev_total = total;
                let ghost prev_items = items;
                let ghost prev_deqs = mp_deqs;
                let ghost prev_spsc_deqs = spsc_deqs;
                let ghost prev_consume = *consume;
                let ghost prev_stop = *stop;
                let (completed, _batch_items, _batch_stopped) = Self::drain_while_batch(
                    self, consume, stop, &mut total, limit, has_next_partition,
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
                    if idle.is_some() && self.spsc_ready() {
                        let ghost token = idle.unwrap();
                        assert forall |i: int| 0 <= i < total as int implies
                            (#[trigger] spsc_deqs[i]).ticket() == token.published() + i by {
                            if i < prev_total as int { assert(spsc_deqs[i] == prev_spsc_deqs[i]); }
                        };
                    }
                    if idle.is_some() && self.mp_ready() {
                        let ghost token = idle.unwrap();
                        assert forall |i: int| 0 <= i < total as int implies
                            (#[trigger] mp_deqs[i]).position() == token.published() + i by {
                            if i < prev_total as int { assert(mp_deqs[i] == prev_deqs[i]); }
                        };
                    }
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
            let tracked next = batch_state.idle;
            let tracked miss = batch_state.miss;
            let tracked stopped = batch_state.stopped;
            let tracked out_head = if self.mp_ready() && batch_state.mp_last_read.is_some() {
                self.bind_mp_ready();
                let tracked hr = batch_state.mp_last_read.tracked_unwrap();
                let tracked fb = batch_state.mp_first_bound.tracked_unwrap();
                Some(MpHeadObservation::from_head_release(self, hr, Some(fb)))
            } else {
                None
            };
        }
        proof_with! { |= (Tracked(spsc_deqs), Tracked(mp_deqs), Tracked(out_head), Ghost(items), Ghost(stopped_item), Tracked(next), Tracked(miss), Tracked(stopped)) }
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
        has_next_partition: bool,
        _view: Tracked<&mut ViewSeen>,
        _spsc_deqs: Tracked<&mut ErasedSpscDequeueMap<T, S>>,
        _mp_deqs: Tracked<&mut ErasedMpDequeueMap<T, S>>,
        _state: Tracked<&mut ErasedMcBatchState<T, S>>,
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
            let tracked idle = if state.idle.is_some() {
                Some(state.idle.tracked_take())
            } else { None };
            let tracked prefix = match &state.prefix {
                Some(pubs) => Some(&pubs.entries),
                None => None,
            };
            let ghost old_spsc_deqs = *spsc_deqs;
            let ghost old_mp_deqs = *mp_deqs;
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
            proof_with! { Tracked(&mut *view), Tracked(extra), Tracked(idle), Tracked(prev_rel_ref) => (Tracked(right_opt), Tracked(_refused), Tracked(exclusive)) }
            consumer.core.try_acquire_consumer_lock_at()
        };
        if !acquired {
            if has_next_partition {
                #[allow(
                    clippy::disallowed_methods,
                    reason = "Space out contended partition claims"
                )]
                std::hint::spin_loop();
            }
            proof_decl! {
                if let Some(rel) = &state.last_rel {
                    ThreadView::contains_trans(view@, start_view, rel.store().message_view);
                }
                if consumer.spsc_ready() {
                    let tracked read = MpRead {
                        refused: _refused, vacant: None, published: None, sp_empty: None, sp_hit: None,
                    };
                    read.expose(consumer, start_view, view@);
                    read.expose_spsc_busy(consumer, orig_view, start_view, view@);
                    assert forall |i: int| 0 <= i < prev_total as int implies
                        view@.contains((#[trigger] spsc_deqs[i]).published_view()) by {
                        ThreadView::contains_trans(view@, start_view, spsc_deqs[i].published_view());
                    };
                    state.miss = Some(read);
                } else if consumer.mp_ready() {
                    let tracked read = MpRead {
                        refused: _refused, vacant: None, published: None, sp_empty: None, sp_hit: None,
                    };
                    read.expose(consumer, start_view, view@);
                    assert(read.issued_for(consumer, start_view, view@));
                    read.expose_stop(consumer, orig_view, start_view, view@);
                    assert(read.stopped_during(consumer, orig_view, view@));
                    assert forall |i: int| 0 <= i < prev_total as int implies
                        view@.contains((#[trigger] mp_deqs[i]).published_view()) by {
                        ThreadView::contains_trans(view@, start_view, mp_deqs[i].published_view());
                    };
                    state.miss = Some(read);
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
            if consumer.spsc_ready() && prev_total > 0 && idle.is_none() {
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
                Tracked(&mut active), Tracked(&mut reader), Tracked(&mut op_view), Tracked(prefix), Tracked(&mut Payment { value: None })
                => (Tracked(batch_claims), Ghost(drain_trace), Tracked(_batch_empty), Tracked(batch_mp_rcpts), Tracked(batch_mp_head))
            }
            consumer.core.sc_drain(&(), consume, stop, batch)
        };
        *total += drained;
        let done = drained >= batch;
        proof_decl! {
            let ghost after_drain = op_view@;
            if consumer.spsc_ready() && drained < batch {
                if drain_trace.checked.len() > drained as int {
                    let tracked sa = active.spsc.tracked_borrow();
                    let tracked held = sa.held.tracked_borrow();
                    let ghost slots = crate::queues::core::assembly::spsc_active_slots(&*consumer.core, sa.cursor);
                    let tracked registry = consumer.core.borrow_spsc_invariant().1;
                    S::spsc_parked_front_facts(
                        slots, registry.id(), reader.unwrap()@.claim.unwrap(), after_drain, held.front,
                    );
                    ThreadView::contains_trans(after_drain, held.front.seen, held.front.message.message);
                    ThreadView::contains_trans(
                        after_drain, held.front.message.message, held.front.claim.record().message.message,
                    );
                    let tracked observed = held.front.claim.observe(registry);
                    state.stopped = Some(MpRead {
                        refused: None, vacant: None, published: None, sp_empty: None,
                        sp_hit: Some(SpscRollback::wrap(observed)),
                    });
                } else {
                    let tracked empty = _batch_empty.tracked_unwrap();
                    ThreadView::contains_trans(empty.observed_from(), after_lock, orig_view);
                    state.miss = Some(MpRead {
                        refused: None, vacant: None, published: None, sp_hit: None,
                        sp_empty: Some(SpscEmptyFront::wrap(empty)),
                    });
                }
            }
            if state.prefix.is_some() && consumer.mp_ready() {
                state.prefix.unwrap().expose_visibility(consumer, batch_base + drained as int, orig_view);
            }
            if consumer.mp_ready() && drain_trace.checked.len() > drained as int {
                let pos = batch_base + drained as int;
                let tracked held = active.mp.tracked_borrow().held.tracked_borrow();
                let tracked proto = consumer.core.borrow_mp_protocol();
                let tracked receipt = clone_publication(
                    proto.shared.borrow(), create_open_invariant_credit(), &held.meta.receipt,
                );
                state.stopped = Some(MpRead { refused: None, vacant: None, published: Some(receipt), sp_empty: None, sp_hit: None });
                if visible_at(prefix, consumer.arc().mp_live_shared().constant(), pos, orig_view) {
                    authenticate_pub_unique(
                        proto.shared.borrow(), create_open_invariant_credit(),
                        &held.meta.receipt, prefix.tracked_unwrap().tracked_borrow(pos),
                    );
                }
            }
            if consumer.mp_ready() && drained < batch && drain_trace.checked.len() == drained as int {
                let tracked vacant = active.mp.tracked_borrow_mut().cursor.vacancy.tracked_take();
                ThreadView::contains_trans(vacant.observed_from(), after_lock, orig_view);
                let pos = batch_base + drained as int;
                if let Some(entries) = prefix {
                    if entries.contains_key(pos) && orig_view.contains(entries[pos].1@.4) {
                        ThreadView::contains_trans(after_lock, orig_view, entries[pos].1@.4);
                    }
                }
                state.miss = Some(MpRead { refused: None, vacant: Some(vacant), published: None, sp_empty: None, sp_hit: None });
            }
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
            if let Some(read) = &state.stopped {
                if consumer.spsc_ready() {
                    ThreadView::contains_trans(view@, after_drain, read.sp_hit.unwrap().published_view());
                } else {
                    ThreadView::contains_trans(view@, after_drain, read.published.unwrap().1@.4);
                }
                read.expose(consumer, orig_view, view@);
            }
            if let Some(read) = &state.miss {
                if consumer.spsc_ready() {
                    ThreadView::contains_trans(view@, after_drain, read.sp_empty.unwrap().observed_from());
                    read.expose(consumer, orig_view, view@);
                } else {
                    ThreadView::contains_trans(view@, after_drain, read.vacant.unwrap().observed_at());
                    read.expose(consumer, orig_view, view@);
                    ThreadView::contains_refl(orig_view);
                    read.expose_stop(consumer, orig_view, orig_view, view@);
                }
            }
            assert(claim@.5 == Some(batch_base));
            assert(rel.spsc_progress().unwrap().0 == batch_base + drained as int);
            let tracked (rel, positions) = rel.split_passed(batch_base, drained as int);
            if exclusive.is_some() {
                state.idle = Some(McIdle::after_release(exclusive.tracked_unwrap(), *view, rel));
                assert(consumer.reserved_consumption(state.idle.unwrap()));
                assert(state.idle.unwrap().published() == batch_base + drained as int);
            } else {
                state.last_rel = Some(rel);
            }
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
                append_spsc_batch(consumer, positions, spsc_deqs, batch_claims, reg, prev_total as int, batch_base, batch_items);
                assert(rel.spsc_progress().unwrap().0 == batch_base + drained as int);
                if idle.is_some() {
                    let ghost token = idle.unwrap();
                    assert(batch_base == token.published());
                    assert forall |i: int| prev_total as int <= i < *total as int implies
                        (#[trigger] spsc_deqs[i]).ticket() == token.published() + i - prev_total as int by {
                        assert(spsc_deqs[i].ticket() == batch_base + i - prev_total as int);
                    };
                }
                assert forall |i: int| 0 <= i < *total as int implies
                    (#[trigger] spsc_deqs[i]).removed_by(consumer) && view@.contains(spsc_deqs[i].published_view()) by {
                    if i < prev_total as int {
                        assert(spsc_deqs[i] == old_spsc_deqs[i]);
                        ThreadView::contains_trans(view@, start_view, old_spsc_deqs[i].published_view());
                    } else {
                        let j = i - prev_total as int;
                        assert(spsc_deqs[i].published_view() == batch_claims[j].record().message.message);
                        ThreadView::contains_trans(view@, after_drain, batch_claims[j].record().message.message);
                    }
                };
            } else if consumer.mp_ready() {
                consumer.bind_mp_ready();
                let tracked (hr, hb) = batch_mp_head.tracked_unwrap();
                let tracked wrapped = wrap_mp_batch(consumer, batch_mp_rcpts, drained as int, batch_base, Some(positions));
                assert forall |i: int| 0 <= i < drained as int implies
                    (#[trigger] wrapped[i]).item() == batch_items[i] by {
                    assert(drain_trace.deliveries[i].1 == batch_items[i]);
                };
                append_mp_batch(
                    consumer, create_open_invariant_credit(), mp_deqs,
                    state,
                    prev_total, *total, wrapped, batch_base, hr, hb, orig_view, start_view, view@, batch_items,
                );
                assert forall |i: int| 0 <= i < *total as int implies
                    (#[trigger] mp_deqs[i]).removed_by(consumer) && view@.contains(mp_deqs[i].published_view()) by {
                    if i < prev_total as int {
                        assert(mp_deqs[i] == old_mp_deqs[i]);
                        ThreadView::contains_trans(view@, start_view, mp_deqs[i].published_view());
                    } else {
                        let j = i - prev_total as int;
                        assert(mp_deqs[i] == wrapped[j]);
                        ThreadView::contains_trans(view@, after_drain, batch_mp_rcpts[j].1@.4);
                    }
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
