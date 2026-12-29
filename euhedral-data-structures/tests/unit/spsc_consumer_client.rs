// verus: proven
//! External-module constructor-rooted client exercising the public single-consumer contracts.
//!
//! Imported at crate root outside `crate::queues` so every specification, receipt, sink, and
//! handle lemma verified here relies solely on `crate::queues::*` public exports.

use crate::queues::queue_utils::MAX_SIZE;
use crate::queues::{
    CompactPointer, PlainQueue, PointerSpscQueue, QueuedBatch, Single, SinkPush, SinkSpec,
    SpscQueue, TransferTrace, plain_queue_transfer_appends, producer_transfer_advances,
    producer_transfer_published_views, sink_transferred, vec_deque_transfer_appends,
    vec_transfer_appends,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use std::collections::VecDeque;
use vstd::prelude::*;

verus! {

/// Custom external sink that accepts up to `max_accept` items and refuses any further push.
/// Implements `SinkSpec` + `SinkPush` and inherits `Sink<T>` via the blanket impl in `trait_def`.
#[verifier::reject_recursive_types(T)]
pub struct RefusingSink<T> {
    pub max_accept: usize,
    pub accepted: Vec<T>,
    pub refusals: usize,
}

impl<T> SinkSpec<T> for RefusingSink<T> {
    open spec fn sink_ready(&self, _view: ThreadView) -> bool {
        true
    }

    open spec fn sink_budget(&self) -> Option<nat> {
        None
    }

    open spec fn sink_always_accepts(&self) -> bool {
        false
    }

    open spec fn sink_accepted(
        old_self: &Self,
        new_self: &Self,
        item: T,
        _old_view: ThreadView,
        _new_view: ThreadView,
    ) -> bool {
        &&& old_self.accepted@.len() < old_self.max_accept
        &&& new_self.max_accept == old_self.max_accept
        &&& new_self.accepted@ == old_self.accepted@.push(item)
        &&& new_self.refusals == old_self.refusals
    }

    open spec fn sink_refused(
        old_self: &Self,
        new_self: &Self,
        _item: T,
        _old_view: ThreadView,
        _new_view: ThreadView,
    ) -> bool {
        &&& old_self.accepted@.len() >= old_self.max_accept
        &&& new_self.max_accept == old_self.max_accept
        &&& new_self.accepted@ == old_self.accepted@
        &&& new_self.refusals == if old_self.refusals < usize::MAX {
            (old_self.refusals + 1) as usize
        } else {
            old_self.refusals
        }
    }

    proof fn sink_ready_later(&self, _before: ThreadView, _after: ThreadView) {}
}

pub(crate) proof fn refusing_sink_transfer_summary<T>(
    initial: RefusingSink<T>,
    final_sink: RefusingSink<T>,
    items: Seq<T>,
    trace: TransferTrace<T, RefusingSink<T>>,
)
    requires
        sink_transferred(initial, final_sink, items, trace),
    ensures
        final_sink.max_accept == initial.max_accept,
        final_sink.accepted@ == initial.accepted@ + items,
        items.len() > 0 ==> final_sink.accepted@.len() <= final_sink.max_accept,
        final_sink.refusals == if trace.refused.is_some() {
            if initial.refusals < usize::MAX {
                (initial.refusals + 1) as usize
            } else {
                initial.refusals
            }
        } else {
            initial.refusals
        },
        trace.refused.is_some() ==> final_sink.accepted@.len() >= final_sink.max_accept,
    decreases items.len(),
{
    if items.len() == 0 {
        assert(final_sink.accepted@ =~= initial.accepted@ + items);
    } else {
        let n = (items.len() - 1) as int;
        let step_view = trace.step_views[n];
        assert(RefusingSink::<T>::sink_accepted(
            &trace.states[n], &trace.states[n + 1], items[n], step_view.0, step_view.1,
        ));
        let prefix = TransferTrace {
            states: trace.states.subrange(0, n + 1),
            step_views: trace.step_views.subrange(0, n),
            refused: None,
        };
        assert(sink_transferred(initial, trace.states[n], items.subrange(0, n), prefix));
        refusing_sink_transfer_summary(initial, trace.states[n], items.subrange(0, n), prefix);
        assert(final_sink.accepted@ =~= initial.accepted@ + items);
    }
}

} // verus!

#[verus_verify]
impl<T> SinkPush<T> for RefusingSink<T> {
    #[inline]
    fn push_with_view(&mut self, item: T, view: Tracked<&mut ViewSeen>) -> Result<(), T> {
        proof! { ThreadView::contains_refl(view@@); }
        if self.accepted.len() < self.max_accept {
            self.accepted.push(item);
            Ok(())
        } else {
            if self.refusals < usize::MAX {
                self.refusals += 1;
            }
            Err(item)
        }
    }
}

/// All three handles observe the same two cursor positions at rest.
#[verus_verify(spinoff_prover)]
fn a_single_producer_and_consumer_agree_on_the_idle_count() {
    proof_decl! {
        Single::requires_exclusive_ownership();
        let tracked p_view;
        let tracked c_view;
    }
    let (queue, mut producer, consumer) = {
        proof_with! { Ghost(false) => (Tracked(p_view), Tracked(c_view), _, _) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        ThreadView::join_contains(p_view@, c_view@);
        let tracked mut view = p_view.join(c_view);
        producer.spsc_attached_later(p_view@, view@);
        consumer.spsc_attached_later(c_view@, view@);
        let tracked initial = queue.spsc_idle_size(&producer, &consumer, view@);
        let ghost start = view@;
        let ghost sample;
    }
    let empty = {
        proof_with! { Tracked(&mut view), Tracked(Some(&initial)) => Ghost(sample) }
        queue.is_empty()
    };
    proof_decl! {
        assert(empty && sample.count() == 0);
        assert(queue.sampled_size(sample, start, view@));
        producer.spsc_attached_later(start, view@);
        let ghost first = view@;
        let ghost original = producer;
    }
    let sent = {
        proof_with! { Tracked(&mut view) => _ }
        producer.offer(11u64)
    };
    proof_decl! {
        assert(sent.is_ok());
        producer.same_handle_preserves_producer(&original, &queue);
        ThreadView::contains_trans(view@, first, start);
        consumer.spsc_attached_later(start, view@);
        let tracked bound = queue.spsc_idle_size(&producer, &consumer, view@);
        assert(bound.count() == 1);
        let ghost offered = view@;
        let ghost produced;
    }
    let size = {
        proof_with! { Tracked(&mut view), Tracked(Some(&bound)) => Ghost(produced) }
        producer.size_long()
    };
    proof_decl! {
        assert(size == 1);
        queue.producer_sample(&producer, produced, offered, view@);
        assert(produced.window() == 2 * (queue.configured_ring_slots() as int - 1));
        let ghost observed = view@;
        let ghost consumed;
        queue.issued_size_rights(&producer, &consumer, bound, offered, view@);
        consumer.spsc_attached_later(offered, view@);
    }
    let appears_empty = {
        proof_with! { Tracked(&mut view), Tracked(Some(&bound)) => Ghost(consumed) }
        consumer.is_empty()
    };
    proof! {
        assert(!appears_empty);
        queue.consumer_sample(&consumer, consumed, observed, view@);
        assert(consumed.window() == produced.window());
    }
}

#[verus_verify]
fn an_idle_single_writer_excludes_phantom_front_items() {
    proof_decl! {
        Single::requires_exclusive_ownership();
        let tracked writer;
        let tracked mut view;
        let tracked _birth;
    }
    let (_queue, producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(writer), Tracked(view), Tracked(_birth), _) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    proof! { assert(producer.spsc_ticket() == 0); }
    {
        proof_decl! { let tracked peek; }
        let observed = {
            proof_with! { Tracked(&mut view), Tracked(None) => (Tracked(peek), _, _) }
            consumer.peek()
        };
        proof! {
            if observed.is_some() {
                peek.tracked_unwrap().before_writer(
                    &producer, vstd::invariant::create_open_invariant_credit(), writer@,
                );
                assert(false);
            }
            assert(observed.is_none());
        }
    }
    proof_decl! { let tracked polled; }
    let value = {
        proof_with! { Tracked(&mut view), Tracked(None) => (Tracked(polled), _, _, _, _) }
        consumer.poll()
    };
    proof! {
        if value.is_some() {
            polled.tracked_unwrap().before_writer(
                &producer, vstd::invariant::create_open_invariant_credit(), writer@,
            );
            assert(false);
        }
        assert(value.is_none());
        assert(consumer.spsc_ticket() == 0);
    }
}

verus! {

/// Each dequeue and enqueue at the same ticket name the same publication.
proof fn matching_fill_and_drain<T>(
    tracked filled: &Map<int, crate::queues::SpscEnqueue<T, crate::queues::TaggedSlot<T>>>,
    tracked taken: &Map<int, crate::queues::SpscDequeue<T, crate::queues::TaggedSlot<T>>>,
    end: int,
)
    requires
        0 <= end,
        forall |k: int| 0 <= k < end ==> {
            &&& #[trigger] filled.contains_key(k)
            &&& taken.contains_key(k)
            &&& filled[k].ticket() == taken[k].ticket()
            &&& filled[k].registry() == taken[k].registry()
        },
    ensures
        forall |k: int| 0 <= k < end ==> {
            &&& #[trigger] taken[k].item() == filled[k].item()
            &&& taken[k].published_view() == filled[k].published_view()
        },
    decreases end
{
    if end > 0 {
        matching_fill_and_drain(filled, taken, end - 1);
        let k = end - 1;
        assert(filled.contains_key(k));
        taken.tracked_borrow(k).agrees_with(filled.tracked_borrow(k));
    }
}

} // verus!

/// A published front survives an arbitrary fill. Peek keeps it in place,
/// poll takes it once and the next drain returns the original vector in order.
#[verus_verify(spinoff_prover)]
#[verus_spec(output =>
    ensures
        output.0 == first,
        output.1@ == old(batch)@,
        final(batch)@.len() == 0,
)]
fn a_growing_queue_returns_the_offered_item_and_the_whole_fill<T>(
    first: T,
    batch: &mut Vec<T>,
) -> (T, Vec<T>) {
    proof_decl! {
        Single::requires_exclusive_ownership();
        let tracked mut writer;
        let tracked reader;
        let ghost input = batch@;
    }
    let (_queue, mut producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(writer), Tracked(reader), _, _) }
        SpscQueue::<T>::new_with_handles(2)
    };
    proof_decl! { let tracked offered; }
    let sent = {
        proof_with! { Tracked(&mut writer) => Tracked(offered) }
        producer.offer(first)
    };
    proof_decl! {
        assert(sent.is_ok());
        let tracked front = offered.tracked_unwrap();
        let ghost after_offer = writer@;
        let tracked filled;
    }
    let moved = {
        proof_with! { Tracked(&mut writer) => Tracked(filled) }
        producer.fill(batch)
    };
    proof_decl! {
        assert(moved == input.len() && batch@.len() == 0);
        let ghost published = writer@;
        ThreadView::contains_trans(published, after_offer, front.published_view());
        ThreadView::join_contains(reader@, published);
        let tracked mut view = reader.join(writer);
        consumer.spsc_attached_later(reader@, view@);
        let ghost joined = view@;
        ThreadView::contains_trans(joined, published, front.published_view());
    }
    {
        proof_decl! { let tracked peek; let tracked empty; }
        let value = {
            proof_with! { Tracked(&mut view), Tracked(None) => (Tracked(peek), Tracked(empty), _) }
            consumer.peek()
        };
        proof! {
            if value.is_none() {
                empty.tracked_unwrap().excludes_visible(&front, joined);
                assert(false);
            }
            peek.tracked_unwrap().agrees_with(&front);
            assert(*value.unwrap() == first);
        }
    }
    proof_decl! {
        assert(consumer.spsc_ticket() == 0 && consumer.spsc_front_ready());
        let ghost after_peek = view@;
        let tracked polled;
    }
    let head = {
        proof_with! { Tracked(&mut view), Tracked(None) => (Tracked(polled), _, _, _, _) }
        consumer.poll()
    };
    let mut result = Vec::<T>::new();
    proof_decl! {
        assert(head.is_some());
        polled.tracked_unwrap().agrees_with(&front);
        assert(head == Some(first) && consumer.spsc_ticket() == 1);
        let ghost before_drain = view@;
        ThreadView::contains_trans(before_drain, after_peek, joined);
        ThreadView::contains_trans(before_drain, joined, published);
        let ghost initial = result;
        let tracked taken;
        let tracked stopped;
        let ghost trace;
    }
    let count = {
        proof_with! {
            Tracked(&mut view), Tracked(None), Tracked(None)
                => (Tracked(taken), Ghost(trace), Tracked(stopped), _, _, _, _, _)
        }
        consumer.drain_to(&mut result, moved as u64)
    };
    proof! {
        if count < moved {
            let tracked next = filled.tracked_borrow(count as int);
            ThreadView::contains_trans(before_drain, published, next.published_view());
            assert(trace.refused.is_none());
            stopped.tracked_unwrap().excludes_visible(next, before_drain);
            assert(false);
        }
        assert(count == moved && consumer.spsc_ticket() == producer.spsc_ticket());
        let ghost items = Seq::new(count as nat, |k: int| taken[k].item());
        assert forall |k: int| 0 <= k < count implies {
            &&& #[trigger] filled.contains_key(k)
            &&& taken.contains_key(k)
            &&& filled[k].ticket() == taken[k].ticket()
            &&& filled[k].registry() == taken[k].registry()
        } by {
            assert(filled[k].ticket() == 1 + k && taken[k].ticket() == 1 + k);
        }
        matching_fill_and_drain(&filled, &taken, count as int);
        assert forall |k: int| 0 <= k < count implies #[trigger] items[k] == input[k] by {
            assert(taken[k].item() == filled[k].item());
            assert(filled[k].item() == input[k]);
        }
        assert(items =~= input);
        vec_transfer_appends(initial, result, items);
        assert(result@ =~= input);
    }
    proof_decl! { let tracked extra; }
    let more = {
        proof_with! { Tracked(&mut view), Tracked(None) => (Tracked(extra), _, _, _, _) }
        consumer.poll()
    };
    proof! {
        if more.is_some() {
            extra.tracked_unwrap().before_writer(
                &producer, vstd::invariant::create_open_invariant_credit(), published,
            );
            assert(false);
        }
        assert(more.is_none());
    }
    (head.unwrap(), result)
}

#[verus_verify]
fn growing_spsc_tagged_poll_peek_drain_clear_and_batch(discard: bool) {
    proof_decl! {
        let tracked mut p_view;
        let tracked mut c_view;
        let tracked _birth;
    }
    let (queue, mut producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(p_view), Tracked(c_view), Tracked(_birth), _) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        Single::requires_exclusive_ownership();
        let ghost orig_producer = producer;
        let ghost orig_consumer = consumer;
    }

    // Offer 5 items (crossing chunk_size == 2 with a duplicate value).
    proof_decl! { let tracked r0; }
    let ok0 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r0) }
        producer.offer(10)
    };
    proof_decl! { let ghost p1 = producer; let ghost v0 = p_view@; let tracked r1; }
    let ok1 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r1) }
        producer.offer(20)
    };
    proof_decl! {
        producer.same_handle_trans(&p1, &orig_producer);
        let ghost p2 = producer;
        let ghost v1 = p_view@;
        let tracked r2;
    }
    let ok2 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r2) }
        producer.offer(20)
    };
    proof_decl! {
        producer.same_handle_trans(&p2, &orig_producer);
        let ghost p3 = producer;
        let ghost v2 = p_view@;
        let tracked r3;
    }
    let ok3 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r3) }
        producer.offer(30)
    };
    proof_decl! {
        producer.same_handle_trans(&p3, &orig_producer);
        let ghost p4 = producer;
        let ghost v3 = p_view@;
        let tracked r4;
    }
    let ok4 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r4) }
        producer.offer(40)
    };
    proof_decl! {
        assert(ok0 == Ok(()) && ok1 == Ok(()) && ok2 == Ok(()) && ok3 == Ok(()) && ok4 == Ok(()));
        let tracked e0 = r0.tracked_unwrap();
        let tracked e1 = r1.tracked_unwrap();
        let tracked e2 = r2.tracked_unwrap();
        let tracked e3 = r3.tracked_unwrap();
        let tracked e4 = r4.tracked_unwrap();
        ThreadView::contains_trans(v1, v0, e0.published_view());
        ThreadView::contains_trans(v2, v1, e0.published_view());
        ThreadView::contains_trans(v2, v1, e1.published_view());
        ThreadView::contains_trans(v3, v2, e0.published_view());
        ThreadView::contains_trans(v3, v2, e1.published_view());
        ThreadView::contains_trans(v3, v2, e2.published_view());
        ThreadView::contains_trans(p_view@, v3, e0.published_view());
        ThreadView::contains_trans(p_view@, v3, e1.published_view());
        ThreadView::contains_trans(p_view@, v3, e2.published_view());
        ThreadView::contains_trans(p_view@, v3, e3.published_view());
        producer.same_handle_trans(&p4, &orig_producer);
        producer.same_handle_preserves_producer(&orig_producer, &queue);
        assert(queue.producer_here(&producer));
        let ghost before_q_size = p_view@;
    }

    // Exercise size_long and is_empty on Queue, Producer, and Consumer.
    let q_sz = {
        proof_with! { Tracked(&mut p_view), Tracked(None) => _ }
        queue.size_long()
    };
    proof_decl! { let ghost mid_q_size = p_view@; }
    let _q_empty = {
        proof_with! { Tracked(&mut p_view), Tracked(None) => _ }
        queue.is_empty()
    };
    proof! {
        ThreadView::contains_trans(p_view@, mid_q_size, before_q_size);
        producer.spsc_attached_later(before_q_size, p_view@);
    }
    proof_decl! { let ghost after_q_empty = p_view@; }
    let p_sz = {
        proof_with! { Tracked(&mut p_view), Tracked(None) => _ }
        producer.size_long()
    };
    proof_decl! {
        let ghost after_p_sz = p_view@;
        ThreadView::contains_trans(after_p_sz, after_q_empty, before_q_size);
    }
    let _p_empty = {
        proof_with! { Tracked(&mut p_view), Tracked(None) => _ }
        producer.is_empty()
    };
    proof! { ThreadView::contains_trans(p_view@, after_p_sz, before_q_size); }
    let c_sz = {
        proof_with! { Tracked(&mut c_view), Tracked(None) => _ }
        consumer.size_long()
    };
    let _c_empty = {
        proof_with! { Tracked(&mut c_view), Tracked(None) => _ }
        consumer.is_empty()
    };
    proof_decl! {
        assert(q_sz < (1u64 << 63) && p_sz < (1u64 << 63) && c_sz < (1u64 << 63));
        // Join producer's view into consumer's view (modeling single-thread / happens-before order).
        let ghost pre_join_c = c_view@;
        let ghost pre_join_p = p_view@;
        let tracked mut c_view = c_view.join(p_view);
        ThreadView::join_contains(pre_join_c, pre_join_p);
        consumer.spsc_attached_later(pre_join_c, c_view@);
        ThreadView::contains_trans(pre_join_p, before_q_size, e0.published_view());
        ThreadView::contains_trans(pre_join_p, before_q_size, e1.published_view());
        ThreadView::contains_trans(pre_join_p, before_q_size, e2.published_view());
        ThreadView::contains_trans(pre_join_p, before_q_size, e3.published_view());
        ThreadView::contains_trans(pre_join_p, before_q_size, e4.published_view());
        ThreadView::contains_trans(c_view@, pre_join_p, e0.published_view());
        ThreadView::contains_trans(c_view@, pre_join_p, e1.published_view());
        ThreadView::contains_trans(c_view@, pre_join_p, e2.published_view());
        ThreadView::contains_trans(c_view@, pre_join_p, e3.published_view());
        ThreadView::contains_trans(c_view@, pre_join_p, e4.published_view());
        let ghost joined_view = c_view@;
    }

    // Unconditional peek #1: empty witness contradicts e0.published_view() covered by c_view@.
    {
        proof_decl! { let tracked pk0; let tracked empty0; }
        let peeked = {
            proof_with! { Tracked(&mut c_view), Tracked(None) => (Tracked(pk0), Tracked(empty0), _) }
            consumer.peek()
        };
        proof! {
            if peeked.is_none() {
                let tracked emp = empty0.tracked_unwrap();
                emp.excludes_visible(&e0, joined_view);
                assert(false);
            }
            assert(peeked.is_some());
        }
        let observed = *peeked.unwrap();
        proof! {
            let tracked pk = pk0.tracked_unwrap();
            pk.agrees_with(&e0);
            assert(observed == 10u64);
            assert(consumer.spsc_held_peek());
            assert(consumer.spsc_front_ready());
        }
    }
    proof_decl! {
        let ghost c1 = consumer;
        let ghost after_pk0 = c_view@;
    }
    if discard {
        proof_decl! { let tracked cleared; }
        {
            proof_with! { Tracked(&mut c_view), Tracked(None) => Tracked(cleared) }
            consumer.clear();
        }
        proof! {
            assert(cleared.count > 0);
            let tracked last = cleared.single.tracked_borrow(cleared.count - 1);
            last.before_writer(
                &producer, vstd::invariant::create_open_invariant_credit(), before_q_size,
            );
            assert(cleared.count <= 5);
            let tracked stop = cleared.empty.tracked_borrow();
            ThreadView::contains_trans(stop.observed_from(), after_pk0, joined_view);
            if cleared.count == 1 {
                stop.excludes_visible(&e1, joined_view);
                assert(false);
            }
            if cleared.count == 2 {
                stop.excludes_visible(&e2, joined_view);
                assert(false);
            }
            if cleared.count == 3 {
                stop.excludes_visible(&e3, joined_view);
                assert(false);
            }
            if cleared.count == 4 {
                stop.excludes_visible(&e4, joined_view);
                assert(false);
            }
            assert(cleared.count == 5 && consumer.spsc_ticket() == 5);
            assert(stop.ticket() == 5 && !consumer.spsc_held_peek());
            let tracked d0 = cleared.single.tracked_borrow(0);
            d0.agrees_with(&e0);
            assert(d0.ticket() == 0 && d0.item() == 10u64);
            assert(c_view@.contains(e0.published_view()));
            let tracked d1 = cleared.single.tracked_borrow(1);
            d1.agrees_with(&e1);
            assert(d1.ticket() == 1 && d1.item() == 20u64);
            assert(c_view@.contains(e1.published_view()));
            let tracked d2 = cleared.single.tracked_borrow(2);
            d2.agrees_with(&e2);
            assert(d2.ticket() == 2 && d2.item() == 20u64);
            assert(c_view@.contains(e2.published_view()));
            let tracked d3 = cleared.single.tracked_borrow(3);
            d3.agrees_with(&e3);
            assert(d3.ticket() == 3 && d3.item() == 30u64);
            assert(c_view@.contains(e3.published_view()));
            let tracked d4 = cleared.single.tracked_borrow(4);
            d4.agrees_with(&e4);
            assert(d4.ticket() == 4 && d4.item() == 40u64);
            assert(c_view@.contains(e4.published_view()));
        }
        return;
    }
    // Unconditional peek #2 (idempotent via spsc_held_peek).
    {
        proof_decl! { let tracked pk1; let tracked _empty1; }
        let peeked2 = {
            proof_with! { Tracked(&mut c_view), Tracked(None) => (Tracked(pk1), Tracked(_empty1), _) }
            consumer.peek()
        };
        proof! { assert(peeked2.is_some()); }
        let observed2 = *peeked2.unwrap();
        proof! {
            let tracked pk = pk1.tracked_unwrap();
            pk.agrees_with(&e0);
            assert(observed2 == 10u64);
            assert(consumer.spsc_held_peek());
        }
    }
    proof_decl! {
        consumer.same_handle_trans(&c1, &orig_consumer);
        let ghost c2 = consumer;
        let ghost after_pk1 = c_view@;
        ThreadView::contains_trans(after_pk1, after_pk0, joined_view);
    }
    // Unconditional poll: returns Some(10u64).
    {
        proof_decl! { let tracked d0; let tracked _emp_poll; }
        let popped = {
            proof_with! { Tracked(&mut c_view), Tracked(None) => (Tracked(d0), Tracked(_emp_poll), _, _, _) }
            consumer.poll()
        };
        proof! {
            assert(popped.is_some());
            let tracked deq = d0.tracked_unwrap();
            deq.agrees_with(&e0);
            assert(popped == Some(10u64));
            assert(consumer.spsc_ticket() == 1);
            assert(!consumer.spsc_held_peek());
        }
    }
    proof_decl! {
        consumer.same_handle_trans(&c2, &orig_consumer);
        let ghost c3 = consumer;
        let ghost before_dw = c_view@;
        ThreadView::contains_trans(before_dw, after_pk1, joined_view);
        ThreadView::contains_trans(before_dw, joined_view, e1.published_view());
        ThreadView::contains_trans(before_dw, joined_view, e2.published_view());
        ThreadView::contains_trans(before_dw, joined_view, e3.published_view());
        ThreadView::contains_trans(before_dw, joined_view, e4.published_view());
        let tracked dw_receipts;
        let ghost dw_trace;
        let tracked dw_empty;
    }

    // Unconditional drain_while stopping at 30: consumes [20, 20] and leaves 30 held at ticket 3.
    let stop_at_30 = verus_exec_expr! {
        |x: &u64| -> (res: bool)
            ensures
                res == (*x == 30u64),
        {
            *x == 30u64
        }
    };
    let dw_count = {
        proof_with! {
            Tracked(&mut c_view), Tracked(None) => (Tracked(dw_receipts), Ghost(dw_trace), Tracked(dw_empty), _, _, _, _)
        }
        consumer.drain_while(|_x: u64| {}, stop_at_30, 4)
    };
    proof! {
        consumer.same_handle_trans(&c3, &orig_consumer);
        if dw_empty.is_some() {
            let tracked emp = dw_empty.tracked_unwrap();
            if dw_count == 0 {
                emp.excludes_visible(&e1, before_dw);
                assert(false);
            } else if dw_count == 1 {
                emp.excludes_visible(&e2, before_dw);
                assert(false);
            } else if dw_count == 2 {
                emp.excludes_visible(&e3, before_dw);
                assert(false);
            } else {
                // dw_count == 3 implies checked[2] saw ticket 3 (30u64) and returned false.
                let tracked d2 = dw_receipts.tracked_borrow(2);
                d2.agrees_with(&e3);
                let c2_obs = dw_trace.checked[2];
                let ghost v = choose |v: &u64| *v == c2_obs.1 && #[trigger] call_ensures(c2_obs.0, (v,), c2_obs.2);
                assert(call_ensures(c2_obs.0, (v,), c2_obs.2));
                assert(false);
            }
        }
        if dw_count >= 3 {
            let tracked d2 = dw_receipts.tracked_borrow(2);
            d2.agrees_with(&e3);
            let c2_obs = dw_trace.checked[2];
            let ghost v = choose |v: &u64| *v == c2_obs.1 && #[trigger] call_ensures(c2_obs.0, (v,), c2_obs.2);
            assert(call_ensures(c2_obs.0, (v,), c2_obs.2));
            assert(false);
        }
        // Now dw_count < 3 and dw_empty.is_none(), so stop returned true at index dw_count.
        assert(dw_trace.checked.len() == dw_count as int + 1);
        if dw_count == 0 {
            consumer.spsc_held_agrees_with(&e1, c_view@);
            let c0_obs = dw_trace.checked[0];
            let ghost v = choose |v: &u64| *v == c0_obs.1 && #[trigger] call_ensures(c0_obs.0, (v,), c0_obs.2);
            assert(call_ensures(c0_obs.0, (v,), c0_obs.2));
            assert(false);
        } else if dw_count == 1 {
            consumer.spsc_held_agrees_with(&e2, c_view@);
            let c1_obs = dw_trace.checked[1];
            let ghost v = choose |v: &u64| *v == c1_obs.1 && #[trigger] call_ensures(c1_obs.0, (v,), c1_obs.2);
            assert(call_ensures(c1_obs.0, (v,), c1_obs.2));
            assert(false);
        }
        assert(dw_count == 2);
        let tracked dr0 = dw_receipts.tracked_borrow(0);
        let tracked dr1 = dw_receipts.tracked_borrow(1);
        dr0.agrees_with(&e1);
        dr1.agrees_with(&e2);
        assert(dw_trace.deliveries.len() == 2);
        assert(dw_trace.deliveries[0].1 == 20u64 && dw_trace.deliveries[1].1 == 20u64);
        assert(dw_trace.checked.len() == 3);
        consumer.spsc_held_agrees_with(&e3, c_view@);
        assert(dw_trace.checked[2].1 == 30u64 && dw_trace.checked[2].2);
        assert(consumer.spsc_held_peek() && consumer.spsc_front_ready());
        assert(consumer.spsc_ticket() == 3);
    }

    // Immediate poll unconditionally yields the stopped item 30u64.
    proof_decl! {
        let ghost c4 = consumer;
        let ghost after_dw = c_view@;
        let tracked d3;
        let tracked _emp3;
    }
    let after_stop = {
        proof_with! { Tracked(&mut c_view), Tracked(None) => (Tracked(d3), Tracked(_emp3), _, _, _) }
        consumer.poll()
    };
    proof! {
        consumer.same_handle_trans(&c4, &orig_consumer);
        ThreadView::contains_trans(c_view@, after_dw, before_dw);
        assert(after_stop.is_some());
        let tracked deq3 = d3.tracked_unwrap();
        deq3.agrees_with(&e3);
        assert(after_stop == Some(30u64));
        assert(consumer.spsc_ticket() == 4);
    }

    // Unconditional drain(limit = 1): yields ticket 4 (40u64) with delivery trace.
    proof_decl! {
        let ghost c5 = consumer;
        let ghost before_d = c_view@;
        ThreadView::contains_trans(before_d, before_dw, e4.published_view());
        let tracked d_receipts;
        let ghost d_trace;
        let tracked d_empty;
    }
    let d_count = {
        proof_with! { Tracked(&mut c_view), Tracked(None) => (Tracked(d_receipts), Ghost(d_trace), Tracked(d_empty), _, _, _) }
        consumer.drain(|_x: u64| {}, 1)
    };
    proof! {
        consumer.same_handle_trans(&c5, &orig_consumer);
        if d_count == 0 {
            let tracked emp = d_empty.tracked_unwrap();
            emp.excludes_visible(&e4, before_d);
            assert(false);
        }
        assert(d_count == 1);
        let tracked dr4 = d_receipts.tracked_borrow(0);
        dr4.agrees_with(&e4);
        assert(d_trace.deliveries.len() == 1 && d_trace.deliveries[0].1 == 40u64);
        assert(consumer.spsc_ticket() == 5);
    }

    // QueuedBatch::of + QueuedBatch::next, drain_all, and clear (returning empty witness).
    let mut batch = {
        proof_with! { Tracked(&mut c_view), Tracked(None) => _ }
        QueuedBatch::of(&consumer)
    };
    proof_decl! {
        let ghost c6 = consumer;
        let tracked _b_deq;
        let tracked _b_emp;
    }
    let _b_item = {
        proof_with! { Tracked(&mut c_view), Tracked(None) => (Tracked(_b_deq), Tracked(_b_emp), _, _) }
        batch.next(&mut consumer)
    };
    proof_decl! {
        consumer.same_handle_trans(&c6, &orig_consumer);
        let ghost c7 = consumer;
        let tracked da_receipts;
        let ghost _da_trace;
        let tracked _da_empty;
    }
    let _da_count = {
        proof_with! { Tracked(&mut c_view), Tracked(None) => (Tracked(da_receipts), Ghost(_da_trace), Tracked(_da_empty), _, _, _) }
        consumer.drain_all(|_x: u64| {})
    };
    proof_decl! {
        consumer.same_handle_trans(&c7, &orig_consumer);
        let ghost c8 = consumer;
        let tracked cleared;
    }
    {
        proof_with! { Tracked(&mut c_view), Tracked(None) => Tracked(cleared) }
        consumer.clear();
    }
    proof! {
        let tracked cl_empty = cleared.empty.tracked_unwrap();
        assert(cl_empty.registry() == consumer.spsc_registry());
        assert(cl_empty.ticket() == consumer.spsc_ticket());
        assert(!consumer.spsc_held_peek() && !consumer.spsc_front_ready());
        consumer.same_handle_trans(&c8, &orig_consumer);
        consumer.same_handle_preserves_consumer(&orig_consumer, &queue);
        assert(queue.consumer_here(&consumer));
        assert(consumer.droppable(c_view@));
        ThreadView::contains_refl(c_view@);
        consumer.droppable_later(c_view@, c_view@);
    }
}

#[verus_verify]
fn bounded_and_pooled_spsc_tagged_and_pointer_consumer<T: CompactPointer>(a: T, b: T, c: T) {
    // 1. Bounded TaggedSlot via bounded_with_handles: unconditional peek -> poll after offer.
    proof! {
        Single::requires_exclusive_ownership();
        assert(3 < MAX_SIZE) by (compute);
    }
    proof_decl! {
        let tracked mut bp_view;
        let tracked mut bc_view;
        let tracked _bstart;
    }
    let (bqueue, mut bprod, mut bcons) = {
        proof_with! { Ghost(false) => (Tracked(bp_view), Tracked(bc_view), Tracked(_bstart), _) }
        SpscQueue::<u64>::bounded_with_handles(3)
    };
    proof_decl! { let ghost orig_bcons = bcons; let tracked br0; }
    let bres0 = {
        proof_with! { Tracked(&mut bp_view) => Tracked(br0) }
        bprod.offer(77)
    };
    proof_decl! {
        let ghost pre_bc = bc_view@;
        let ghost pre_bp = bp_view@;
        let tracked mut bc_view = bc_view.join(bp_view);
        ThreadView::join_contains(pre_bc, pre_bp);
        bcons.spsc_attached_later(pre_bc, bc_view@);
    }
    if bres0.is_ok() {
        proof_decl! {
            let tracked be0 = br0.tracked_unwrap();
            ThreadView::contains_trans(bc_view@, pre_bp, be0.published_view());
            let ghost b_joined = bc_view@;
        }
        {
            proof_decl! { let tracked bpk; let tracked bemp; }
            let peeked = {
                proof_with! { Tracked(&mut bc_view), Tracked(None) => (Tracked(bpk), Tracked(bemp), _) }
                bcons.peek()
            };
            proof! {
                if peeked.is_none() {
                    let tracked emp = bemp.tracked_unwrap();
                    emp.excludes_visible(&be0, b_joined);
                    assert(false);
                }
                assert(peeked.is_some());
            }
            let v = *peeked.unwrap();
            proof! {
                let tracked pk = bpk.tracked_unwrap();
                pk.agrees_with(&be0);
                assert(v == 77u64);
                assert(bcons.spsc_held_peek());
            }
        }
        proof_decl! { let ghost bcons1 = bcons; let tracked bdeq; let tracked _bemp2; }
        let polled = {
            proof_with! { Tracked(&mut bc_view), Tracked(None) => (Tracked(bdeq), Tracked(_bemp2), _, _, _) }
            bcons.poll()
        };
        proof! {
            bcons.same_handle_trans(&bcons1, &orig_bcons);
            assert(polled.is_some());
            let tracked d = bdeq.tracked_unwrap();
            d.agrees_with(&be0);
            assert(polled == Some(77u64));
        }
    } else {
        proof! { bcons.same_handle_refl(); }
    }
    proof! {
        bcons.same_handle_preserves_consumer(&orig_bcons, &bqueue);
        assert(bcons.droppable(bc_view@) && bqueue.consumer_here(&bcons));
    }

    // 2. Growing PointerSpscQueue via with_pool_and_handles (chunk_size 2, crossing LINK).
    proof! { PointerSpscQueue::<T>::small_pool_limit_supported(2); }
    proof_decl! {
        let tracked mut pp_view;
        let tracked mut pc_view;
        let tracked _pbirth;
    }
    let (pqueue, mut pprod, mut pcons) = {
        proof_with! { Ghost(false) => (Tracked(pp_view), Tracked(pc_view), Tracked(_pbirth), _) }
        PointerSpscQueue::<T>::with_pool_and_handles(2, 2)
    };
    proof_decl! { let ghost orig_pcons = pcons; let tracked pr0; }
    let pok0 = {
        proof_with! { Tracked(&mut pp_view) => Tracked(pr0) }
        pprod.offer(a)
    };
    proof_decl! { let ghost pv0 = pp_view@; let tracked pr1; }
    let pok1 = {
        proof_with! { Tracked(&mut pp_view) => Tracked(pr1) }
        pprod.offer(b)
    };
    proof_decl! { let ghost pv1 = pp_view@; let tracked pr2; }
    let pok2 = {
        proof_with! { Tracked(&mut pp_view) => Tracked(pr2) }
        pprod.offer(c)
    };
    proof_decl! {
        assert(pok0.is_ok() && pok1.is_ok() && pok2.is_ok());
        let tracked pe0 = pr0.tracked_unwrap();
        let tracked pe1 = pr1.tracked_unwrap();
        let tracked pe2 = pr2.tracked_unwrap();
        ThreadView::contains_trans(pv1, pv0, pe0.published_view());
        ThreadView::contains_trans(pp_view@, pv1, pe0.published_view());
        ThreadView::contains_trans(pp_view@, pv1, pe1.published_view());
        let ghost pre_pc = pc_view@;
        let ghost pre_pp = pp_view@;
        let tracked mut pc_view = pc_view.join(pp_view);
        ThreadView::join_contains(pre_pc, pre_pp);
        pcons.spsc_attached_later(pre_pc, pc_view@);
        ThreadView::contains_trans(pc_view@, pre_pp, pe0.published_view());
        ThreadView::contains_trans(pc_view@, pre_pp, pe1.published_view());
        ThreadView::contains_trans(pc_view@, pre_pp, pe2.published_view());
        let ghost p_joined = pc_view@;
    }
    {
        proof_decl! { let tracked ppk; let tracked pemp; }
        let peeked = {
            proof_with! { Tracked(&mut pc_view), Tracked(None) => (Tracked(ppk), Tracked(pemp), _) }
            pcons.peek()
        };
        proof! {
            if peeked.is_none() {
                let tracked emp = pemp.tracked_unwrap();
                emp.excludes_visible(&pe0, p_joined);
                assert(false);
            }
            assert(peeked.is_some());
            let tracked pk = ppk.tracked_unwrap();
            pk.agrees_with(&pe0);
            assert(*peeked.unwrap() == a);
        }
    }
    proof_decl! {
        let ghost pcons1 = pcons;
        let ghost after_ppeek = pc_view@;
        let tracked pdeq0;
        let tracked _pemp2;
    }
    let got0 = {
        proof_with! { Tracked(&mut pc_view), Tracked(None) => (Tracked(pdeq0), Tracked(_pemp2), _, _, _) }
        pcons.poll()
    };
    proof! {
        pcons.same_handle_trans(&pcons1, &orig_pcons);
        ThreadView::contains_trans(pc_view@, after_ppeek, p_joined);
        assert(got0.is_some());
        let tracked d = pdeq0.tracked_unwrap();
        d.agrees_with(&pe0);
        assert(got0 == Some(a));
    }
    let mut dst_vec: Vec<T> = Vec::new();
    proof_decl! {
        let ghost pcons2 = pcons;
        let ghost before_vec = dst_vec;
        let ghost before_pdrain = pc_view@;
        ThreadView::contains_trans(before_pdrain, p_joined, pe1.published_view());
        ThreadView::contains_trans(before_pdrain, p_joined, pe2.published_view());
        let tracked pt_receipts;
        let ghost _pt_trace;
        let tracked pt_empty;
    }
    let moved = {
        proof_with! {
            Tracked(&mut pc_view), Tracked(None), Tracked(None) => (Tracked(pt_receipts), Ghost(_pt_trace), Tracked(pt_empty), _, _, _, _, _)
        }
        pcons.drain_to(&mut dst_vec, 2)
    };
    proof! {
        pcons.same_handle_trans(&pcons2, &orig_pcons);
        pcons.same_handle_preserves_consumer(&orig_pcons, &pqueue);
        if moved < 2 {
            let tracked emp = pt_empty.tracked_unwrap();
            if moved == 0 {
                emp.excludes_visible(&pe1, before_pdrain);
                assert(false);
            } else {
                emp.excludes_visible(&pe2, before_pdrain);
                assert(false);
            }
        }
        assert(moved == 2);
        let tracked pd0 = pt_receipts.tracked_borrow(0);
        let tracked pd1 = pt_receipts.tracked_borrow(1);
        pd0.agrees_with(&pe1);
        pd1.agrees_with(&pe2);
        let ghost moved_items = Seq::new(moved as nat, |i: int| pt_receipts[i].item());
        assert(moved_items =~= seq![b, c]);
        vec_transfer_appends(before_vec, dst_vec, moved_items);
        assert(dst_vec@ == seq![b, c]);
        assert(pqueue.consumer_here(&pcons) && pcons.droppable(pc_view@));
    }

    // 3. Checkout via Queue::new + try_consumer + attach_spsc_from_queue.
    proof_decl! { let tracked _gbirth; }
    let gqueue = {
        proof_with! { Ghost(false) => (Tracked(_gbirth), _) }
        SpscQueue::<u64>::new(2)
    };
    proof_decl! { let tracked mut v = ViewSeen::new(); }
    let checked = {
        proof_with! { Tracked(&mut v), Tracked(None), Tracked(&mut None) => _ }
        gqueue.try_consumer()
    };
    if checked.is_some() {
        let mut c_handle = checked.unwrap();
        proof! { c_handle.attach_spsc_from_queue(&gqueue, v@); }
        proof_decl! { let tracked _r; let tracked _e; }
        let _ = {
            proof_with! { Tracked(&mut v), Tracked(None) => (Tracked(_r), Tracked(_e), _, _, _) }
            c_handle.poll()
        };
        proof! { assert(c_handle.droppable(v@)); }
    }
}

#[verus_verify]
fn drain_to_all_verified_sinks_and_refusal_rollback() {
    a_partial_transfer_leaves_the_refused_occurrence_at_the_source(4);
    a_partial_transfer_leaves_the_refused_occurrence_at_the_source(u64::MAX);
}

#[verus_verify(spinoff_prover)]
#[verus_spec(requires limit >= 2)]
fn a_partial_transfer_leaves_the_refused_occurrence_at_the_source(limit: u64) {
    proof! { Single::requires_exclusive_ownership(); }
    proof_decl! {
        let tracked mut p_view;
        let tracked mut c_view;
        let tracked _birth;
    }
    let (queue, mut producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(p_view), Tracked(c_view), Tracked(_birth), _) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! { let tracked r0; }
    proof_decl! { let ghost before_offer0 = producer; }
    let ok0 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r0) }
        producer.offer(100)
    };
    proof! { producer.same_handle_preserves_producer(&before_offer0, &queue); }
    proof_decl! { let ghost v0 = p_view@; let tracked r1; }
    proof_decl! { let ghost before_offer1 = producer; }
    let ok1 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r1) }
        producer.offer(200)
    };
    proof! { producer.same_handle_preserves_producer(&before_offer1, &queue); }
    proof_decl! { let ghost v1 = p_view@; let tracked r2; }
    proof_decl! { let ghost before_offer2 = producer; }
    let ok2 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r2) }
        producer.offer(300)
    };
    proof! { producer.same_handle_preserves_producer(&before_offer2, &queue); }
    proof_decl! { let ghost v2 = p_view@; let tracked r3; }
    proof_decl! { let ghost before_offer3 = producer; }
    let ok3 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r3) }
        producer.offer(400)
    };
    proof! { producer.same_handle_preserves_producer(&before_offer3, &queue); }
    proof_decl! { let ghost v3 = p_view@; let tracked r4; }
    proof_decl! { let ghost before_offer4 = producer; }
    let ok4 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r4) }
        producer.offer(500)
    };
    proof! { producer.same_handle_preserves_producer(&before_offer4, &queue); }
    proof_decl! { let ghost v4 = p_view@; let tracked r5; }
    proof_decl! { let ghost before_offer5 = producer; }
    let ok5 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r5) }
        producer.offer(600)
    };
    proof! { producer.same_handle_preserves_producer(&before_offer5, &queue); }
    proof_decl! {
        assert(ok0.is_ok() && ok1.is_ok() && ok2.is_ok() && ok3.is_ok() && ok4.is_ok() && ok5.is_ok());
        let tracked e0 = r0.tracked_unwrap();
        let tracked e1 = r1.tracked_unwrap();
        let tracked e2 = r2.tracked_unwrap();
        let tracked e3 = r3.tracked_unwrap();
        let tracked e4 = r4.tracked_unwrap();
        let tracked e5 = r5.tracked_unwrap();
        ThreadView::contains_trans(v1, v0, e0.published_view());
        ThreadView::contains_trans(v2, v1, e0.published_view());
        ThreadView::contains_trans(v2, v1, e1.published_view());
        ThreadView::contains_trans(v3, v2, e0.published_view());
        ThreadView::contains_trans(v3, v2, e1.published_view());
        ThreadView::contains_trans(v3, v2, e2.published_view());
        ThreadView::contains_trans(v4, v3, e0.published_view());
        ThreadView::contains_trans(v4, v3, e1.published_view());
        ThreadView::contains_trans(v4, v3, e2.published_view());
        ThreadView::contains_trans(v4, v3, e3.published_view());
        ThreadView::contains_trans(p_view@, v4, e0.published_view());
        ThreadView::contains_trans(p_view@, v4, e1.published_view());
        ThreadView::contains_trans(p_view@, v4, e2.published_view());
        ThreadView::contains_trans(p_view@, v4, e3.published_view());
        ThreadView::contains_trans(p_view@, v4, e4.published_view());
        let ghost pre_c = c_view@;
        let ghost pre_p = p_view@;
        let tracked mut c_view = c_view.join(p_view);
        ThreadView::join_contains(pre_c, pre_p);
        consumer.spsc_attached_later(pre_c, c_view@);
        ThreadView::contains_trans(c_view@, pre_p, e0.published_view());
        ThreadView::contains_trans(c_view@, pre_p, e1.published_view());
        ThreadView::contains_trans(c_view@, pre_p, e2.published_view());
        ThreadView::contains_trans(c_view@, pre_p, e3.published_view());
        ThreadView::contains_trans(c_view@, pre_p, e4.published_view());
        ThreadView::contains_trans(c_view@, pre_p, e5.published_view());
        let ghost all_pub_view = c_view@;
    }

    // 1. Unconditional transfer into Vec<u64>.
    let mut vec_sink: Vec<u64> = Vec::new();
    proof_decl! {
        let ghost init_vec = vec_sink;
        let tracked rec_vec;
        let ghost _tr_vec;
        let tracked emp_vec;
    }
    proof_decl! { let ghost before_vec_push = consumer; }
    let n_vec = {
        proof_with! { Tracked(&mut c_view), Tracked(None), Tracked(None) => (Tracked(rec_vec), Ghost(_tr_vec), Tracked(emp_vec), _, _, _, _, _) }
        consumer.drain_to(&mut vec_sink, 1)
    };
    proof! { consumer.same_handle_preserves_consumer(&before_vec_push, &queue); }
    proof! {
        if n_vec == 0 {
            let tracked emp = emp_vec.tracked_unwrap();
            emp.excludes_visible(&e0, all_pub_view);
            assert(false);
        }
        assert(n_vec == 1);
        let tracked d = rec_vec.tracked_borrow(0);
        d.agrees_with(&e0);
        let ghost items = Seq::new(n_vec as nat, |i: int| rec_vec[i].item());
        assert(items =~= seq![100u64]);
        vec_transfer_appends(init_vec, vec_sink, items);
        assert(vec_sink@ == seq![100u64]);
    }

    // 2. Unconditional transfer + inspect into VecDeque<u64>.
    let mut deque_sink: VecDeque<u64> = VecDeque::new();
    proof_decl! {
        let ghost init_deque = deque_sink;
        let ghost before_deq = c_view@;
        ThreadView::contains_trans(before_deq, all_pub_view, e1.published_view());
        let tracked rec_deque;
        let ghost _tr_deque;
        let ghost ins_deque;
        let tracked emp_deque;
    }
    proof_decl! { let ghost before_deque_push = consumer; }
    let n_deque = {
        proof_with! {
            Tracked(&mut c_view), Tracked(None), Tracked(None) => (Tracked(rec_deque), Ghost(_tr_deque), Ghost(ins_deque), Tracked(emp_deque), _, _, _, _, _)
        }
        consumer.drain_to_inspect(&mut deque_sink, |_x: &u64| {}, 1)
    };
    proof! { consumer.same_handle_preserves_consumer(&before_deque_push, &queue); }
    proof! {
        if n_deque == 0 {
            let tracked emp = emp_deque.tracked_borrow();
            emp.excludes_visible(&e1, before_deq);
            assert(false);
        }
        assert(n_deque == 1);
        let tracked d = rec_deque.tracked_borrow(0);
        d.agrees_with(&e1);
        let ghost items = Seq::new(n_deque as nat, |i: int| rec_deque[i].item());
        assert(items =~= seq![200u64]);
        vec_deque_transfer_appends(init_deque, deque_sink, items);
        assert(deque_sink@ == seq![200u64]);
        assert(ins_deque.inspected.len() == 1 && ins_deque.inspected[0].1 == 200u64);
        assert(exists |v: &u64| *v == 200u64 && #[trigger] call_ensures(ins_deque.inspected[0].0, (v,), ()));
        ThreadView::contains_trans(c_view@, before_deq, all_pub_view);
    }

    // 3. Unconditional transfer into PlainQueue<u64>.
    let mut plain_sink: PlainQueue<u64> = PlainQueue::new(4);
    proof_decl! {
        let ghost init_plain = plain_sink;
        let ghost before_plain = c_view@;
        ThreadView::contains_trans(before_plain, all_pub_view, e2.published_view());
        let tracked rec_plain;
        let ghost tr_plain;
        let tracked emp_plain;
    }
    proof_decl! { let ghost before_plain_push = consumer; }
    let n_plain = {
        proof_with! { Tracked(&mut c_view), Tracked(None), Tracked(None) => (Tracked(rec_plain), Ghost(tr_plain), Tracked(emp_plain), _, _, _, _, _) }
        consumer.drain_to(&mut plain_sink, 1)
    };
    proof! { consumer.same_handle_preserves_consumer(&before_plain_push, &queue); }
    proof! {
        if n_plain == 0 {
            if tr_plain.refused.is_some() {
                assert(init_plain.contents().len() >= init_plain.limit());
                assert(false);
            }
            let tracked emp = emp_plain.tracked_borrow();
            emp.excludes_visible(&e2, before_plain);
            assert(false);
        }
        assert(n_plain == 1);
        let tracked d = rec_plain.tracked_borrow(0);
        d.agrees_with(&e2);
        let ghost items = Seq::new(n_plain as nat, |i: int| rec_plain[i].item());
        assert(items =~= seq![300u64]);
        plain_queue_transfer_appends(init_plain, plain_sink, items);
        assert(plain_sink.contents() == seq![300u64]);
        ThreadView::contains_trans(c_view@, before_plain, all_pub_view);
    }

    // 4. Queue-to-queue transfer into another SpscQueue's Producer<u64, Single>, then unconditional
    //    dst_cons.poll() == Some(400u64) tied via dst_prod.borrow_enqueue(0) + published_view().
    proof_decl! {
        let tracked mut dst_p_view;
        let tracked dst_c_view;
        let tracked _dst_birth;
    }
    let (_dst_q, mut dst_prod, mut dst_cons) = {
        proof_with! { Ghost(false) => (Tracked(dst_p_view), Tracked(dst_c_view), Tracked(_dst_birth), _) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! {
        let ghost before_join1 = c_view@;
        let ghost before_dp = dst_p_view@;
        let ghost before_dc = dst_c_view@;
        let tracked mid_view = c_view.join(dst_p_view);
        ThreadView::join_contains(before_join1, before_dp);
        let tracked mut joined_view = mid_view.join(dst_c_view);
        ThreadView::join_contains(mid_view@, before_dc);
        ThreadView::contains_trans(joined_view@, mid_view@, before_join1);
        ThreadView::contains_trans(joined_view@, mid_view@, before_dp);
        ThreadView::contains_trans(joined_view@, before_join1, all_pub_view);
        consumer.spsc_attached_later(before_join1, joined_view@);
        dst_prod.spsc_attached_later(before_dp, joined_view@);
        dst_cons.spsc_attached_later(before_dc, joined_view@);
        ThreadView::contains_trans(joined_view@, all_pub_view, e3.published_view());
        ThreadView::contains_trans(joined_view@, all_pub_view, e4.published_view());
        ThreadView::contains_trans(joined_view@, all_pub_view, e5.published_view());
        let ghost before_q2q = joined_view@;
        let ghost init_dst_prod = dst_prod;
        let tracked rec_prod;
        let ghost tr_prod;
        let tracked emp_prod;
    }
    proof_decl! { let ghost before_prod_push = consumer; }
    let n_prod = {
        proof_with! { Tracked(&mut joined_view), Tracked(None), Tracked(None) => (Tracked(rec_prod), Ghost(tr_prod), Tracked(emp_prod), _, _, _, _, _) }
        consumer.drain_to(&mut dst_prod, 1)
    };
    proof! { consumer.same_handle_preserves_consumer(&before_prod_push, &queue); }
    proof! {
        if n_prod == 0 {
            if tr_prod.refused.is_some() {
                assert(init_dst_prod.requested_bounded_capacity().is_none());
                assert(false);
            }
            let tracked emp = emp_prod.tracked_unwrap();
            emp.excludes_visible(&e3, before_q2q);
            assert(false);
        }
        assert(n_prod == 1);
        let tracked d3 = rec_prod.tracked_borrow(0);
        d3.agrees_with(&e3);
        let ghost items = Seq::new(n_prod as nat, |i: int| rec_prod[i].item());
        assert(items =~= seq![400u64]);
        producer_transfer_published_views(init_dst_prod, dst_prod, items, tr_prod, joined_view@);
        assert(dst_prod.spsc_ticket() == 1);
        assert(dst_prod.enqueued_ticket(0).is_some());
        dst_cons.spsc_attached_later(before_q2q, joined_view@);
        ThreadView::contains_refl(joined_view@);
        dst_prod.spsc_attached_later(joined_view@, joined_view@);
        assert(dst_prod.droppable(joined_view@));
    }
    proof_decl! {
        let ghost before_dst_poll = joined_view@;
        let tracked dst_deq;
        let tracked dst_emp;
    }
    let dst_popped = {
        proof_with! { Tracked(&mut joined_view), Tracked(None) => (Tracked(dst_deq), Tracked(dst_emp), _, _, _) }
        dst_cons.poll()
    };
    proof! {
        let tracked dst_enq0 = dst_prod.borrow_enqueue(0);
        if dst_popped.is_none() {
            let tracked emp = dst_emp.tracked_unwrap();
            emp.excludes_visible(dst_enq0, before_dst_poll);
            assert(false);
        }
        assert(dst_popped.is_some());
        let tracked deq = dst_deq.tracked_unwrap();
        deq.agrees_with(dst_enq0);
        assert(dst_popped == Some(400u64));
    }

    // 5. Custom RefusingSink<u64> (max_accept = 1) via drain_to_inspect:
    //    unconditionally accepts 500u64, inspects and refuses 600u64, leaves 600u64 ready at head,
    //    and the bounded producer below also refuses it.
    let mut refusing_sink = RefusingSink::<u64> {
        max_accept: 1,
        accepted: Vec::new(),
        refusals: 0,
    };
    proof_decl! {
        let tracked remaining = queue.spsc_transfer_bound(&producer, &consumer, p_view@);
        assert(remaining.available() == 2 && remaining.recorded_item(1) == Some(600u64));
        let ghost init_ref = refusing_sink;
        let ghost before_ref = joined_view@;
        ThreadView::contains_trans(before_ref, before_dst_poll, before_q2q);
        ThreadView::contains_trans(before_ref, before_q2q, e4.published_view());
        ThreadView::contains_trans(before_ref, before_q2q, e5.published_view());
        consumer.spsc_attached_later(before_dst_poll, joined_view@);
        let tracked rec_ref;
        let ghost tr_ref;
        let ghost ins_ref;
        let tracked emp_ref;
        let tracked first_retained;
    }
    let n_ref = {
        proof_with! {
            Tracked(&mut joined_view), Tracked(Some(&remaining)), Tracked(None) => (Tracked(rec_ref), Ghost(tr_ref), Ghost(ins_ref), Tracked(emp_ref), _, _, _, _, Tracked(first_retained))
        }
        consumer.drain_to_inspect(&mut refusing_sink, |_x: &u64| {}, limit)
    };
    proof! {
        let ghost ref_items = Seq::new(n_ref as nat, |i: int| rec_ref[i].item());
        refusing_sink_transfer_summary(init_ref, refusing_sink, ref_items, tr_ref);
        if n_ref == 0 {
            if tr_ref.refused.is_some() {
                assert(false);
            }
            let tracked emp = emp_ref.tracked_borrow();
            emp.excludes_visible(&e4, before_ref);
            assert(false);
        }
        assert(n_ref == 1);
        if tr_ref.refused.is_none() {
            let tracked emp = emp_ref.tracked_borrow();
            emp.excludes_visible(&e5, before_ref);
            assert(false);
        }
        assert(tr_ref.refused.is_some());
        first_retained.tracked_borrow().agrees_with(&e5);
        assert(first_retained.unwrap().ticket() == 5);
        assert(tr_ref.refused.unwrap().1.contains(e5.published_view()));
        assert(tr_ref.refused.unwrap().1.contains(tr_ref.step_views[0].1));
        let tracked d4 = rec_ref.tracked_borrow(0);
        d4.agrees_with(&e4);
        assert(ref_items =~= seq![500u64]);
        assert(refusing_sink.accepted@ == seq![500u64]);
        assert(refusing_sink.refusals == 1);
        assert(ins_ref.inspected.len() == 2);
        let ghost ins0 = ins_ref.inspected[0];
        let ghost ins1 = ins_ref.inspected[1];
        assert(ins0.1 == 500u64);
        assert(ins1.1 == tr_ref.refused.unwrap().0 && ins1.1 == 600u64);
        let ghost v0 = choose |v: &u64| *v == ins0.1 && #[trigger] call_ensures(ins0.0, (v,), ());
        let ghost v1 = choose |v: &u64| *v == ins1.1 && #[trigger] call_ensures(ins1.0, (v,), ());
        assert(*v0 == 500u64 && call_ensures(ins0.0, (v0,), ()));
        assert(*v1 == ins1.1 && call_ensures(ins1.0, (v1,), ()));
        assert(consumer.spsc_front_ready());
        assert(consumer.spsc_ticket() == 5);
    }

    // 6. Bounded capacity-1 Producer sink (fallible built-in producer sink).
    proof! { assert(1 < MAX_SIZE) by (compute); }
    proof_decl! {
        let tracked mut bounded_p_view;
        let tracked bounded_c_view;
        let tracked _bounded_birth;
    }
    let (bounded_q, mut bounded_prod, bounded_cons) = {
        proof_with! { Ghost(false) => (Tracked(bounded_p_view), Tracked(bounded_c_view), Tracked(_bounded_birth), _) }
        SpscQueue::<u64>::bounded_with_handles(1)
    };
    proof_decl! {
        let ghost birth = bounded_prod;
        let tracked _fill_r;
    }
    let sent = {
        proof_with! { Tracked(&mut bounded_p_view) => Tracked(_fill_r) }
        bounded_prod.offer(999)
    };
    proof_decl! {
        assert(sent.is_ok() && bounded_prod.spsc_ticket() == 1);
        bounded_prod.same_handle_preserves_producer(&birth, &bounded_q);
        let tracked mut b_view = joined_view.join(bounded_p_view);
        ThreadView::join_contains(joined_view@, bounded_p_view@);
        consumer.spsc_attached_later(joined_view@, b_view@);
        bounded_prod.spsc_attached_later(bounded_p_view@, b_view@);
        let ghost init_bounded = bounded_prod;
        let tracked rec_bprod;
        let ghost tr_bprod;
        let tracked _emp_bprod;
        let tracked retained_again;
    }
    let n_bprod = {
        proof_with! { Tracked(&mut b_view), Tracked(None), Tracked(None) => (Tracked(rec_bprod), Ghost(tr_bprod), Tracked(_emp_bprod), _, _, _, _, Tracked(retained_again)) }
        consumer.drain_to(&mut bounded_prod, 4)
    };
    proof! {
        let ghost b_items = Seq::new(n_bprod as nat, |i: int| rec_bprod[i].item());
        producer_transfer_advances(init_bounded, bounded_prod, b_items);
        producer_transfer_published_views(init_bounded, bounded_prod, b_items, tr_bprod, b_view@);
        bounded_prod.same_handle_preserves_producer(&init_bounded, &bounded_q);
        bounded_q.bounded_spsc_window(
            &bounded_prod, &bounded_cons, b_view@, bounded_c_view@, vstd::invariant::create_open_invariant_credit(),
        );
        assert(n_bprod == 0 && tr_bprod.refused.is_some());
        let ghost refusal = tr_bprod.refused.unwrap();
        assert(bounded_prod.observed_full(refusal.1, refusal.2));
        assert(bounded_prod.full_observation() == Some((2int, 0int)));
        assert(consumer.spsc_front_ready() && consumer.spsc_ticket() == 5);
        retained_again.tracked_borrow().agrees_with(&e5);
        assert(refusal.0 == 600 && refusal.1.contains(e5.published_view()));
        ThreadView::contains_refl(b_view@);
        bounded_prod.spsc_attached_later(b_view@, b_view@);
        assert(bounded_prod.droppable(b_view@));
    }

    // Immediate poll unconditionally yields the refused front item 600u64 via spsc_front_ready().
    proof_decl! {
        let tracked after_ref_deq;
        let tracked _after_ref_emp;
    }
    let popped = {
        proof_with! { Tracked(&mut b_view), Tracked(None) => (Tracked(after_ref_deq), Tracked(_after_ref_emp), _, _, _) }
        consumer.poll()
    };
    proof! {
        assert(popped.is_some());
        let tracked d5 = after_ref_deq.tracked_unwrap();
        assert(d5.ticket() == 5);
        first_retained.tracked_borrow().agrees_with_dequeue(&d5);
        retained_again.tracked_borrow().agrees_with_dequeue(&d5);
        d5.agrees_with(&e5);
        assert(popped == Some(600u64));
        assert(consumer.spsc_ticket() == 6);
    }
}

#[verus_verify]
fn spsc_consumer_release_handoff_preserves_peeked_front() {
    proof! { Single::requires_exclusive_ownership(); }
    proof_decl! {
        let tracked mut p_view;
        let tracked mut c_view;
        let tracked _birth;
    }
    let (mut queue, mut producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(p_view), Tracked(c_view), Tracked(_birth), _) }
        SpscQueue::<u64>::new_with_handles(2)
    };
    proof_decl! { let ghost init_consumer = consumer; let tracked r0; }
    let ok0 = {
        proof_with! { Tracked(&mut p_view) => Tracked(r0) }
        producer.offer(42)
    };
    proof_decl! {
        assert(ok0.is_ok());
        let tracked e0 = r0.tracked_unwrap();
        let ghost pre_c = c_view@;
        let ghost pre_p = p_view@;
        let tracked mut c_view = c_view.join(p_view);
        ThreadView::join_contains(pre_c, pre_p);
        consumer.spsc_attached_later(pre_c, c_view@);
        ThreadView::contains_trans(c_view@, pre_p, e0.published_view());
        let ghost joined = c_view@;
    }

    // Peek front item unconditionally.
    {
        proof_decl! { let tracked pk0; let tracked emp0; }
        let peeked = {
            proof_with! { Tracked(&mut c_view), Tracked(None) => (Tracked(pk0), Tracked(emp0), _) }
            consumer.peek()
        };
        proof! {
            if peeked.is_none() {
                let tracked emp = emp0.tracked_unwrap();
                emp.excludes_visible(&e0, joined);
                assert(false);
            }
            assert(peeked.is_some());
            let tracked pk = pk0.tracked_unwrap();
            pk.agrees_with(&e0);
            assert(*peeked.unwrap() == 42u64);
            assert(consumer.spsc_held_peek() && consumer.spsc_ticket() == 0);
        }
    }

    // Exclusive checkout handoff: release -> try_consumer -> received_spsc_release -> poll.
    proof_decl! {
        consumer.same_handle_preserves_consumer(&init_consumer, &queue);
        let ghost pre_rel_view = c_view@;
        let ghost pre_rel_cons = consumer;
        let tracked pass = queue.take_consumer_checkout(pre_rel_view);
        queue.consumer_checkout_for(&consumer, pass);
        let tracked mut exclusive = Some(pass);
        let tracked rel;
    }
    {
        proof_with! { Tracked(&mut c_view), Tracked(&mut exclusive) => Tracked(rel) }
        consumer.release_handoff();
    }
    proof_decl! {
        pre_rel_cons.release_matches_queue(&queue, &rel);
        queue.consumer_flag_ready_later(pre_rel_view, c_view@);
        let ghost reserved_pass = exclusive.unwrap();
        queue.consumer_checkout_for(&pre_rel_cons, reserved_pass);
        queue.prove_reserved_checkout(reserved_pass, c_view@);
    }
    let re = {
        proof_with! { Tracked(&mut c_view), Tracked(None), Tracked(&mut exclusive) => _ }
        queue.try_consumer()
    };
    proof! { assert(re.is_some()); }
    let mut c2 = re.unwrap();
    proof! {
        let tracked returned_pass = exclusive.tracked_take();
        c2.received_spsc_release(&queue, &rel, reserved_pass, returned_pass, c_view@);
        c2.attach_spsc_from_queue(&queue, c_view@);
        queue.return_consumer_checkout(returned_pass);
        assert(c2.spsc_ticket() == 0 && c2.spsc_held_peek() && c2.spsc_front_ready());
    }
    proof_decl! { let tracked deq; let tracked _emp; }
    let polled = {
        proof_with! { Tracked(&mut c_view), Tracked(None) => (Tracked(deq), Tracked(_emp), _, _, _) }
        c2.poll()
    };
    proof! {
        assert(polled.is_some());
        let tracked d = deq.tracked_unwrap();
        d.agrees_with(&e0);
        assert(polled == Some(42u64));
        assert(c2.droppable(c_view@));
    }
}
