// verus: proven
//! Verified single-consumer poll, peek, drain, transfer, and size operations on [`Core`]
//! uniformly across SPSC, live multi-producer, and stationary bounded multi-producer protocols.

use super::super::trusted_drop::{HeadCommit, forget_head_commit};
use super::{Core, SlotStorage, UnifiedActiveFront};
use crate::queues::SpscEmptyObs;
use crate::queues::chunk::Chunk;
use crate::queues::chunk::spsc_ops_types::{SpscClaimed, SpscHeadCursor};
use crate::queues::consumer_reader::PhysicalReader;
use crate::queues::queue::Sink;
use crate::queues::queue::sink::TransferStep;
use crate::queues::queue_utils::SHIFT;
use crate::queues::sp_access::QueueWord;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::growing_protocol::consumer_cursor::ConsumerCursor;
#[cfg(verus_keep_ghost)]
use super::mp_protocol::{MpActiveFront, mp_consumer_active};
#[cfg(verus_keep_ghost)]
use super::{
    SpscActiveFront, mp_cursor_after_head_commit, unified_active_chunk_ptr, unified_active_slots,
    unified_consumer_active, unified_consumer_active_later, unified_front_ready,
    unified_front_ticket, unified_held_item, unified_held_some,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::live_window_types::ConsumerShare;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::mp_consumer_window::{mp_cursor_borrowed_any, retire_mp_transfer};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_consumer::proof::spsc_front_ticket;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::spsc_ops_types::{
    SpscHeldFront, SpscReaderToken, SpscRegistry, SpscShared, SpscTicketInstance,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::unified_consumer::{UnifiedBmpHeld, UnifiedConsumerOps, UnifiedMpHeld};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderProgress;
#[cfg(verus_keep_ghost)]
use crate::queues::queue::role_types::{SpscDrainTrace, SpscInspectTrace};
#[cfg(verus_keep_ghost)]
use crate::queues::queue::sink::{SinkSpec, TransferTrace, sink_transferred};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::{
    ConsumerCursor as MpConsumerCursor, ConsumerHeadState, ConsumerHeadTok, HeadRead, LiveOptInv,
    mp_entry_right_monotonic,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::observations::{self, PubReceipt, StartBound};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_mp::{BoundedMpAccess, BoundedMpOptInv};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::life::Hold;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::{
    ConsumerMode, GrowingReaderMeta, GrowingReaderToken, SpscOptInv,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::EmptyObservation;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use vstd::resource::frac_opt::Frac;

use crate::queues::chunk::live_window_types::PubReceipt as ErasedPubReceipt;

verus! {

broadcast use group_thread_view_axioms;

#[cfg(verus_keep_ghost)]
proof fn extend_sink_transferred_accepted<T, K: SinkSpec<T>>(
    orig_sink: K,
    prev_sink: K,
    new_sink: K,
    items: Seq<T>,
    states: Seq<K>,
    views: Seq<(ThreadView, ThreadView)>,
    new_item: T,
    v0: ThreadView,
    v1: ThreadView,
)
    requires
        sink_transferred(
            orig_sink,
            prev_sink,
            items,
            TransferTrace { states, step_views: views, refused: None },
        ),
        v1.contains(v0),
        K::sink_accepted(&prev_sink, &new_sink, new_item, v0, v1),
    ensures
        sink_transferred(
            orig_sink,
            new_sink,
            items.push(new_item),
            TransferTrace {
                states: states.push(new_sink),
                step_views: views.push((v0, v1)),
                refused: None,
            },
        ),
{
    let n = items.len() as int;
    let next_items = items.push(new_item);
    let next_states = states.push(new_sink);
    let next_views = views.push((v0, v1));
    assert(next_states[0] == orig_sink);
    assert(next_states[n + 1] == new_sink);
    assert forall |i: int| 0 <= i < next_items.len() implies {
        let sv = #[trigger] next_views[i];
        &&& sv.1.contains(sv.0)
        &&& K::sink_accepted(&next_states[i], &next_states[i + 1], next_items[i], sv.0, sv.1)
    } by {
        if i < n {
            assert(next_views[i] == views[i]);
            assert(next_states[i] == states[i]);
            assert(next_states[i + 1] == states[i + 1]);
            assert(next_items[i] == items[i]);
        } else {
            assert(i == n);
            assert(next_views[n] == (v0, v1));
            assert(next_states[n] == prev_sink);
            assert(next_states[n + 1] == new_sink);
            assert(next_items[n] == new_item);
        }
    };
}

#[cfg(verus_keep_ghost)]
proof fn finish_sink_transferred_refused<T, K: SinkSpec<T>>(
    orig_sink: K,
    prev_sink: K,
    new_sink: K,
    items: Seq<T>,
    states: Seq<K>,
    views: Seq<(ThreadView, ThreadView)>,
    refused_item: T,
    v0: ThreadView,
    v1: ThreadView,
)
    requires
        sink_transferred(
            orig_sink,
            prev_sink,
            items,
            TransferTrace { states, step_views: views, refused: None },
        ),
        v1.contains(v0),
        K::sink_refused(&prev_sink, &new_sink, refused_item, v0, v1),
    ensures
        sink_transferred(
            orig_sink,
            new_sink,
            items,
            TransferTrace {
                states,
                step_views: views,
                refused: Some((refused_item, v0, v1)),
            },
        ),
{
}

#[cfg(verus_keep_ghost)]
proof fn extend_inspected_trace<T, S: SlotStorage<T>, I: FnMut(&T)>(
    mode: ConsumerMode,
    orig_inspect: I,
    prior_inspected: Seq<(I, T, I)>,
    new_ins: (I, T, I),
    iter_total: u64,
    total: u64,
    prior_claims: Map<int, SpscClaimed<S>>,
    claims: Map<int, SpscClaimed<S>>,
    prior_mp_receipts: Map<int, PubReceipt<T>>,
    mp_receipts: Map<int, PubReceipt<T>>,
    trace_refused: Option<(T, ThreadView, ThreadView)>,
)
    requires
        prior_inspected.len() == iter_total as int,
        new_ins.0 == orig_inspect,
        new_ins.2 == orig_inspect,
        exists |v: &T| *v == new_ins.1 && #[trigger] call_ensures(orig_inspect, (v,), ()),
        forall |i: int| 0 <= i < prior_inspected.len() ==> {
            let ins = #[trigger] prior_inspected[i];
            &&& ins.0 == if i == 0 { orig_inspect } else { prior_inspected[i - 1].2 }
            &&& ins.0 == orig_inspect
            &&& ins.2 == orig_inspect
            &&& (exists |v: &T| *v == ins.1 && #[trigger] call_ensures(ins.0, (v,), ()))
            &&& (i < iter_total as int ==> ins.1 == (if mode is Spsc {
                S::item(prior_claims[i].record().payload)
            } else {
                prior_mp_receipts[i].1@.3
            }))
        },
        mode is Spsc ==> (forall |i: int| 0 <= i < iter_total as int ==> claims[i] == prior_claims[i]),
        !(mode is Spsc) ==> (forall |i: int| 0 <= i < iter_total as int ==> mp_receipts[i] == prior_mp_receipts[i]),
        match trace_refused {
            None => {
                &&& total as int == iter_total as int + 1
                &&& new_ins.1 == (if mode is Spsc {
                    S::item(claims[iter_total as int].record().payload)
                } else {
                    mp_receipts[iter_total as int].1@.3
                })
            }
            Some((ri, _, _)) => {
                &&& total == iter_total
                &&& new_ins.1 == ri
            }
        },
    ensures
        ({
            let inspected = prior_inspected.push(new_ins);
            &&& inspected.len() == total as int + (if trace_refused.is_some() { 1int } else { 0int })
            &&& inspected[inspected.len() - 1].2 == orig_inspect
            &&& forall |i: int| 0 <= i < inspected.len() ==> {
                let ins = #[trigger] inspected[i];
                &&& ins.0 == if i == 0 { orig_inspect } else { inspected[i - 1].2 }
                &&& ins.0 == orig_inspect
                &&& ins.2 == orig_inspect
                &&& (exists |v: &T| *v == ins.1 && #[trigger] call_ensures(ins.0, (v,), ()))
                &&& (i < total as int ==> ins.1 == (if mode is Spsc {
                    S::item(claims[i].record().payload)
                } else {
                    mp_receipts[i].1@.3
                }))
                &&& (i == total as int ==> (trace_refused matches Some((ri, _, _)) && ins.1 == ri))
            }
        }),
{
    let inspected = prior_inspected.push(new_ins);
    assert forall |i: int| 0 <= i < inspected.len() implies ({
        let ins = #[trigger] inspected[i];
        &&& ins.0 == if i == 0 { orig_inspect } else { inspected[i - 1].2 }
        &&& ins.0 == orig_inspect
        &&& ins.2 == orig_inspect
        &&& (exists |v: &T| *v == ins.1 && #[trigger] call_ensures(ins.0, (v,), ()))
        &&& (i < total as int ==> ins.1 == (if mode is Spsc {
            S::item(claims[i].record().payload)
        } else {
            mp_receipts[i].1@.3
        }))
        &&& (i == total as int ==> (trace_refused matches Some((ri, _, _)) && ins.1 == ri))
    }) by {
        if i < iter_total as int {
            assert(inspected[i] == prior_inspected[i]);
            if i > 0 {
                assert(inspected[i - 1] == prior_inspected[i - 1]);
            }
            if mode is Spsc {
                assert(claims[i] == prior_claims[i]);
            } else {
                assert(mp_receipts[i] == prior_mp_receipts[i]);
            }
        } else {
            assert(i == iter_total as int);
            assert(inspected[i] == new_ins);
            if i > 0 {
                assert(inspected[i - 1] == prior_inspected[i - 1]);
            }
            let ghost v = choose |v: &T| *v == new_ins.1 && #[trigger] call_ensures(orig_inspect, (v,), ());
            assert(*v == inspected[i].1 && call_ensures(inspected[i].0, (v,), ()));
        }
    };
}

#[cfg(verus_keep_ghost)]
proof fn mp_cursor_restore_active_after_consume<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    old_cursor: MpConsumerCursor<T, S>,
    old_held: Option<UnifiedMpHeld<T, S, Chunk<T, S>>>,
    new_cursor: MpConsumerCursor<T, S>,
    share: ConsumerShare<T, S>,
    before: ThreadView,
    after: ThreadView,
)
    requires
        core.mp_attached(),
        after.contains(before),
        old_cursor.share.is_none(),
        new_cursor.share == Some(share),
        mp_consumer_active(
            core.mp_live_shared().constant(),
            core.head_chunk_id(),
            MpConsumerCursor { share: Some(share), ..old_cursor },
            old_held,
            before,
            false,
        ),
        new_cursor.head_tok.id() == old_cursor.head_tok.id(),
        new_cursor.head_tok@.head_tip == old_cursor.head_tok@.head_tip,
        new_cursor.head_tok@.head_pos == old_cursor.head_tok@.head_pos,
        new_cursor.head_tok@.head_view == old_cursor.head_tok@.head_view,
        new_cursor.head_tok@.gen_stamp == old_cursor.head_tok@.gen_stamp,
        new_cursor.head_tok@.gen_consumed == old_cursor.head_tok@.gen_consumed + 1,
        new_cursor.head_tok@.gen_cover_view == after,
        !new_cursor.head_tok@.word_loaned,
        new_cursor.head_tok@.word_loan_hist.is_none(),
        new_cursor.gen_receipt == old_cursor.gen_receipt,
        new_cursor.entry == old_cursor.entry,
        new_cursor.give == old_cursor.give,
        new_cursor.head_chunk == old_cursor.head_chunk,
        new_cursor.reader.id() == old_cursor.reader.id(),
        new_cursor.reader@.consumed == old_cursor.head_tok@.gen_consumed + 1,
        new_cursor.reader@.hold == Hold::Free,
        after.contains(new_cursor.reader@.floor),
        forall |i: usize| i < core.mp_live_shared().constant().slots
            && #[trigger] new_cursor.head_tok@.gen_vacated.contains_key(i)
            ==> (after.contains(new_cursor.head_tok@.gen_vacated[i].seen)
                || (old_cursor.head_tok@.gen_vacated.contains_key(i)
                    && new_cursor.head_tok@.gen_vacated[i] == old_cursor.head_tok@.gen_vacated[i])),
    ensures
        mp_consumer_active(
            core.mp_live_shared().constant(),
            core.head_chunk_id(),
            new_cursor,
            None,
            after,
            false,
        ),
{
    let ghost key = core.mp_live_shared().constant();
    let ghost meta = old_cursor.gen_receipt.1@.1;
    if !key.words.bounded() {
        mp_entry_right_monotonic(old_cursor.entry.unwrap(), meta, key.words.head(), before, after);
        ThreadView::contains_trans(after, before, old_cursor.give.unwrap()@.view);
    }
    ThreadView::contains_trans(after, before, key.base);
    ThreadView::contains_trans(after, before, old_cursor.head_tok@.head_view);
    ThreadView::contains_trans(after, before, meta.owner.1@.initialized_at());
    ThreadView::contains_refl(after);
    assert forall |i: usize| i < key.slots
        && #[trigger] new_cursor.head_tok@.gen_vacated.contains_key(i) implies
        after.contains(new_cursor.head_tok@.gen_vacated[i].seen) by {
        if !after.contains(new_cursor.head_tok@.gen_vacated[i].seen) {
            ThreadView::contains_trans(after, before, old_cursor.head_tok@.gen_vacated[i].seen);
        }
    };
    assert(mp_cursor_borrowed_any(
        key, MpConsumerCursor { share: None, ..new_cursor }, share, None, after,
    ));
}

#[cfg(verus_keep_ghost)]
proof fn mp_cursor_restore_active_after_republish<T, S: SlotStorage<T>>(
    core: &Core<T, S>,
    old_cursor: MpConsumerCursor<T, S>,
    old_held: Option<UnifiedMpHeld<T, S, Chunk<T, S>>>,
    new_cursor: MpConsumerCursor<T, S>,
    share: ConsumerShare<T, S>,
    before: ThreadView,
    after: ThreadView,
)
    requires
        core.mp_attached(),
        after.contains(before),
        old_cursor.share.is_none(),
        new_cursor.share == Some(share),
        mp_consumer_active(
            core.mp_live_shared().constant(),
            core.head_chunk_id(),
            MpConsumerCursor { share: Some(share), ..old_cursor },
            old_held,
            before,
            false,
        ),
        new_cursor.head_tok == old_cursor.head_tok,
        new_cursor.gen_receipt == old_cursor.gen_receipt,
        new_cursor.entry == old_cursor.entry,
        new_cursor.give == old_cursor.give,
        new_cursor.head_chunk == old_cursor.head_chunk,
        new_cursor.reader.id() == old_cursor.reader.id(),
        new_cursor.reader@.consumed == old_cursor.head_tok@.gen_consumed,
        new_cursor.reader@.hold == Hold::Free,
        new_cursor.reader@.floor == after,
    ensures
        mp_consumer_active(
            core.mp_live_shared().constant(),
            core.head_chunk_id(),
            new_cursor,
            None,
            after,
            false,
        ),
{
    let ghost key = core.mp_live_shared().constant();
    let ghost meta = old_cursor.gen_receipt.1@.1;
    if !key.words.bounded() {
        mp_entry_right_monotonic(old_cursor.entry.unwrap(), meta, key.words.head(), before, after);
        ThreadView::contains_trans(after, before, old_cursor.give.unwrap()@.view);
    }
    ThreadView::contains_trans(after, before, key.base);
    ThreadView::contains_trans(after, before, old_cursor.head_tok@.head_view);
    ThreadView::contains_trans(after, before, old_cursor.head_tok@.gen_cover_view);
    ThreadView::contains_trans(after, before, meta.owner.1@.initialized_at());
    ThreadView::contains_refl(after);
    assert forall |i: usize| i < key.slots
        && #[trigger] new_cursor.head_tok@.gen_vacated.contains_key(i) implies
        after.contains(new_cursor.head_tok@.gen_vacated[i].seen) by {
        ThreadView::contains_trans(after, before, old_cursor.head_tok@.gen_vacated[i].seen);
    };
    assert(mp_cursor_borrowed_any(
        key, MpConsumerCursor { share: None, ..new_cursor }, share, None, after,
    ));
}

/// Ghost outcome of a single drain step (tuple variants avoid shared VIR field names).
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(G)]
#[allow(dead_code, reason = "proof-only step tag erased from native builds")]
ghost enum DrainStep<T, F, G> {
    Empty,
    Stopped {
        stop_s0: G,
        stop_item: T,
        stop_s1: G,
    },
    Consumed {
        cons_s0: G,
        cons_item: T,
        cons_s1: G,
        cons_c0: F,
        cons_c1: F,
    },
}

type DrainStepResult<T, F, G> = (bool, Ghost<DrainStep<T, F, G>>, Tracked<Option<SpscEmptyObs>>);
type TransferStepResult<T, I> = (
    bool,
    Ghost<TransferStep<T>>,
    Ghost<Option<(I, T, I)>>,
    Tracked<Option<SpscEmptyObs>>,
);

/// Per-iteration verified drain step kept in a `verus!` trait so `sc_drain` carries no loop attribute.
trait ScDrainStep<T, S: SlotStorage<T>> {
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn sc_drain_step<F: FnMut(T), G: FnMut(&T) -> bool>(
        core: &Core<T, S>,
        consume: &mut F,
        stop: &mut G,
        head: &mut i64,
        total: &mut u64,
        limit: u64,
        Tracked(head_cursor): Tracked<&mut SpscHeadCursor>,
        Tracked(active): Tracked<&mut UnifiedActiveFront<T, S>>,
        Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(claims): Tracked<&mut Map<int, SpscClaimed<S>>>,
        Tracked(mp_receipts): Tracked<&mut Map<int, ErasedPubReceipt<T>>>,
        Ghost(orig_published): Ghost<int>,
    ) -> (res: DrainStepResult<T, F, G>)
        requires
            *old(total) < limit,
            0 <= orig_published,
            old(head_cursor).valid(),
            old(head_cursor).at(*old(head)),
            !old(head_cursor).position().pending,
            old(head_cursor).position().word == core.head_counter().loc(),
            old(head_cursor).position().first == 2 * orig_published,
            old(head_cursor).position().completed == *old(total),
            old(head_cursor).position().limit == limit,
            unified_consumer_active(core, *old(active), *old(reader), old(view)@, false),
            unified_front_ticket(core, *old(active), *old(reader)) == orig_published + *old(total) as int,
            core.consumer_mode() is Spsc ==>
                old(reader).unwrap()@.published <= unified_front_ticket(core, *old(active), *old(reader)),
            core.consumer_mode() is LiveMp ==>
                2 * orig_published <= old(active).mp.unwrap().cursor.head_tok@.head_pos
                    <= 2 * (orig_published + *old(total) as int),
            core.consumer_mode() is BoundedMp ==> {
                &&& old(active).bmp_held.is_none()
                &&& old(reader).unwrap()@.published == orig_published
                &&& old(reader).unwrap()@.ticket == orig_published + *old(total) as int
                &&& core.initial_allocation_view() matches Some(a) && old(view)@.contains(a)
            },
            forall |x: T| #[trigger] call_requires(*old(consume), (x,)),
            forall |x: &T| #[trigger] call_requires(*old(stop), (x,)),
            core.consumer_mode() is Spsc ==> {
                &&& (forall |i: int| #[trigger] old(claims).contains_key(i) <==> 0 <= i < *old(total) as int)
                &&& (forall |i: int| 0 <= i < *old(total) as int ==> {
                    let c = #[trigger] old(claims)[i];
                    &&& c.registry() == core.spsc_registry_id()
                    &&& c.record().ticket == orig_published + i
                })
            },
            !(core.consumer_mode() is Spsc) ==> old(claims).dom().is_empty(),
            core.consumer_mode() is LiveMp ==> {
                let key = core.mp_live_shared().constant();
                &&& (forall |i: int| #[trigger] old(mp_receipts).contains_key(i) <==> 0 <= i < *old(total) as int)
                &&& (forall |i: int| 0 <= i < *old(total) as int ==> {
                    let r = #[trigger] old(mp_receipts)[i];
                    &&& observations::pub_issued(r, key.pub_log)
                    &&& r.1@.0 == orig_published + i
                })
            },
            !(core.consumer_mode() is LiveMp) ==> old(mp_receipts).dom().is_empty(),
        ensures
            final(view)@.contains(old(view)@),
            final(head_cursor).valid(),
            final(head_cursor).at(*final(head)),
            !final(head_cursor).position().pending,
            final(head_cursor).position().word == core.head_counter().loc(),
            final(head_cursor).position().first == 2 * orig_published,
            final(head_cursor).position().completed == *final(total),
            final(head_cursor).position().limit == limit,
            unified_consumer_active(core, *final(active), *final(reader), final(view)@, false),
            unified_front_ticket(core, *final(active), *final(reader)) == orig_published + *final(total) as int,
            core.consumer_mode() is Spsc ==>
                final(reader).unwrap()@.published <= unified_front_ticket(core, *final(active), *final(reader)),
            core.consumer_mode() is LiveMp ==> {
                &&& *final(reader) == *old(reader)
                &&& 2 * orig_published <= final(active).mp.unwrap().cursor.head_tok@.head_pos
                    <= 2 * (orig_published + *final(total) as int)
            },
            core.consumer_mode() is BoundedMp ==> {
                &&& final(active).bmp_held.is_none()
                &&& final(reader).unwrap()@.published == orig_published
                &&& final(reader).unwrap()@.ticket == orig_published + *final(total) as int
            },
            forall |x: T| #[trigger] call_requires(*final(consume), (x,)),
            forall |x: &T| #[trigger] call_requires(*final(stop), (x,)),
            res.0 == (res.1@ is Consumed),
            res.0 ==> *final(total) == *old(total) + 1
                && !unified_held_some(core, *final(active))
                && !unified_front_ready(core, *final(active), *final(reader)),
            !res.0 ==> *final(total) == *old(total),
            unified_front_ready(core, *old(active), *old(reader)) ==> !(res.1@ is Empty),
            res.1@ is Empty ==> {
                &&& *final(consume) == *old(consume)
                &&& *final(stop) == *old(stop)
                &&& !unified_held_some(core, *final(active))
                &&& !unified_front_ready(core, *final(active), *final(reader))
                &&& (core.consumer_mode() is Spsc ==> (
                    res.2@ matches Some(e)
                    && e.registry() == core.spsc_registry_id()
                    && e.ticket() == orig_published + *old(total) as int
                    && e.observed_from().contains(old(view)@)
                    && final(view)@.contains(e.observed_from())
                ))
                &&& (!(core.consumer_mode() is Spsc) ==> res.2@.is_none())
            },
            res.1@ matches DrainStep::Stopped { stop_s0, stop_item, stop_s1 } ==> {
                &&& res.2@.is_none()
                &&& *final(consume) == *old(consume)
                &&& stop_s0 == *old(stop) && stop_s1 == *final(stop) && stop_s1 == stop_s0
                &&& (core.consumer_mode() is Spsc ==> (
                    final(active).spsc.unwrap().held matches Some(hf)
                    && S::item(hf.front.claim.record().payload) == stop_item
                ))
                &&& (core.consumer_mode() is LiveMp ==> (
                    final(active).mp.unwrap().held matches Some(h)
                    && h.meta.item == stop_item
                    && h.meta.pos == orig_published + *old(total) as int
                    && observations::pub_issued(h.meta.receipt, core.mp_live_shared().constant().pub_log)
                    && h.meta.receipt.1@.0 == orig_published + *old(total) as int
                    && h.meta.receipt.1@.3 == h.meta.item
                ))
            },
            res.1@ matches DrainStep::Stopped { stop_item, .. } ==>
                exists |v: &T| *v == stop_item && #[trigger] call_ensures(*old(stop), (v,), true),
            res.1@ matches DrainStep::Consumed { cons_s0, cons_item, cons_s1, cons_c0, cons_c1 } ==> {
                &&& res.2@.is_none()
                &&& cons_s0 == *old(stop) && cons_s1 == *final(stop) && cons_s1 == cons_s0
                &&& cons_c0 == *old(consume) && cons_c1 == *final(consume) && cons_c1 == cons_c0
                &&& (core.consumer_mode() is Spsc ==>
                    cons_item == S::item(final(claims)[*old(total) as int].record().payload))
                &&& (core.consumer_mode() is LiveMp ==>
                    cons_item == final(mp_receipts)[*old(total) as int].1@.3)
                &&& call_ensures(cons_c0, (cons_item,), ())
            },
            res.1@ matches DrainStep::Consumed { cons_item, .. } ==>
                exists |v: &T| *v == cons_item && #[trigger] call_ensures(*old(stop), (v,), false),
            core.consumer_mode() is Spsc ==> {
                &&& (forall |i: int| #[trigger] final(claims).contains_key(i) <==> 0 <= i < *final(total) as int)
                &&& (forall |i: int| 0 <= i < *old(total) as int ==> final(claims)[i] == old(claims)[i])
                &&& (forall |i: int| 0 <= i < *final(total) as int ==> {
                    let c = #[trigger] final(claims)[i];
                    &&& c.registry() == core.spsc_registry_id()
                    &&& c.record().ticket == orig_published + i
                })
            },
            !(core.consumer_mode() is Spsc) ==> final(claims).dom().is_empty(),
            core.consumer_mode() is LiveMp ==> {
                let key = core.mp_live_shared().constant();
                &&& (forall |i: int| #[trigger] final(mp_receipts).contains_key(i) <==> 0 <= i < *final(total) as int)
                &&& (forall |i: int| 0 <= i < *old(total) as int ==> final(mp_receipts)[i] == old(mp_receipts)[i])
                &&& (forall |i: int| 0 <= i < *final(total) as int ==> {
                    let r = #[trigger] final(mp_receipts)[i];
                    &&& observations::pub_issued(r, key.pub_log)
                    &&& r.1@.0 == orig_published + i
                })
            },
            !(core.consumer_mode() is LiveMp) ==> final(mp_receipts).dom().is_empty(),
        opens_invariants any;
}

/// Per-iteration verified transfer step kept in a `verus!` trait so `sc_transfer` carries no loop attribute.
trait ScTransferStep<T, S: SlotStorage<T>> {
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn sc_transfer_step<K: Sink<T>, I: FnMut(&T)>(
        core: &Core<T, S>,
        sink: &mut K,
        inspect: &mut I,
        head: &mut i64,
        total: &mut u64,
        limit: u64,
        Tracked(head_cursor): Tracked<&mut SpscHeadCursor>,
        Tracked(active): Tracked<&mut UnifiedActiveFront<T, S>>,
        Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(claims): Tracked<&mut Map<int, SpscClaimed<S>>>,
        Tracked(mp_receipts): Tracked<&mut Map<int, ErasedPubReceipt<T>>>,
        Ghost(orig_published): Ghost<int>,
    ) -> (res: TransferStepResult<T, I>)
        requires
            *old(total) < limit,
            0 <= orig_published,
            unified_consumer_active(core, *old(active), *old(reader), old(view)@, false),
            !(core.consumer_mode() is BoundedMp),
            old(head_cursor).valid(),
            old(head_cursor).at(*old(head)),
            !old(head_cursor).position().pending,
            old(head_cursor).position().word == core.head_counter().loc(),
            old(head_cursor).position().first == 2 * orig_published,
            old(head_cursor).position().completed == *old(total),
            old(head_cursor).position().limit == limit,
            unified_front_ticket(core, *old(active), *old(reader)) == orig_published + *old(total) as int,
            core.consumer_mode() is Spsc ==>
                old(reader).unwrap()@.published <= unified_front_ticket(core, *old(active), *old(reader)),
            core.consumer_mode() is LiveMp ==>
                2 * orig_published <= old(active).mp.unwrap().cursor.head_tok@.head_pos
                    <= 2 * (orig_published + *old(total) as int),
            old(sink).sink_ready(old(view)@),
            crate::queues::queue::sink::sink_has_budget(old(sink), (limit - *old(total)) as nat),
            forall |x: &T| #[trigger] call_requires(*old(inspect), (x,)),
            core.consumer_mode() is Spsc ==> {
                &&& (forall |i: int| #[trigger] old(claims).contains_key(i) <==> 0 <= i < *old(total) as int)
                &&& (forall |i: int| 0 <= i < *old(total) as int ==> {
                    let c = #[trigger] old(claims)[i];
                    &&& c.registry() == core.spsc_registry_id()
                    &&& c.record().ticket == orig_published + i
                })
            },
            !(core.consumer_mode() is Spsc) ==> old(claims).dom().is_empty(),
            core.consumer_mode() is LiveMp ==> {
                let key = core.mp_live_shared().constant();
                &&& (forall |i: int| #[trigger] old(mp_receipts).contains_key(i) <==> 0 <= i < *old(total) as int)
                &&& (forall |i: int| 0 <= i < *old(total) as int ==> {
                    let r = #[trigger] old(mp_receipts)[i];
                    &&& observations::pub_issued(r, key.pub_log)
                    &&& r.1@.0 == orig_published + i
                })
            },
            !(core.consumer_mode() is LiveMp) ==> old(mp_receipts).dom().is_empty(),
        ensures
            final(view)@.contains(old(view)@),
            final(head_cursor).valid(),
            final(head_cursor).at(*final(head)),
            !final(head_cursor).position().pending,
            final(head_cursor).position().word == core.head_counter().loc(),
            final(head_cursor).position().first == 2 * orig_published,
            final(head_cursor).position().completed == *final(total),
            final(head_cursor).position().limit == limit,
            unified_consumer_active(core, *final(active), *final(reader), final(view)@, false),
            !unified_held_some(core, *final(active)),
            unified_front_ticket(core, *final(active), *final(reader)) == orig_published + *final(total) as int,
            core.consumer_mode() is Spsc ==>
                final(reader).unwrap()@.published <= unified_front_ticket(core, *final(active), *final(reader)),
            core.consumer_mode() is LiveMp ==> {
                &&& *final(reader) == *old(reader)
                &&& 2 * orig_published <= final(active).mp.unwrap().cursor.head_tok@.head_pos
                    <= 2 * (orig_published + *final(total) as int)
            },
            final(sink).sink_ready(final(view)@),
            crate::queues::queue::sink::sink_has_budget(final(sink), (limit - *final(total)) as nat),
            forall |x: &T| #[trigger] call_requires(*final(inspect), (x,)),
            res.0 == (res.1@ is Accepted),
            res.0 ==> *final(total) == *old(total) + 1
                && !unified_front_ready(core, *final(active), *final(reader)),
            !res.0 ==> *final(total) == *old(total),
            unified_front_ready(core, *old(active), *old(reader)) ==> !(res.1@ is Empty),
            res.1@ is Empty ==> {
                &&& *final(sink) == *old(sink)
                &&& *final(inspect) == *old(inspect)
                &&& !unified_front_ready(core, *final(active), *final(reader))
                &&& res.2@.is_none()
                &&& (core.consumer_mode() is Spsc ==> (
                    res.3@ matches Some(e)
                    && e.registry() == core.spsc_registry_id()
                    && e.ticket() == orig_published + *old(total) as int
                    && e.observed_from().contains(old(view)@)
                    && final(view)@.contains(e.observed_from())
                ))
                &&& (!(core.consumer_mode() is Spsc) ==> res.3@.is_none())
            },
            res.1@ matches TransferStep::Accepted { accepted_before, accepted_after } ==> {
                let item = if core.consumer_mode() is Spsc {
                    S::item(final(claims)[*old(total) as int].record().payload)
                } else {
                    final(mp_receipts)[*old(total) as int].1@.3
                };
                &&& res.3@.is_none()
                &&& accepted_after.contains(accepted_before)
                &&& final(view)@.contains(accepted_after)
                &&& K::sink_accepted(old(sink), final(sink), item, accepted_before, accepted_after)
                &&& res.2@ matches Some(ins)
                    && ins.0 == *old(inspect)
                    && ins.2 == *final(inspect)
                    && ins.2 == ins.0
                    && ins.1 == item
            },
            res.1@ matches TransferStep::Refused { refused_item, refused_before, refused_after } ==> {
                &&& res.3@.is_none()
                &&& (core.consumer_mode() is Spsc ==> final(reader).unwrap()@.republished)
                &&& refused_after.contains(refused_before)
                &&& final(view)@.contains(refused_after)
                &&& K::sink_refused(old(sink), final(sink), refused_item, refused_before, refused_after)
                &&& res.2@ matches Some(ins)
                    && ins.0 == *old(inspect)
                    && ins.2 == *final(inspect)
                    && ins.2 == ins.0
                    && ins.1 == refused_item
            },
            res.2@ matches Some((_, ins_item, _)) ==>
                exists |v: &T| *v == ins_item && #[trigger] call_ensures(*old(inspect), (v,), ()),
            core.consumer_mode() is Spsc ==> {
                &&& (forall |i: int| #[trigger] final(claims).contains_key(i) <==> 0 <= i < *final(total) as int)
                &&& (forall |i: int| 0 <= i < *old(total) as int ==> final(claims)[i] == old(claims)[i])
                &&& (forall |i: int| 0 <= i < *final(total) as int ==> {
                    let c = #[trigger] final(claims)[i];
                    &&& c.registry() == core.spsc_registry_id()
                    &&& c.record().ticket == orig_published + i
                })
            },
            !(core.consumer_mode() is Spsc) ==> final(claims).dom().is_empty(),
            core.consumer_mode() is LiveMp ==> {
                let key = core.mp_live_shared().constant();
                &&& (forall |i: int| #[trigger] final(mp_receipts).contains_key(i) <==> 0 <= i < *final(total) as int)
                &&& (forall |i: int| 0 <= i < *old(total) as int ==> final(mp_receipts)[i] == old(mp_receipts)[i])
                &&& (forall |i: int| 0 <= i < *final(total) as int ==> {
                    let r = #[trigger] final(mp_receipts)[i];
                    &&& observations::pub_issued(r, key.pub_log)
                    &&& r.1@.0 == orig_published + i
                })
            },
            !(core.consumer_mode() is LiveMp) ==> final(mp_receipts).dom().is_empty(),
        opens_invariants any;
}

} // verus!

#[verus_verify]
impl<'a> HeadCommit<'a> {
    /// Commits the consumer's final head on normal exit and disarms the unwind-only destructor
    /// across SPSC, live multi-producer, and stationary bounded multi-producer protocols.
    ///
    /// # Safety
    ///
    /// The caller owns the sole consumer head and retired every slot strictly before `target`.
    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "ghost witnesses erase from native code"
    )]
    #[verus_spec(
        with Ghost(mode): Ghost<ConsumerMode>,
            Tracked(spsc_inv): Tracked<&SpscOptInv<S::Record, S::Vacancy, S::MarkerWord>>,
            Tracked(mp_inv): Tracked<&LiveOptInv<T, S>>,
            Tracked(bmp_inv): Tracked<&BoundedMpOptInv<T, S>>,
            Tracked(bmp_access): Tracked<Option<&BoundedMpAccess<T, S>>>,
            Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
            Tracked(rmeta): Tracked<&mut Option<GrowingReaderToken<S::Record, S::Vacancy, S::MarkerWord>>>,
            Tracked(mp_tok): Tracked<&mut Option<ConsumerHeadTok>>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(target): Ghost<int>
            -> head_read: Tracked<Option<HeadRead>>
        requires
            spsc_inv.namespace() != mp_inv.namespace(),
            spsc_inv.namespace() != bmp_inv.namespace(),
            mp_inv.namespace() != bmp_inv.namespace(),
            represents(self.head, 2 * target),
            match mode {
                ConsumerMode::Spsc => {
                    &&& spsc_inv.constant() matches Some(skey)
                    &&& mp_inv.constant().is_none()
                    &&& bmp_inv.constant().is_none()
                    &&& self.cell.loc() == skey.head()
                    &&& *old(reader) matches Some(r) && {
                        &&& r.id() == skey.reader()
                        &&& !r@.parked && !r@.taken && !r@.front_parked
                        &&& skey.is_bounded() ==> !r@.loaned()
                        &&& r@.published <= target <= r@.ticket - (if r@.claimed() { 1int } else { 0int })
                        &&& old(view)@.contains(r@.seen)
                    }
                    &&& !skey.is_bounded() ==> (
                        *old(rmeta) matches Some(rm) && rm.id() == skey->Growing_0.reader_meta
                    )
                }
                ConsumerMode::LiveMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& mp_inv.constant() matches Some(key)
                    &&& bmp_inv.constant().is_none()
                    &&& key.observer.is_none()
                    &&& self.cell.loc() == key.words.head()
                    &&& *old(mp_tok) matches Some(tok) && {
                        &&& tok.id() == key.consumer_id
                        &&& tok@.head_pos <= 2 * target <= 2 * tok@.gen_consumed
                        &&& old(view)@.contains(tok@.head_view)
                        &&& old(view)@.contains(tok@.gen_cover_view)
                        &&& forall |i: usize| i < key.slots
                            && #[trigger] tok@.gen_vacated.contains_key(i)
                            && 2 * tok@.gen_vacated[i].ticket < 2 * target
                            ==> old(view)@.contains(tok@.gen_vacated[i].seen)
                    }
                }
                ConsumerMode::BoundedMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& mp_inv.constant().is_none()
                    &&& bmp_access matches Some(acc)
                    &&& bmp_inv.constant() == Some(acc.key())
                    &&& self.cell.loc() == acc.key().head_loc
                    &&& *old(reader) matches Some(r) && {
                        &&& r.id() == acc.consumer_id()
                        &&& !r@.parked && !r@.loaned() && !r@.claimed()
                        &&& target == r@.ticket
                        &&& old(view)@.contains(r@.seen)
                    }
                }
            },
        ensures
            final(view)@.contains(old(view)@),
            match mode {
                ConsumerMode::Spsc => {
                    let skey = spsc_inv.constant().unwrap();
                    let or = old(reader).unwrap();
                    &&& *final(reader) matches Some(fr)
                    &&& *final(mp_tok) == *old(mp_tok)
                    &&& fr.id() == or.id()
                    &&& fr@ == (ReaderProgress { published: target, seen: final(view)@, ..or@ })
                    &&& (!skey.is_bounded() ==> {
                        let orm = old(rmeta).unwrap();
                        &&& *final(rmeta) matches Some(frm)
                        &&& frm.id() == orm.id()
                        &&& frm@.generation == orm@.generation
                        &&& frm@.life_key == orm@.life_key
                        &&& frm@.instance == orm@.instance
                        &&& frm@.entry_bound == orm@.entry_bound
                        &&& frm@.share_id == orm@.share_id
                        &&& frm@.marker_claim == orm@.marker_claim
                        &&& frm@.pending_handoff == orm@.pending_handoff
                        &&& frm@.taken_vacancy == orm@.taken_vacancy
                    })
                    &&& (skey.is_bounded() ==> *final(rmeta) == *old(rmeta))
                    &&& head_read@.is_none()
                }
                ConsumerMode::LiveMp => {
                    let key = mp_inv.constant().unwrap();
                    let ot = old(mp_tok).unwrap();
                    &&& *final(reader) == *old(reader)
                    &&& *final(rmeta) == *old(rmeta)
                    &&& *final(mp_tok) matches Some(ft)
                    &&& ft.id() == key.consumer_id
                    &&& head_read@ matches Some(hr) && {
                        &&& observations::issued(hr, key.head_reads)
                        &&& hr.1@.0.observation().word == self.cell.loc()
                        &&& hr.1@.0.observation().ticket == self.head
                        &&& hr.1@.0.observation().seen == final(view)@
                        &&& hr.1@.0.observation().seen.contains(hr.1@.0.observation().message)
                        &&& represents(hr.1@.0.observation().ticket, hr.1@.1)
                        &&& hr.1@.1 == 2 * target
                        &&& ft@ == (ConsumerHeadState {
                            head_tip: hr.1@.0.observation().stamp,
                            head_pos: 2 * target,
                            head_view: final(view)@,
                            ..ot@
                        })
                    }
                }
                ConsumerMode::BoundedMp => {
                    let or = old(reader).unwrap();
                    &&& *final(reader) matches Some(fr)
                    &&& *final(rmeta) == *old(rmeta)
                    &&& *final(mp_tok) == *old(mp_tok)
                    &&& head_read@.is_none()
                    &&& fr.id() == or.id()
                    &&& !fr@.parked
                    &&& fr@.at_published_head()
                    &&& fr@.ticket == or@.ticket
                    &&& fr@.published == or@.ticket
                    &&& fr@.seen == final(view)@
                }
            },
        opens_invariants [spsc_inv.namespace(), mp_inv.namespace(), bmp_inv.namespace()]
        no_unwind
    )]
    pub(in crate::queues::core) unsafe fn finish<T, S: SlotStorage<T>>(self) {
        proof_decl! {
            let tracked _boundary;
            let tracked hr_out;
            let ghost _write;
        }
        // SAFETY: Caller owns the sole consumer head and retired all slots before `target`.
        unsafe {
            proof_with! {
                Ghost(mode), Tracked(spsc_inv), Tracked(mp_inv), Tracked(bmp_inv),
                Tracked(bmp_access), Tracked(reader), Tracked(rmeta), Tracked(mp_tok),
                Tracked(view), Ghost(target), Ghost(None)
                => (Tracked(_boundary), Tracked(hr_out), Ghost(_write))
            }
            self.cell.sc_commit_head_unified::<T, S>(self.head);
        }
        forget_head_commit(self);
        proof_with! { |= Tracked(hr_out) }
        ()
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// The element count at rest within the counter range, or an estimate during concurrent changes.
    #[inline]
    #[verus_spec(size =>
        with Tracked(view): Tracked<&mut ViewSeen>
        requires
            self.has_consumer_protocol(),
        ensures
            final(view)@.contains(old(view)@),
            size < (1u64 << 63),
        opens_invariants any
        no_unwind
    )]
    pub(in crate::queues) fn size_long(&self) -> u64 {
        proof_decl! {
            self.expose_consumer_mode();
            let ghost mode = self.consumer_mode();
            let tracked (spsc_inv, mp_inv, bmp_inv, _, _, _) = self.borrow_unified_invs();
            let tracked bmp_access = if mode is BoundedMp {
                Some(self.borrow_bounded_mp_protocol())
            } else {
                None
            };
            let ghost before_tail;
        }
        // Head first, so a later tail sample includes prior reservations.
        let head = {
            proof_with! {
                Ghost(mode), Tracked(spsc_inv), Tracked(mp_inv), Tracked(bmp_inv),
                Tracked(bmp_access), Tracked(&mut *view)
            }
            self.head_word().acquire_head_unified::<T, S>()
        };
        proof! { before_tail = view@; }
        let tail = {
            proof_with! {
                Ghost(mode), Tracked(spsc_inv), Tracked(mp_inv), Tracked(bmp_inv),
                Tracked(bmp_access), Tracked(&mut *view)
            }
            self.tail_word().acquire_tail_unified::<T, S>()
        };
        proof! { ThreadView::contains_trans(view@, before_tail, old(view)@); }
        let distance = tail.wrapping_sub(head);
        if distance >= 0 {
            let out = (distance as u64) >> SHIFT;
            proof! {
                assert(SHIFT == 1) by (compute);
                assert(out < (1u64 << 63)) by (bit_vector)
                    requires out == (distance as u64) >> 1u32;
            }
            return out;
        }

        // A single producer can publish one window before it advances tail. A consumer that
        // already took those slots can observe a small negative distance.
        let config = crate::atomics::padding::padded_get(&self.config);
        let bounded = config.is_bounded();
        let window = config.window();
        proof! {
            assert(window > 0 && window <= i64::MAX);
        }
        if bounded || distance >= -window {
            proof! { assert(0u64 < (1u64 << 63)) by (compute); }
            return 0;
        }
        let out = (distance as u64) >> SHIFT;
        proof! {
            assert(SHIFT == 1) by (compute);
            assert(out < (1u64 << 63)) by (bit_vector)
                requires out == (distance as u64) >> 1u32;
        }
        out
    }

    /// Removes and returns the first item if its slot is published.
    ///
    /// # Safety
    ///
    /// At most one thread may call the `sc_*` methods at a time, and the references they return must
    /// not be used after the next `sc_*` call.
    #[inline]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(result =>
        with Tracked(active): Tracked<&mut UnifiedActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (
                Tracked<Option<SpscClaimed<S>>>,
                Tracked<Option<EmptyObservation>>,
                Tracked<Option<PubReceipt<T>>>,
                Tracked<Option<(HeadRead, StartBound)>>,
            )
        requires
            unified_consumer_active(self, *old(active), *old(reader), old(view)@, false),
            self.consumer_mode() is Spsc ==>
                old(reader).unwrap()@.published == spsc_front_ticket(old(reader).unwrap()),
            self.consumer_mode() is LiveMp ==>
                old(active).mp.unwrap().cursor.head_tok@.head_pos
                    == 2 * old(active).mp.unwrap().cursor.head_tok@.gen_consumed,
            self.consumer_mode() is BoundedMp ==> old(reader).unwrap()@.at_published_head(),
        ensures
            final(view)@.contains(old(view)@),
            unified_consumer_active(self, *final(active), *final(reader), final(view)@, false),
            !unified_held_some(self, *final(active)),
            !unified_front_ready(self, *final(active), *final(reader)),
            unified_front_ready(self, *old(active), *old(reader)) ==> result.is_some(),
            (self.consumer_mode() is Spsc) ==> (result.is_some() == out.0@.is_some()),
            !(self.consumer_mode() is Spsc) ==> out.0@.is_none(),
            (self.consumer_mode() is Spsc) ==> (result.is_none() == out.1@.is_some()),
            !(self.consumer_mode() is Spsc) ==> out.1@.is_none(),
            (self.consumer_mode() is LiveMp) ==> (result.is_some() == out.2@.is_some()),
            !(self.consumer_mode() is LiveMp) ==> out.2@.is_none(),
            (self.consumer_mode() is LiveMp) ==> (result.is_some() == out.3@.is_some()),
            !(self.consumer_mode() is LiveMp) ==> out.3@.is_none(),
            self.consumer_mode() is Spsc ==> {
                let orig_pub = old(reader).unwrap()@.published;
                let fr = final(reader).unwrap();
                &&& !fr@.claimed()
                &&& !fr@.republished
                &&& fr@.published == spsc_front_ticket(fr)
                &&& match result {
                    Some(v) => {
                        &&& fr@.published == orig_pub + 1
                        &&& out.0@ matches Some(c)
                        &&& c.registry() == self.spsc_registry_id()
                        &&& c.record().ticket == orig_pub
                        &&& S::item(c.record().payload) == v
                    }
                    None => {
                        &&& fr@.published == orig_pub
                        &&& out.1@ matches Some(e)
                            && e.registry() == self.spsc_registry_id()
                            && e.ticket() == orig_pub
                            && e.observed_from().contains(old(view)@)
                            && final(view)@.contains(e.observed_from())
                    }
                }
            },
            self.consumer_mode() is LiveMp ==> {
                let key = self.mp_live_shared().constant();
                let orig_pos = old(active).mp.unwrap().cursor.head_tok@.gen_consumed;
                let fc = final(active).mp.unwrap().cursor;
                &&& *final(reader) == *old(reader)
                &&& match result {
                    Some(v) => {
                        &&& fc.head_tok@.gen_consumed == orig_pos + 1
                        &&& fc.head_tok@.head_pos == 2 * (orig_pos + 1)
                        &&& out.2@ matches Some(rcpt)
                            && observations::pub_issued(rcpt, key.pub_log)
                            && rcpt.1@.0 == orig_pos
                            && rcpt.1@.3 == v
                        &&& out.3@ matches Some((hr, hb))
                            && observations::issued(hr, key.head_reads)
                            && hr.1@.0.observation().word == key.words.head()
                            && hr.1@.0.observation().seen == final(view)@
                            && hr.1@.0.observation().seen.contains(key.base)
                            && hr.1@.0.observation().seen.contains(hr.1@.0.observation().message)
                            && represents(hr.1@.0.observation().ticket, hr.1@.1)
                            && hr.1@.1 == 2 * (orig_pos + 1)
                            && observations::start_bound_issued(hb, key.head_bounds)
                            && hb.1@.0 == old(view)@
                            && hb.1@.2 == 2 * orig_pos
                    }
                    None => {
                        &&& fc.head_tok@.gen_consumed == orig_pos
                        &&& fc.head_tok@.head_pos == 2 * orig_pos
                    }
                }
            },
            self.consumer_mode() is BoundedMp ==> {
                let fr = final(reader).unwrap();
                &&& fr@.at_published_head()
                &&& match result {
                    Some(_) => fr@.published == old(reader).unwrap()@.published + 1,
                    None => fr@.published == old(reader).unwrap()@.published,
                }
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sc_poll(&self) -> Option<T> {
        proof_decl! {
            self.expose_consumer_mode();
            let ghost mode = self.consumer_mode();
            let tracked (spsc_inv, mp_inv, bmp_inv, _, spsc_shared_opt, spsc_reg_opt) = self.borrow_unified_invs();
            let tracked bmp_access = if mode is BoundedMp {
                Some(self.borrow_bounded_mp_protocol())
            } else {
                None
            };
            let ghost orig_view = view@;
            let ghost orig_pub = unified_front_ticket(self, *active, *reader);
            let tracked mut head_cursor;
            let ghost _head_sample;
            let tracked head_bound;
        }
        let head = {
            proof_decl! {
                let tracked reader_ref = match &*reader {
                    Some(r) => Some(r),
                    None => None,
                };
                let tracked mp_tok_ref = if mode is LiveMp {
                    Some(&active.mp.tracked_borrow().cursor.head_tok)
                } else {
                    None
                };
            }
            proof_with! {
                Ghost(mode), Tracked(spsc_inv), Tracked(mp_inv), Tracked(bmp_inv),
                Tracked(bmp_access), Tracked(reader_ref), Tracked(mp_tok_ref),
                Tracked(&mut *view), Ghost(1u64)
                => (Tracked(head_cursor), Ghost(_head_sample), Tracked(head_bound))
            }
            self.head_word().sc_load_head_unified::<T, S>()
        };
        proof_decl! {
            let ghost after_load = view@;
            unified_consumer_active_later(self, *active, *reader, orig_view, after_load, false);
            if mode is BoundedMp {
                ThreadView::contains_trans(after_load, orig_view, reader.unwrap()@.seen);
                ThreadView::contains_trans(
                    after_load, reader.unwrap()@.seen, bmp_access.unwrap().allocation_view(),
                );
            }
            let tracked sel_empty;
        }
        let slot_chunk = unsafe {
            proof_with! {
                Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view), Ghost(false)
                => Tracked(sel_empty)
            }
            self.sc_slot_select(head)
        };
        proof_decl! {
            let tracked mut out_claim: Option<SpscClaimed<S>> = None;
            let tracked mut out_empty: Option<EmptyObservation> = None;
            let tracked mut out_mp_rcpt: Option<PubReceipt<T>> = None;
            let tracked mut out_mp_head: Option<(HeadRead, StartBound)> = None;
        }
        let result = if let Some((chunk_ptr, idx)) = slot_chunk {
            proof_decl! {
                let ghost after_sel = view@;
                ThreadView::contains_trans(after_sel, after_load, orig_view);
                let ghost cur_slots = unified_active_slots(self, *active);
                let tracked mut spsc_cursor_rest = None;
                let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
                let tracked mut inst_opt: Option<SpscTicketInstance> = None;
                let tracked mut spsc_held_in: Option<SpscHeldFront<T, S>> = None;
                let tracked mut mp_cursor_opt: Option<MpConsumerCursor<T, S>> = None;
                let tracked mut mp_share_holder: Option<ConsumerShare<T, S>> = None;
                let tracked mut mp_held_in: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
                let tracked mut bmp_held_in: Option<UnifiedBmpHeld<T, S, Chunk<T, S>>> = None;
                let ghost mut mp_cursor_before_take: Option<MpConsumerCursor<T, S>> = None;
                let ghost mut mp_held_before_take: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;

                match mode {
                    ConsumerMode::Spsc => {
                        let tracked reg = spsc_reg_opt.tracked_unwrap();
                        let tracked mut sa = active.spsc.tracked_take();
                        let tracked held = sa.held.tracked_take();
                        S::spsc_parked_front_claim_facts(
                            cur_slots, reg.id(), reader.unwrap()@.claim.unwrap(), after_sel, held.front,
                        );
                        spsc_held_in = Some(held);
                        if !self.configuration().bounded_mode() {
                            let tracked ConsumerCursor {
                                head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                            } = sa.cursor.tracked_take();
                            ThreadView::contains_trans(after_sel, c_seen, share.resource().initialized_at());
                            rmeta_opt = Some(rmeta);
                            inst_opt = Some(instance.clone());
                            spsc_cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
                        }
                    }
                    ConsumerMode::LiveMp => {
                        let tracked MpActiveFront { mut cursor, held } = active.mp.tracked_take();
                        let tracked sh = cursor.share.tracked_take();
                        mp_cursor_before_take = Some(cursor);
                        mp_held_before_take = held;
                        mp_share_holder = Some(sh);
                        mp_cursor_opt = Some(cursor);
                        mp_held_in = held;
                    }
                    ConsumerMode::BoundedMp => {
                        bmp_held_in = Some(active.bmp_held.tracked_take());
                    }
                }
            }
            // SAFETY: `chunk_ptr` and `idx` are the live head slot selected by `sc_slot_select`.
            let (item, _take_out) = {
                proof_decl! {
                    let tracked spsc_share_ref: Option<&Frac<ChunkLease<T, S>>> =
                        if mode is Spsc && !self.configuration().bounded_mode() {
                            Some(&spsc_cursor_rest.tracked_borrow().1)
                        } else {
                            None
                        };
                    let tracked mp_share_ref: Option<&ConsumerShare<T, S>> =
                        if mode is LiveMp && !self.configuration().bounded_mode() {
                            Some(mp_share_holder.tracked_borrow())
                        } else {
                            None
                        };
                }
                let slot = unsafe {
                    proof_with! { Tracked(spsc_share_ref), Tracked(mp_share_ref), Tracked(&*view) }
                    self.borrow_unified_slot(chunk_ptr, idx)
                };
                // SAFETY: The sole consumer owns the claimed front slot.
                verus_exec_expr! { unsafe {
                    slot.take_poll_unified::<Chunk<T, S>>(
                        Ghost(mode),
                        Tracked(spsc_inv),
                        Tracked(mp_inv),
                        Tracked(bmp_inv),
                        Tracked(spsc_shared_opt),
                        Tracked(spsc_reg_opt),
                        Tracked(bmp_access),
                        Tracked(&mut *reader),
                        Tracked(&mut rmeta_opt),
                        Tracked(inst_opt),
                        Tracked(spsc_held_in),
                        Tracked(&mut mp_cursor_opt),
                        Tracked(mp_held_in),
                        Tracked(bmp_held_in),
                        Tracked(&mut *view),
                        Ghost(cur_slots),
                    )
                } }
            };
            let next_head = {
                proof_with! { Tracked(&mut head_cursor) }
                QueueWord::sc_advance::<false>(head)
            };
            proof_decl! {
                let ghost after_take = view@;
                let tracked mut mp_tok_opt: Option<ConsumerHeadTok> = None;
                let tracked mut mp_cursor_rest = None;
                let ghost mut mp_cursor_after_take: Option<MpConsumerCursor<T, S>> = None;
                if mode is LiveMp {
                    let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                    let tracked sh = mp_share_holder.tracked_unwrap();
                    cur.share = Some(sh);
                    mp_cursor_restore_active_after_consume(
                        self, mp_cursor_before_take.unwrap(), mp_held_before_take, cur, sh, after_sel, after_take,
                    );
                    mp_cursor_after_take = Some(cur);
                    let tracked MpConsumerCursor {
                        head_tok, share, reader: mp_rd, entry, give, head_chunk, gen_receipt,
                    } = cur;
                    mp_tok_opt = Some(head_tok);
                    mp_cursor_rest = Some((share, mp_rd, entry, give, head_chunk, gen_receipt));
                }
                let tracked _boundary;
                let tracked head_read_opt;
                let ghost head_write;
            }
            // SAFETY: Every slot strictly before `orig_pub + 1` is retired.
            unsafe {
                proof_with! {
                    Ghost(mode), Tracked(spsc_inv), Tracked(mp_inv), Tracked(bmp_inv),
                    Tracked(bmp_access), Tracked(&mut *reader), Tracked(&mut rmeta_opt),
                    Tracked(&mut mp_tok_opt), Tracked(&mut *view), Ghost(orig_pub + 1), Ghost(None)
                    => (Tracked(_boundary), Tracked(head_read_opt), Ghost(head_write))
                }
                self.head_word().sc_commit_head_unified::<T, S>(next_head);
            }
            proof! {
                ThreadView::contains_trans(view@, after_take, after_sel);
                ThreadView::contains_trans(view@, after_sel, orig_view);
                let tracked take_out = _take_out.get();
                match mode {
                    ConsumerMode::Spsc => {
                        let tracked cursor_out = if !self.configuration().bounded_mode() {
                            let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                                spsc_cursor_rest.tracked_unwrap();
                            let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                            let tracked next_c = ConsumerCursor {
                                head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                            };
                            let tracked proto = self.borrow_growing_protocol();
                            next_c.valid_later(proto.consumer_park.constant(), after_sel, view@);
                            Some(next_c)
                        } else {
                            ThreadView::contains_trans(view@, after_sel, self.initial_allocation_view().unwrap());
                            None
                        };
                        active.spsc = Some(SpscActiveFront { cursor: cursor_out, held: None });
                        out_claim = take_out.spsc;
                    }
                    ConsumerMode::LiveMp => {
                        let tracked (share, mp_rd, entry, give, head_chunk, gen_receipt) =
                            mp_cursor_rest.tracked_unwrap();
                        let tracked new_cur = MpConsumerCursor {
                            head_tok: mp_tok_opt.tracked_unwrap(),
                            share, reader: mp_rd, entry, give, head_chunk, gen_receipt,
                        };
                        mp_cursor_after_head_commit(
                            self, mp_cursor_after_take.unwrap(), new_cur, None,
                            after_take, view@, head_write.timestamp, orig_pub + 1,
                        );
                        ThreadView::contains_trans(view@, orig_view, self.mp_live_shared().constant().base);
                        active.mp = Some(MpActiveFront { cursor: new_cur, held: None });
                        out_mp_rcpt = take_out.mp;
                        out_mp_head = Some((head_read_opt.tracked_unwrap(), head_bound.tracked_unwrap()));
                    }
                    ConsumerMode::BoundedMp => {
                        active.bmp_held = None;
                    }
                }
            }
            Some(item)
        } else {
            proof! {
                ThreadView::contains_trans(view@, after_load, orig_view);
                if mode is Spsc {
                    let tracked e = sel_empty.tracked_unwrap();
                    ThreadView::contains_trans(e.observed_from(), after_load, orig_view);
                    out_empty = Some(e);
                }
            }
            None
        };
        proof_with! { |= (Tracked(out_claim), Tracked(out_empty), Tracked(out_mp_rcpt), Tracked(out_mp_head)) }
        result
    }

    /// Selects the published front chunk and slot index for `peek` without binding `active` or
    /// `view` to `'a`, allowing `Consumer::peek` to finalize handle custody before borrowing `&'a T`.
    ///
    /// # Safety
    ///
    /// As for [`sc_poll`](Self::sc_poll).
    #[inline(always)]
    #[verus_spec(selected =>
        with Tracked(active): Tracked<&mut UnifiedActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> empty: Tracked<Option<EmptyObservation>>
        requires
            unified_consumer_active(self, *old(active), *old(reader), old(view)@, false),
            self.consumer_mode() is Spsc ==>
                old(reader).unwrap()@.published == spsc_front_ticket(old(reader).unwrap()),
            self.consumer_mode() is LiveMp ==>
                old(active).mp.unwrap().cursor.head_tok@.head_pos
                    == 2 * old(active).mp.unwrap().cursor.head_tok@.gen_consumed,
            self.consumer_mode() is BoundedMp ==> old(reader).unwrap()@.at_published_head(),
        ensures
            final(view)@.contains(old(view)@),
            unified_consumer_active(
                self, *final(active), *final(reader), final(view)@,
                selected.is_some() && S::spsc_needs_word_loan(),
            ),
            unified_front_ticket(self, *final(active), *final(reader))
                == unified_front_ticket(self, *old(active), *old(reader)),
            unified_front_ready(self, *old(active), *old(reader)) ==> selected.is_some(),
            selected.is_some() == unified_held_some(self, *final(active)),
            (self.consumer_mode() is Spsc) ==> (selected.is_none() == empty@.is_some()),
            !(self.consumer_mode() is Spsc) ==> empty@.is_none(),
            self.consumer_mode() is Spsc ==> {
                let orig_pub = old(reader).unwrap()@.published;
                let fr = final(reader).unwrap();
                &&& fr@.published == orig_pub
                &&& fr@.published == spsc_front_ticket(fr)
                &&& !fr@.republished
                &&& match selected {
                    Some((chunk_ptr, idx)) => {
                        let hf = final(active).spsc.unwrap().held.unwrap();
                        &&& chunk_ptr == unified_active_chunk_ptr(self, *final(active))
                        &&& (idx as int) < self.ring_layout().slots()
                        &&& idx == hf.front.index
                        &&& hf.front.claim.registry() == self.spsc_registry_id()
                        &&& hf.front.claim.record().ticket == orig_pub
                    }
                    None => {
                        &&& !fr@.claimed()
                        &&& empty@ matches Some(e)
                            && e.registry() == self.spsc_registry_id()
                            && e.ticket() == orig_pub
                            && e.observed_from().contains(old(view)@)
                            && final(view)@.contains(e.observed_from())
                    }
                }
            },
            self.consumer_mode() is LiveMp ==> {
                let key = self.mp_live_shared().constant();
                let orig_pos = old(active).mp.unwrap().cursor.head_tok@.gen_consumed;
                let fc = final(active).mp.unwrap().cursor;
                &&& *final(reader) == *old(reader)
                &&& fc.head_tok@.gen_consumed == orig_pos
                &&& fc.head_tok@.head_pos == 2 * orig_pos
                &&& match selected {
                    Some((chunk_ptr, idx)) => {
                        let h = final(active).mp.unwrap().held.unwrap();
                        &&& chunk_ptr == unified_active_chunk_ptr(self, *final(active))
                        &&& (idx as int) < self.ring_layout().slots()
                        &&& idx == h.meta.index
                        &&& h.meta.pos == orig_pos
                        &&& observations::pub_issued(h.meta.receipt, key.pub_log)
                        &&& h.meta.receipt.1@.0 == orig_pos
                        &&& h.meta.receipt.1@.3 == h.meta.item
                        &&& (old(active).mp.unwrap().held matches Some(prev) ==>
                            h.meta.item == prev.meta.item && h.meta.receipt == prev.meta.receipt)
                    }
                    None => true,
                }
            },
            self.consumer_mode() is BoundedMp ==> {
                let fr = final(reader).unwrap();
                &&& fr@.published == old(reader).unwrap()@.published
                &&& fr@.ticket == old(reader).unwrap()@.ticket
                &&& match selected {
                    Some((chunk_ptr, idx)) => {
                        let bh = final(active).bmp_held.unwrap();
                        &&& chunk_ptr == unified_active_chunk_ptr(self, *final(active))
                        &&& (idx as int) < self.ring_layout().slots()
                        &&& idx == bh.meta.index
                        &&& self.initial_allocation_view() matches Some(a) && final(view)@.contains(a)
                    }
                    None => fr@.at_published_head(),
                }
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sc_peek_select(
        &self,
    ) -> Option<(*mut crate::queues::chunk::Chunk<T, S>, usize)> {
        proof_decl! {
            self.expose_consumer_mode();
            let ghost mode = self.consumer_mode();
            let tracked (spsc_inv, mp_inv, bmp_inv, _, _, _) = self.borrow_unified_invs();
            let tracked bmp_access = if mode is BoundedMp {
                Some(self.borrow_bounded_mp_protocol())
            } else {
                None
            };
            let ghost orig_view = view@;
            let tracked mut _head_cursor;
            let ghost _head_sample;
            let tracked _head_bound;
        }
        let head = {
            proof_decl! {
                let tracked reader_ref = match &*reader {
                    Some(r) => Some(r),
                    None => None,
                };
                let tracked mp_tok_ref = if mode is LiveMp {
                    Some(&active.mp.tracked_borrow().cursor.head_tok)
                } else {
                    None
                };
            }
            proof_with! {
                Ghost(mode), Tracked(spsc_inv), Tracked(mp_inv), Tracked(bmp_inv),
                Tracked(bmp_access), Tracked(reader_ref), Tracked(mp_tok_ref),
                Tracked(&mut *view), Ghost(1u64)
                => (Tracked(_head_cursor), Ghost(_head_sample), Tracked(_head_bound))
            }
            self.head_word().sc_load_head_unified::<T, S>()
        };
        proof_decl! {
            let ghost after_load = view@;
            unified_consumer_active_later(self, *active, *reader, orig_view, after_load, false);
            if mode is BoundedMp {
                ThreadView::contains_trans(after_load, orig_view, reader.unwrap()@.seen);
                ThreadView::contains_trans(
                    after_load, reader.unwrap()@.seen, bmp_access.unwrap().allocation_view(),
                );
            }
            let tracked sel_empty;
        }
        let slot_chunk = unsafe {
            proof_with! {
                Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view), Ghost(true)
                => Tracked(sel_empty)
            }
            self.sc_slot_select(head)
        };
        proof_decl! {
            let tracked mut out_empty: Option<EmptyObservation> = None;
        }
        let result = if let Some((chunk_ptr, idx)) = slot_chunk {
            proof! {
                ThreadView::contains_trans(view@, after_load, orig_view);
                if mode is Spsc {
                    let tracked (_, registry) = self.borrow_spsc_invariant();
                    let ghost cur_slots = unified_active_slots(self, *active);
                    S::spsc_parked_front_claim_facts(
                        cur_slots, registry.id(), reader.unwrap()@.claim.unwrap(), view@,
                        active.spsc.unwrap().held.unwrap().front,
                    );
                } else if mode is BoundedMp {
                    ThreadView::contains_trans(
                        view@, after_load, self.initial_allocation_view().unwrap(),
                    );
                }
            }
            Some((chunk_ptr, idx))
        } else {
            proof! {
                ThreadView::contains_trans(view@, after_load, orig_view);
                if mode is Spsc {
                    let tracked e = sel_empty.tracked_unwrap();
                    ThreadView::contains_trans(e.observed_from(), after_load, orig_view);
                    out_empty = Some(e);
                }
            }
            None
        };
        proof_with! { |= Tracked(out_empty) }
        result
    }

    /// Borrows the first item if its slot is published.
    ///
    /// # Safety
    ///
    /// As for [`sc_poll`](Self::sc_poll).
    #[inline]
    #[allow(
        clippy::needless_lifetimes,
        reason = "the checked proof arguments share the borrow lifetime"
    )]
    #[verus_spec(result =>
        with Tracked(active): Tracked<&'a mut UnifiedActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
            Tracked(view): Tracked<&'a mut ViewSeen>
            -> out: (Tracked<Option<&'a SpscClaimed<S>>>, Tracked<Option<EmptyObservation>>)
        requires
            unified_consumer_active(self, *old(active), *old(reader), old(view)@, false),
            self.consumer_mode() is Spsc ==>
                old(reader).unwrap()@.published == spsc_front_ticket(old(reader).unwrap()),
            self.consumer_mode() is LiveMp ==>
                old(active).mp.unwrap().cursor.head_tok@.head_pos
                    == 2 * old(active).mp.unwrap().cursor.head_tok@.gen_consumed,
            self.consumer_mode() is BoundedMp ==> old(reader).unwrap()@.at_published_head(),
        ensures
            final(view)@.contains(old(view)@),
            unified_consumer_active(
                self, *final(active), *final(reader), final(view)@,
                result.is_some() && S::spsc_needs_word_loan(),
            ),
            unified_front_ticket(self, *final(active), *final(reader))
                == unified_front_ticket(self, *old(active), *old(reader)),
            unified_front_ready(self, *old(active), *old(reader)) ==> result.is_some(),
            result.is_some() == unified_held_some(self, *final(active)),
            (self.consumer_mode() is Spsc) ==> (result.is_some() == out.0@.is_some()),
            !(self.consumer_mode() is Spsc) ==> out.0@.is_none(),
            (self.consumer_mode() is Spsc) ==> (result.is_none() == out.1@.is_some()),
            !(self.consumer_mode() is Spsc) ==> out.1@.is_none(),
            self.consumer_mode() is Spsc ==> {
                let orig_pub = old(reader).unwrap()@.published;
                let fr = final(reader).unwrap();
                &&& fr@.published == orig_pub
                &&& fr@.published == spsc_front_ticket(fr)
                &&& !fr@.republished
                &&& match result {
                    Some(r) => {
                        let hf = final(active).spsc.unwrap().held.unwrap();
                        &&& out.0@ matches Some(c)
                        &&& *c == hf.front.claim
                        &&& c.registry() == self.spsc_registry_id()
                        &&& c.record().ticket == orig_pub
                        &&& *r == S::item(c.record().payload)
                        &&& *r == S::spsc_readable_item(hf.front.readable)
                    }
                    None => {
                        &&& !fr@.claimed()
                        &&& out.1@ matches Some(e)
                            && e.registry() == self.spsc_registry_id()
                            && e.ticket() == orig_pub
                            && e.observed_from().contains(old(view)@)
                            && final(view)@.contains(e.observed_from())
                    }
                }
            },
            self.consumer_mode() is LiveMp ==> {
                let key = self.mp_live_shared().constant();
                let orig_pos = old(active).mp.unwrap().cursor.head_tok@.gen_consumed;
                let fc = final(active).mp.unwrap().cursor;
                &&& *final(reader) == *old(reader)
                &&& fc.head_tok@.gen_consumed == orig_pos
                &&& fc.head_tok@.head_pos == 2 * orig_pos
                &&& match result {
                    Some(r) => {
                        let h = final(active).mp.unwrap().held.unwrap();
                        &&& *r == h.meta.item
                        &&& h.meta.pos == orig_pos
                        &&& observations::pub_issued(h.meta.receipt, key.pub_log)
                        &&& h.meta.receipt.1@.0 == orig_pos
                        &&& h.meta.receipt.1@.3 == h.meta.item
                        &&& (old(active).mp.unwrap().held matches Some(prev) ==>
                            h.meta.item == prev.meta.item && h.meta.receipt == prev.meta.receipt)
                    }
                    None => true,
                }
            },
            self.consumer_mode() is BoundedMp ==> {
                let fr = final(reader).unwrap();
                &&& fr@.published == old(reader).unwrap()@.published
                &&& fr@.ticket == old(reader).unwrap()@.ticket
                &&& match result {
                    Some(r) => *r == final(active).bmp_held.unwrap().meta.occ.value,
                    None => fr@.at_published_head(),
                }
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sc_peek<'a>(&'a self) -> Option<&'a T> {
        proof_decl! {
            self.expose_consumer_mode();
            let ghost mode = self.consumer_mode();
            let tracked sel_empty;
        }
        let selected = unsafe {
            proof_with! { Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view) => Tracked(sel_empty) }
            self.sc_peek_select()
        };
        proof_decl! {
            let tracked mut out_claim: Option<&'a SpscClaimed<S>> = None;
        }
        let result = if let Some((chunk_ptr, idx)) = selected {
            proof_decl! {
                let ghost cur_slots = unified_active_slots(self, *active);
                let tracked active_ref: &'a UnifiedActiveFront<T, S> = &*active;
                let tracked view_ref: &'a ViewSeen = &*view;
                let tracked spsc_share_ref: Option<&'a Frac<ChunkLease<T, S>>> =
                    if mode is Spsc && !self.configuration().bounded_mode() {
                        let tracked c = active_ref.spsc.tracked_borrow().cursor.tracked_borrow();
                        ThreadView::contains_trans(view_ref@, c.seen, c.share.resource().initialized_at());
                        Some(&c.share)
                    } else {
                        None
                    };
                let tracked mp_share_ref: Option<&'a ConsumerShare<T, S>> =
                    if mode is LiveMp && !self.configuration().bounded_mode() {
                        Some(active_ref.mp.tracked_borrow().cursor.share.tracked_borrow())
                    } else {
                        None
                    };
            }
            // SAFETY: `chunk_ptr` is the live current head chunk matched by active custody.
            let slot = unsafe {
                proof_with! { Tracked(spsc_share_ref), Tracked(mp_share_ref), Tracked(view_ref) }
                self.borrow_unified_slot(chunk_ptr, idx)
            };
            proof_decl! {
                let tracked (readable_ref, word_loan_ref): (
                    &'a S::FrontReadable,
                    Option<&'a AtomicPointsTo<S::MarkerWord>>,
                ) = match mode {
                    ConsumerMode::Spsc => {
                        let tracked (_, registry) = self.borrow_spsc_invariant();
                        let tracked hf = active_ref.spsc.tracked_borrow().held.tracked_borrow();
                        out_claim = Some(&hf.front.claim);
                        S::spsc_parked_front_claim_facts(
                            cur_slots, registry.id(), reader.unwrap()@.claim.unwrap(), view_ref@, hf.front,
                        );
                        let tracked wl: Option<&'a AtomicPointsTo<S::MarkerWord>> = match &hf.word_loan {
                            Some(w) => if w.bounded.is_some() {
                                Some(w.bounded.tracked_borrow().borrow_point())
                            } else {
                                Some(w.growing.tracked_borrow())
                            },
                            None => None,
                        };
                        S::front_readable_matches_implies_valid(
                            slot, hf.front.readable, hf.front.point, hf.front.message,
                            S::item(hf.front.claim.record().payload),
                            match wl { Some(pt) => Some(*pt), None => None },
                            view_ref@,
                        );
                        (&hf.front.readable, wl)
                    }
                    ConsumerMode::LiveMp => {
                        let tracked h = active_ref.mp.tracked_borrow().held.tracked_borrow();
                        h.meta.point.get_timestamp_monotonic(view_ref@, h.meta.seen);
                        ThreadView::contains_trans(view_ref@, h.meta.seen, h.meta.msg.message);
                        let tracked wl: Option<&'a AtomicPointsTo<S::MarkerWord>> = match &h.word_loan {
                            Some(pt) => Some(pt),
                            None => None,
                        };
                        S::front_readable_matches_implies_valid(
                            slot, h.readable, h.meta.point, h.meta.msg, h.meta.item,
                            match wl { Some(pt) => Some(*pt), None => None },
                            view_ref@,
                        );
                        (&h.readable, wl)
                    }
                    ConsumerMode::BoundedMp => {
                        let tracked bh = active_ref.bmp_held.tracked_borrow();
                        S::front_readable_matches_implies_valid(
                            slot, bh.readable, bh.meta.point, bh.meta.msg, bh.meta.occ.value,
                            None, view_ref@,
                        );
                        (&bh.readable, None)
                    }
                };
            }
            // SAFETY: `readable_ref`, `word_loan_ref`, and `view_ref` stay live for `'a`.
            let item = verus_exec_expr! { unsafe {
                slot.peek_front_readable(
                    Tracked(readable_ref), Tracked(word_loan_ref), Tracked(view_ref),
                )
            } };
            Some(item)
        } else {
            None
        };
        proof_with! { |= (Tracked(out_claim), Tracked(sel_empty)) }
        result
    }

    /// Hands up to `limit` elements to `consume`, stopping at an unavailable slot or before the
    /// first item `stop` accepts.
    ///
    /// The head is published at chunk boundaries and on return or unwind. If the consume callback
    /// panics, the element it was given is consumed and the rest stay queued.
    ///
    /// # Safety
    ///
    /// As for [`sc_poll`](Self::sc_poll).
    #[inline]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(total =>
        with Tracked(active): Tracked<&mut UnifiedActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (
                Tracked<Map<int, SpscClaimed<S>>>,
                Ghost<SpscDrainTrace<T, F, G>>,
                Tracked<Option<EmptyObservation>>,
                Tracked<Map<int, PubReceipt<T>>>,
                Tracked<Option<(HeadRead, StartBound)>>,
            )
        requires
            unified_consumer_active(self, *old(active), *old(reader), old(view)@, false),
            self.consumer_mode() is Spsc ==>
                old(reader).unwrap()@.published == spsc_front_ticket(old(reader).unwrap()),
            self.consumer_mode() is LiveMp ==>
                old(active).mp.unwrap().cursor.head_tok@.head_pos
                    == 2 * old(active).mp.unwrap().cursor.head_tok@.gen_consumed,
            self.consumer_mode() is BoundedMp ==> old(reader).unwrap()@.at_published_head(),
            limit == 0 || (forall |x: T| #[trigger] call_requires(*old(consume), (x,))),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(*old(stop), (x,))),
        ensures
            final(view)@.contains(old(view)@),
            unified_consumer_active(self, *final(active), *final(reader), final(view)@, false),
            total <= limit,
            unified_front_ticket(self, *final(active), *final(reader))
                == unified_front_ticket(self, *old(active), *old(reader)) + total as int,
            limit == 0 || (forall |x: T| #[trigger] call_requires(*final(consume), (x,))),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(*final(stop), (x,))),
            *final(consume) == *old(consume),
            *final(stop) == *old(stop),
            self.consumer_mode() is Spsc ==> {
                let orig_pub = old(reader).unwrap()@.published;
                let fr = final(reader).unwrap();
                &&& fr@.published == orig_pub + total as int
                &&& fr@.published == spsc_front_ticket(fr)
                &&& (forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < total as int)
                &&& (forall |i: int| 0 <= i < total as int ==> {
                    let c = #[trigger] out.0@[i];
                    &&& c.registry() == self.spsc_registry_id()
                    &&& c.record().ticket == orig_pub + i
                })
            },
            !(self.consumer_mode() is Spsc) ==> out.0@.dom().is_empty(),
            self.consumer_mode() is LiveMp ==> {
                let key = self.mp_live_shared().constant();
                let orig_pos = old(active).mp.unwrap().cursor.head_tok@.gen_consumed;
                let fc = final(active).mp.unwrap().cursor;
                &&& *final(reader) == *old(reader)
                &&& fc.head_tok@.gen_consumed == orig_pos + total as int
                &&& fc.head_tok@.head_pos == 2 * (orig_pos + total as int)
                &&& (forall |i: int| #[trigger] out.3@.contains_key(i) <==> 0 <= i < total as int)
                &&& (forall |i: int| 0 <= i < total as int ==> {
                    let r = #[trigger] out.3@[i];
                    &&& observations::pub_issued(r, key.pub_log)
                    &&& r.1@.0 == orig_pos + i
                })
                &&& out.4@ matches Some((hr, hb))
                    && observations::issued(hr, key.head_reads)
                    && hr.1@.0.observation().word == key.words.head()
                    && hr.1@.0.observation().seen == final(view)@
                    && hr.1@.0.observation().seen.contains(key.base)
                    && hr.1@.0.observation().seen.contains(hr.1@.0.observation().message)
                    && represents(hr.1@.0.observation().ticket, hr.1@.1)
                    && hr.1@.1 == 2 * (orig_pos + total as int)
                    && observations::start_bound_issued(hb, key.head_bounds)
                    && hb.1@.0 == old(view)@
                    && hb.1@.2 == 2 * orig_pos
            },
            !(self.consumer_mode() is LiveMp) ==> out.3@.dom().is_empty() && out.4@.is_none(),
            self.consumer_mode() is BoundedMp ==> {
                let fr = final(reader).unwrap();
                &&& fr@.at_published_head()
                &&& fr@.published == old(reader).unwrap()@.published + total as int
                &&& final(active).bmp_held.is_none()
            },
            out.1@.deliveries.len() == total as int,
            forall |i: int| 0 <= i < total as int ==> {
                let d = #[trigger] out.1@.deliveries[i];
                &&& d.0 == if i == 0 { *old(consume) } else { out.1@.deliveries[i - 1].2 }
                &&& d.0 == *old(consume)
                &&& d.2 == *old(consume)
                &&& (self.consumer_mode() is Spsc ==> d.1 == S::item(out.0@[i].record().payload))
                &&& (self.consumer_mode() is LiveMp ==> d.1 == out.3@[i].1@.3)
                &&& call_ensures(d.0, (d.1,), ())
            },
            total as int <= out.1@.checked.len() <= total as int + 1,
            limit == 0 ==> out.1@.checked.len() == 0,
            total == limit ==> out.1@.checked.len() == total as int,
            forall |i: int| 0 <= i < out.1@.checked.len() ==> {
                let c = #[trigger] out.1@.checked[i];
                &&& c.0 == if i == 0 { *old(stop) } else { out.1@.checked[i - 1].3 }
                &&& c.0 == *old(stop)
                &&& c.3 == *old(stop)
                &&& c.2 == (i == total as int)
                &&& (exists |v: &T| *v == c.1 && #[trigger] call_ensures(c.0, (v,), c.2))
                &&& (i < total as int ==> c.1 == out.1@.deliveries[i].1)
            },
            out.1@.checked.len() == total as int + 1 ==> {
                &&& total < limit
                &&& out.1@.checked[total as int].2
                &&& (self.consumer_mode() is Spsc ==> (
                    final(active).spsc.unwrap().held matches Some(hf)
                    && S::item(hf.front.claim.record().payload) == out.1@.checked[total as int].1
                ))
                &&& (self.consumer_mode() is LiveMp ==> (
                    final(active).mp.unwrap().held matches Some(h)
                    && h.meta.item == out.1@.checked[total as int].1
                    && h.meta.pos == unified_front_ticket(self, *old(active), *old(reader)) + total as int
                    && observations::pub_issued(h.meta.receipt, self.mp_live_shared().constant().pub_log)
                    && h.meta.receipt.1@.0 == unified_front_ticket(self, *old(active), *old(reader)) + total as int
                    && h.meta.receipt.1@.3 == h.meta.item
                ))
            },
            (self.consumer_mode() is Spsc) ==> (
                out.2@.is_some() <==> (total < limit && out.1@.checked.len() == total as int)
            ),
            !(self.consumer_mode() is Spsc) ==> out.2@.is_none(),
            out.2@ matches Some(e) ==> {
                &&& self.consumer_mode() is Spsc
                &&& e.registry() == self.spsc_registry_id()
                &&& e.ticket() == old(reader).unwrap()@.published + total as int
                &&& e.observed_from().contains(old(view)@)
                &&& final(view)@.contains(e.observed_from())
                &&& final(active).spsc.unwrap().held.is_none()
                &&& !final(reader).unwrap()@.republished
            },
            (limit > 0 && unified_front_ready(self, *old(active), *old(reader)))
                ==> (total > 0 || out.1@.checked.len() == 1),
            (limit > 0 && out.1@.checked.len() == total as int)
                ==> !unified_held_some(self, *final(active)),
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sc_drain<F: FnMut(T), G: FnMut(&T) -> bool>(
        &self,
        consume: &mut F,
        stop: &mut G,
        limit: u64,
    ) -> u64 {
        proof_decl! {
            self.expose_consumer_mode();
            let ghost mode = self.consumer_mode();
            let tracked (spsc_inv, mp_inv, bmp_inv, _, _, _) = self.borrow_unified_invs();
            let tracked bmp_access = if mode is BoundedMp {
                Some(self.borrow_bounded_mp_protocol())
            } else {
                None
            };
            let ghost orig_view = view@;
            let ghost orig_pub = unified_front_ticket(self, *active, *reader);
            let ghost orig_reader = *reader;
            let ghost orig_consume = *consume;
            let ghost orig_stop = *stop;
            let ghost orig_front_ready = unified_front_ready(self, *active, *reader);
            let ghost mut deliveries = Seq::<(F, T, F)>::empty();
            let ghost mut checked = Seq::<(G, T, bool, G)>::empty();
            let tracked mut empty_obs: Option<EmptyObservation> = None;
            let tracked mut head_cursor;
            let ghost _head_sample;
            let tracked head_bound;
            let tracked mut claims = Map::<int, SpscClaimed<S>>::tracked_empty();
            let tracked mut mp_receipts = Map::<int, PubReceipt<T>>::tracked_empty();
        }
        let head = {
            proof_decl! {
                let tracked reader_ref = match &*reader {
                    Some(r) => Some(r),
                    None => None,
                };
                let tracked mp_tok_ref = if mode is LiveMp {
                    Some(&active.mp.tracked_borrow().cursor.head_tok)
                } else {
                    None
                };
            }
            proof_with! {
                Ghost(mode), Tracked(spsc_inv), Tracked(mp_inv), Tracked(bmp_inv),
                Tracked(bmp_access), Tracked(reader_ref), Tracked(mp_tok_ref),
                Tracked(&mut *view), Ghost(limit)
                => (Tracked(head_cursor), Ghost(_head_sample), Tracked(head_bound))
            }
            self.head_word().sc_load_head_unified::<T, S>()
        };
        proof! {
            unified_consumer_active_later(self, *active, *reader, orig_view, view@, false);
            if mode is BoundedMp {
                ThreadView::contains_trans(view@, orig_view, reader.unwrap()@.seen);
                ThreadView::contains_trans(
                    view@, reader.unwrap()@.seen, bmp_access.unwrap().allocation_view(),
                );
            }
        }
        let mut commit = HeadCommit {
            cell: self.head_word(),
            head,
        };
        let mut total = 0u64;
        verus_exec_expr! {
            while total < limit
                invariant_except_break
                    empty_obs.is_none(),
                    checked.len() == total as int,
                    total == 0 ==> unified_front_ready(self, *active, *reader) == orig_front_ready,
                    total > 0 ==> !unified_held_some(self, *active),
                invariant
                    mode == self.consumer_mode(),
                    0 <= orig_pub,
                    total <= limit,
                    view@.contains(orig_view),
                    head_cursor.valid(),
                    head_cursor.at(commit.head),
                    !head_cursor.position().pending,
                    head_cursor.position().word == self.head_counter().loc(),
                    head_cursor.position().first == 2 * orig_pub,
                    head_cursor.position().completed == total,
                    head_cursor.position().limit == limit,
                    commit.cell.loc() == self.head_counter().loc(),
                    unified_consumer_active(self, *active, *reader, view@, false),
                    unified_front_ticket(self, *active, *reader) == orig_pub + total as int,
                    mode is Spsc ==> reader.unwrap()@.published <= orig_pub + total as int,
                    mode is LiveMp ==> {
                        &&& *reader == orig_reader
                        &&& 2 * orig_pub <= active.mp.unwrap().cursor.head_tok@.head_pos
                            <= 2 * (orig_pub + total as int)
                    },
                    mode is BoundedMp ==> {
                        &&& active.bmp_held.is_none()
                        &&& reader.unwrap()@.published == orig_pub
                        &&& reader.unwrap()@.ticket == orig_pub + total as int
                        &&& self.initial_allocation_view() matches Some(a) && view@.contains(a)
                    },
                    limit == 0 || (forall |x: T| #[trigger] call_requires(*consume, (x,))),
                    limit == 0 || (forall |x: &T| #[trigger] call_requires(*stop, (x,))),
                    mode is Spsc ==> {
                        &&& (forall |i: int| #[trigger] claims.contains_key(i) <==> 0 <= i < total as int)
                        &&& (forall |i: int| 0 <= i < total as int ==> {
                            let c = #[trigger] claims[i];
                            &&& c.registry() == self.spsc_registry_id()
                            &&& c.record().ticket == orig_pub + i
                        })
                    },
                    !(mode is Spsc) ==> claims.dom().is_empty(),
                    mode is LiveMp ==> {
                        let key = self.mp_live_shared().constant();
                        &&& (forall |i: int| #[trigger] mp_receipts.contains_key(i) <==> 0 <= i < total as int)
                        &&& (forall |i: int| 0 <= i < total as int ==> {
                            let r = #[trigger] mp_receipts[i];
                            &&& observations::pub_issued(r, key.pub_log)
                            &&& r.1@.0 == orig_pub + i
                        })
                    },
                    !(mode is LiveMp) ==> mp_receipts.dom().is_empty(),
                    deliveries.len() == total as int,
                    *consume == orig_consume,
                    *consume == if total == 0 { orig_consume } else { deliveries[total as int - 1].2 },
                    forall |i: int| 0 <= i < total as int ==> {
                        let d = #[trigger] deliveries[i];
                        &&& d.0 == if i == 0 { orig_consume } else { deliveries[i - 1].2 }
                        &&& d.0 == orig_consume
                        &&& d.2 == orig_consume
                        &&& (mode is Spsc ==> d.1 == S::item(claims[i].record().payload))
                        &&& (mode is LiveMp ==> d.1 == mp_receipts[i].1@.3)
                        &&& call_ensures(d.0, (d.1,), ())
                    },
                    total as int <= checked.len() <= total as int + 1,
                    limit == 0 ==> checked.len() == 0,
                    total == limit ==> checked.len() == total as int,
                    *stop == orig_stop,
                    *stop == if checked.len() == 0 { orig_stop } else { checked[checked.len() - 1].3 },
                    forall |i: int| 0 <= i < checked.len() ==> {
                        let c = #[trigger] checked[i];
                        &&& c.0 == if i == 0 { orig_stop } else { checked[i - 1].3 }
                        &&& c.0 == orig_stop
                        &&& c.3 == orig_stop
                        &&& c.2 == (i == total as int)
                        &&& (exists |v: &T| *v == c.1 && #[trigger] call_ensures(c.0, (v,), c.2))
                        &&& (i < total as int ==> c.1 == deliveries[i].1)
                    },
                    checked.len() == total as int + 1 ==> {
                        &&& total < limit
                        &&& checked[total as int].2
                        &&& (mode is Spsc ==> (
                            active.spsc.unwrap().held matches Some(hf)
                            && S::item(hf.front.claim.record().payload) == checked[total as int].1
                        ))
                        &&& (mode is LiveMp ==> (
                            active.mp.unwrap().held matches Some(h)
                            && h.meta.item == checked[total as int].1
                            && h.meta.pos == orig_pub + total as int
                            && observations::pub_issued(h.meta.receipt, self.mp_live_shared().constant().pub_log)
                            && h.meta.receipt.1@.0 == orig_pub + total as int
                            && h.meta.receipt.1@.3 == h.meta.item
                        ))
                    },
                    empty_obs matches Some(e) ==> {
                        &&& mode is Spsc
                        &&& total < limit
                        &&& checked.len() == total as int
                        &&& e.registry() == self.spsc_registry_id()
                        &&& e.ticket() == orig_pub + total as int
                        &&& e.observed_from().contains(orig_view)
                        &&& view@.contains(e.observed_from())
                        &&& active.spsc.unwrap().held.is_none()
                        &&& !reader.unwrap()@.republished
                    },
                ensures
                    (mode is Spsc) ==> (empty_obs.is_some() <==> (total < limit && checked.len() == total as int)),
                    !(mode is Spsc) ==> empty_obs.is_none(),
                    (limit > 0 && orig_front_ready) ==> (total > 0 || checked.len() == 1),
                    (limit > 0 && checked.len() == total as int) ==> !unified_held_some(self, *active),
                decreases limit - total,
            {
                let ghost iter_view = view@;
                let ghost iter_total = total;
                // SAFETY: The sole consumer owns the active cursor.
                let (more, _step, _step_empty) = unsafe {
                    Self::sc_drain_step(
                        self, consume, stop, &mut commit.head, &mut total, limit,
                        Tracked(&mut head_cursor), Tracked(&mut *active), Tracked(&mut *reader),
                        Tracked(&mut *view), Tracked(&mut claims), Tracked(&mut mp_receipts),
                        Ghost(orig_pub),
                    )
                };
                proof {
                    ThreadView::contains_trans(view@, iter_view, orig_view);
                    if mode is BoundedMp {
                        ThreadView::contains_trans(
                            view@, iter_view, self.initial_allocation_view().unwrap(),
                        );
                    }
                    match _step@ {
                        DrainStep::Empty => {
                            if mode is Spsc {
                                let tracked e = _step_empty.get().tracked_unwrap();
                                ThreadView::contains_trans(e.observed_from(), iter_view, orig_view);
                                empty_obs = Some(e);
                            }
                        }
                        DrainStep::Stopped { stop_s0, stop_item, stop_s1 } => {
                            checked = checked.push((stop_s0, stop_item, true, stop_s1));
                            assert(checked[iter_total as int] == (stop_s0, stop_item, true, stop_s1));
                            let ghost v = choose |v: &T| *v == stop_item && #[trigger] call_ensures(stop_s0, (v,), true);
                            assert(*v == checked[iter_total as int].1
                                && call_ensures(checked[iter_total as int].0, (v,), checked[iter_total as int].2));
                        }
                        DrainStep::Consumed { cons_s0, cons_item, cons_s1, cons_c0, cons_c1 } => {
                            checked = checked.push((cons_s0, cons_item, false, cons_s1));
                            deliveries = deliveries.push((cons_c0, cons_item, cons_c1));
                            assert(checked[iter_total as int] == (cons_s0, cons_item, false, cons_s1));
                            assert(deliveries[iter_total as int] == (cons_c0, cons_item, cons_c1));
                            let ghost v = choose |v: &T| *v == cons_item && #[trigger] call_ensures(cons_s0, (v,), false);
                            assert(*v == checked[iter_total as int].1
                                && call_ensures(checked[iter_total as int].0, (v,), checked[iter_total as int].2));
                        }
                    }
                }
                if !more {
                    break;
                }
            }
        }
        proof_decl! {
            let ghost before_finish = view@;
            let tracked mut spsc_cursor_rest = None;
            let tracked mut spsc_held_saved: Option<SpscHeldFront<T, S>> = None;
            let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
            let tracked mut mp_tok_opt: Option<ConsumerHeadTok> = None;
            let tracked mut mp_cursor_rest = None;
            let tracked mut mp_held_saved: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
            let ghost mut mp_cursor_before_finish: Option<MpConsumerCursor<T, S>> = None;
            match mode {
                ConsumerMode::Spsc => {
                    let tracked sa = active.spsc.tracked_take();
                    spsc_held_saved = sa.held;
                    if !self.configuration().bounded_mode() {
                        let tracked ConsumerCursor {
                            head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                        } = sa.cursor.tracked_unwrap();
                        rmeta_opt = Some(rmeta);
                        spsc_cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
                    }
                }
                ConsumerMode::LiveMp => {
                    let tracked MpActiveFront { cursor, held } = active.mp.tracked_take();
                    mp_cursor_before_finish = Some(cursor);
                    mp_held_saved = held;
                    let tracked MpConsumerCursor {
                        head_tok, share, reader: mp_rd, entry, give, head_chunk, gen_receipt,
                    } = cursor;
                    mp_tok_opt = Some(head_tok);
                    mp_cursor_rest = Some((share, mp_rd, entry, give, head_chunk, gen_receipt));
                }
                ConsumerMode::BoundedMp => {}
            }
            let tracked head_read_opt;
        }
        // SAFETY: Every slot strictly before `orig_pub + total` is retired.
        unsafe {
            proof_with! {
                Ghost(mode), Tracked(spsc_inv), Tracked(mp_inv), Tracked(bmp_inv),
                Tracked(bmp_access), Tracked(&mut *reader), Tracked(&mut rmeta_opt),
                Tracked(&mut mp_tok_opt), Tracked(&mut *view), Ghost(orig_pub + total as int)
                => Tracked(head_read_opt)
            }
            commit.finish::<T, S>();
        }
        proof_decl! {
            let tracked mut out_mp_head: Option<(HeadRead, StartBound)> = None;
            ThreadView::contains_trans(view@, before_finish, orig_view);
            if let Some(e) = &empty_obs {
                ThreadView::contains_trans(view@, before_finish, e.observed_from());
            }
            match mode {
                ConsumerMode::Spsc => {
                    let tracked cursor_out = if !self.configuration().bounded_mode() {
                        let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                            spsc_cursor_rest.tracked_unwrap();
                        let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                        let tracked next_c = ConsumerCursor {
                            head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                        };
                        let tracked proto = self.borrow_growing_protocol();
                        next_c.valid_later(proto.consumer_park.constant(), before_finish, view@);
                        Some(next_c)
                    } else {
                        ThreadView::contains_trans(view@, before_finish, self.initial_allocation_view().unwrap());
                        None
                    };
                    let tracked held_out = if spsc_held_saved.is_some() {
                        let tracked hf_val = spsc_held_saved.tracked_unwrap();
                        let ghost slots = super::spsc_active_slots(self, cursor_out);
                        let tracked (_, reg) = self.borrow_spsc_invariant();
                        S::spsc_parked_front_valid_later(
                            slots, reg.id(), reader.unwrap()@.claim.unwrap(), before_finish, view@, hf_val.front,
                        );
                        Some(hf_val)
                    } else {
                        None
                    };
                    active.spsc = Some(SpscActiveFront { cursor: cursor_out, held: held_out });
                }
                ConsumerMode::LiveMp => {
                    let tracked hr = head_read_opt.tracked_unwrap();
                    let tracked (share, mp_rd, entry, give, head_chunk, gen_receipt) =
                        mp_cursor_rest.tracked_unwrap();
                    let tracked new_cur = MpConsumerCursor {
                        head_tok: mp_tok_opt.tracked_unwrap(),
                        share, reader: mp_rd, entry, give, head_chunk, gen_receipt,
                    };
                    mp_cursor_after_head_commit(
                        self, mp_cursor_before_finish.unwrap(), new_cur, mp_held_saved,
                        before_finish, view@, hr.1@.0.observation().stamp, orig_pub + total as int,
                    );
                    ThreadView::contains_trans(view@, orig_view, self.mp_live_shared().constant().base);
                    active.mp = Some(MpActiveFront { cursor: new_cur, held: mp_held_saved });
                    out_mp_head = Some((hr, head_bound.tracked_unwrap()));
                }
                ConsumerMode::BoundedMp => {
                    active.bmp_held = None;
                }
            }
        }
        proof_with! { |= (
            Tracked(claims),
            Ghost(SpscDrainTrace { deliveries, checked }),
            Tracked(empty_obs),
            Tracked(mp_receipts),
            Tracked(out_mp_head),
        ) }
        total
    }

    /// Moves up to `limit` elements into `sink`, stopping at an unavailable slot or a refusal.
    ///
    /// # Safety
    ///
    /// As for [`sc_poll`](Self::sc_poll).
    #[inline]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(total =>
        with Tracked(active): Tracked<&mut UnifiedActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (
                Tracked<Map<int, SpscClaimed<S>>>,
                Ghost<TransferTrace<T, K>>,
                Ghost<SpscInspectTrace<T, I>>,
                Tracked<Option<EmptyObservation>>,
                Tracked<Map<int, PubReceipt<T>>>,
                Tracked<Option<(HeadRead, StartBound)>>,
            )
        requires
            unified_consumer_active(self, *old(active), *old(reader), old(view)@, false),
            !(self.consumer_mode() is BoundedMp),
            self.consumer_mode() is Spsc ==>
                old(reader).unwrap()@.published == spsc_front_ticket(old(reader).unwrap()),
            self.consumer_mode() is LiveMp ==>
                old(active).mp.unwrap().cursor.head_tok@.head_pos
                    == 2 * old(active).mp.unwrap().cursor.head_tok@.gen_consumed,
            old(sink).sink_ready(old(view)@),
            crate::queues::queue::sink::sink_has_budget(old(sink), limit as nat),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(*old(inspect), (x,))),
        ensures
            final(view)@.contains(old(view)@),
            unified_consumer_active(self, *final(active), *final(reader), final(view)@, false),
            total <= limit,
            unified_front_ticket(self, *final(active), *final(reader))
                == unified_front_ticket(self, *old(active), *old(reader)) + total as int,
            final(sink).sink_ready(final(view)@),
            crate::queues::queue::sink::sink_has_budget(final(sink), (limit - total) as nat),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(*final(inspect), (x,))),
            *final(inspect) == *old(inspect),
            self.consumer_mode() is Spsc ==> {
                let orig_pub = old(reader).unwrap()@.published;
                let fr = final(reader).unwrap();
                &&& fr@.published == orig_pub + total as int
                &&& fr@.published == spsc_front_ticket(fr)
                &&& (forall |i: int| #[trigger] out.0@.contains_key(i) <==> 0 <= i < total as int)
                &&& (forall |i: int| 0 <= i < total as int ==> {
                    let c = #[trigger] out.0@[i];
                    &&& c.registry() == self.spsc_registry_id()
                    &&& c.record().ticket == orig_pub + i
                })
            },
            !(self.consumer_mode() is Spsc) ==> out.0@.dom().is_empty(),
            self.consumer_mode() is LiveMp ==> {
                let key = self.mp_live_shared().constant();
                let orig_pos = old(active).mp.unwrap().cursor.head_tok@.gen_consumed;
                let fc = final(active).mp.unwrap().cursor;
                &&& *final(reader) == *old(reader)
                &&& fc.head_tok@.gen_consumed == orig_pos + total as int
                &&& fc.head_tok@.head_pos == 2 * (orig_pos + total as int)
                &&& (forall |i: int| #[trigger] out.4@.contains_key(i) <==> 0 <= i < total as int)
                &&& (forall |i: int| 0 <= i < total as int ==> {
                    let r = #[trigger] out.4@[i];
                    &&& observations::pub_issued(r, key.pub_log)
                    &&& r.1@.0 == orig_pos + i
                })
                &&& out.5@ matches Some((hr, hb))
                    && observations::issued(hr, key.head_reads)
                    && hr.1@.0.observation().word == key.words.head()
                    && hr.1@.0.observation().seen == final(view)@
                    && hr.1@.0.observation().seen.contains(key.base)
                    && hr.1@.0.observation().seen.contains(hr.1@.0.observation().message)
                    && represents(hr.1@.0.observation().ticket, hr.1@.1)
                    && hr.1@.1 == 2 * (orig_pos + total as int)
                    && observations::start_bound_issued(hb, key.head_bounds)
                    && hb.1@.0 == old(view)@
                    && hb.1@.2 == 2 * orig_pos
            },
            !(self.consumer_mode() is LiveMp) ==> out.4@.dom().is_empty() && out.5@.is_none(),
            sink_transferred(
                *old(sink),
                *final(sink),
                Seq::new(total as nat, |i: int|
                    if self.consumer_mode() is Spsc {
                        S::item(out.0@[i].record().payload)
                    } else {
                        out.4@[i].1@.3
                    }
                ),
                out.1@,
            ),
            forall |i: int| 0 <= i < total as int ==>
                final(view)@.contains((#[trigger] out.1@.step_views[i]).1),
            out.1@.refused matches Some((_, _, rv1)) ==> final(view)@.contains(rv1),
            out.1@.refused.is_some() ==> total < limit
                && (self.consumer_mode() is Spsc ==> final(reader).unwrap()@.republished),
            (self.consumer_mode() is Spsc) ==> (
                out.3@.is_some() <==> (total < limit && out.1@.refused.is_none())
            ),
            !(self.consumer_mode() is Spsc) ==> out.3@.is_none(),
            out.3@ matches Some(e) ==> {
                &&& self.consumer_mode() is Spsc
                &&& e.registry() == self.spsc_registry_id()
                &&& e.ticket() == old(reader).unwrap()@.published + total as int
                &&& e.observed_from().contains(old(view)@)
                &&& final(view)@.contains(e.observed_from())
                &&& final(active).spsc.unwrap().held.is_none()
                &&& !final(reader).unwrap()@.republished
            },
            (limit > 0 && unified_front_ready(self, *old(active), *old(reader)))
                ==> (total > 0 || out.1@.refused.is_some()),
            out.2@.inspected.len() == total as int + (if out.1@.refused.is_some() { 1int } else { 0int }),
            forall |i: int| 0 <= i < out.2@.inspected.len() ==> {
                let ins = #[trigger] out.2@.inspected[i];
                &&& ins.0 == if i == 0 { *old(inspect) } else { out.2@.inspected[i - 1].2 }
                &&& ins.0 == *old(inspect)
                &&& ins.2 == *old(inspect)
                &&& (exists |v: &T| *v == ins.1 && #[trigger] call_ensures(ins.0, (v,), ()))
                &&& (i < total as int ==> ins.1 == (if self.consumer_mode() is Spsc {
                    S::item(out.0@[i].record().payload)
                } else {
                    out.4@[i].1@.3
                }))
                &&& (i == total as int ==> (out.1@.refused matches Some((ri, _, _)) && ins.1 == ri))
            },
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sc_transfer<K: Sink<T>, I: FnMut(&T)>(
        &self,
        sink: &mut K,
        inspect: &mut I,
        limit: u64,
    ) -> u64 {
        proof_decl! {
            self.expose_consumer_mode();
            let ghost mode = self.consumer_mode();
            let tracked (spsc_inv, mp_inv, bmp_inv, _, _, _) = self.borrow_unified_invs();
            let tracked bmp_access: Option<&BoundedMpAccess<T, S>> = None;
            let ghost orig_view = view@;
            let ghost orig_pub = unified_front_ticket(self, *active, *reader);
            let ghost orig_reader = *reader;
            let ghost orig_sink = *sink;
            let ghost orig_inspect = *inspect;
            let ghost orig_front_ready = unified_front_ready(self, *active, *reader);
            let ghost mut trace_states = seq![*sink];
            let ghost mut trace_views = Seq::<(ThreadView, ThreadView)>::empty();
            let ghost mut trace_items = Seq::<T>::empty();
            let ghost mut trace_refused: Option<(T, ThreadView, ThreadView)> = None;
            let ghost mut inspected = Seq::<(I, T, I)>::empty();
            let tracked mut empty_obs: Option<EmptyObservation> = None;
            let tracked mut head_cursor;
            let ghost _head_sample;
            let tracked head_bound;
            let tracked mut claims = Map::<int, SpscClaimed<S>>::tracked_empty();
            let tracked mut mp_receipts = Map::<int, PubReceipt<T>>::tracked_empty();
        }
        let head = {
            proof_decl! {
                let tracked reader_ref = match &*reader {
                    Some(r) => Some(r),
                    None => None,
                };
                let tracked mp_tok_ref = if mode is LiveMp {
                    Some(&active.mp.tracked_borrow().cursor.head_tok)
                } else {
                    None
                };
            }
            proof_with! {
                Ghost(mode), Tracked(spsc_inv), Tracked(mp_inv), Tracked(bmp_inv),
                Tracked(bmp_access), Tracked(reader_ref), Tracked(mp_tok_ref),
                Tracked(&mut *view), Ghost(limit)
                => (Tracked(head_cursor), Ghost(_head_sample), Tracked(head_bound))
            }
            self.head_word().sc_load_head_unified::<T, S>()
        };
        proof! {
            unified_consumer_active_later(self, *active, *reader, orig_view, view@, false);
            sink.sink_ready_later(orig_view, view@);
        }
        let mut commit = HeadCommit {
            cell: self.head_word(),
            head,
        };
        let mut total = 0u64;
        verus_exec_expr! {
            while total < limit
                invariant_except_break
                    trace_refused.is_none(),
                    empty_obs.is_none(),
                    inspected.len() == total as int,
                    total == 0 ==> unified_front_ready(self, *active, *reader) == orig_front_ready,
                    sink_transferred(
                        orig_sink,
                        *sink,
                        trace_items,
                        TransferTrace { states: trace_states, step_views: trace_views, refused: None },
                    ),
                invariant
                    mode == self.consumer_mode(),
                    !(mode is BoundedMp),
                    0 <= orig_pub,
                    total <= limit,
                    trace_items.len() == total as int,
                    forall |i: int| 0 <= i < total as int ==> #[trigger] trace_items[i] == (
                        if mode is Spsc {
                            S::item(claims[i].record().payload)
                        } else {
                            mp_receipts[i].1@.3
                        }
                    ),
                    view@.contains(orig_view),
                    head_cursor.valid(),
                    head_cursor.at(commit.head),
                    !head_cursor.position().pending,
                    head_cursor.position().word == self.head_counter().loc(),
                    head_cursor.position().first == 2 * orig_pub,
                    head_cursor.position().completed == total,
                    head_cursor.position().limit == limit,
                    commit.cell.loc() == self.head_counter().loc(),
                    unified_consumer_active(self, *active, *reader, view@, false),
                    unified_front_ticket(self, *active, *reader) == orig_pub + total as int,
                    mode is Spsc ==> reader.unwrap()@.published <= orig_pub + total as int,
                    mode is LiveMp ==> {
                        &&& *reader == orig_reader
                        &&& 2 * orig_pub <= active.mp.unwrap().cursor.head_tok@.head_pos
                            <= 2 * (orig_pub + total as int)
                    },
                    sink.sink_ready(view@),
                    crate::queues::queue::sink::sink_has_budget(sink, (limit - total) as nat),
                    limit == 0 || (forall |x: &T| #[trigger] call_requires(*inspect, (x,))),
                    mode is Spsc ==> {
                        &&& (forall |i: int| #[trigger] claims.contains_key(i) <==> 0 <= i < total as int)
                        &&& (forall |i: int| 0 <= i < total as int ==> {
                            let c = #[trigger] claims[i];
                            &&& c.registry() == self.spsc_registry_id()
                            &&& c.record().ticket == orig_pub + i
                        })
                    },
                    !(mode is Spsc) ==> claims.dom().is_empty(),
                    mode is LiveMp ==> {
                        let key = self.mp_live_shared().constant();
                        &&& (forall |i: int| #[trigger] mp_receipts.contains_key(i) <==> 0 <= i < total as int)
                        &&& (forall |i: int| 0 <= i < total as int ==> {
                            let r = #[trigger] mp_receipts[i];
                            &&& observations::pub_issued(r, key.pub_log)
                            &&& r.1@.0 == orig_pub + i
                        })
                    },
                    !(mode is LiveMp) ==> mp_receipts.dom().is_empty(),
                    trace_views.len() == total as int,
                    forall |i: int| 0 <= i < total as int ==>
                        view@.contains((#[trigger] trace_views[i]).1),
                    trace_refused matches Some((_, _, rv1)) ==> view@.contains(rv1),
                    trace_refused.is_some() ==> total < limit
                        && (mode is Spsc ==> reader.unwrap()@.republished),
                    inspected.len() == total as int + (if trace_refused.is_some() { 1int } else { 0int }),
                    *inspect == orig_inspect,
                    *inspect == if inspected.len() == 0 { orig_inspect } else { inspected[inspected.len() - 1].2 },
                    forall |i: int| 0 <= i < inspected.len() ==> {
                        let ins = #[trigger] inspected[i];
                        &&& ins.0 == if i == 0 { orig_inspect } else { inspected[i - 1].2 }
                        &&& ins.0 == orig_inspect
                        &&& ins.2 == orig_inspect
                        &&& (exists |v: &T| *v == ins.1 && #[trigger] call_ensures(ins.0, (v,), ()))
                        &&& (i < total as int ==> ins.1 == (if mode is Spsc {
                            S::item(claims[i].record().payload)
                        } else {
                            mp_receipts[i].1@.3
                        }))
                        &&& (i == total as int ==> (trace_refused matches Some((ri, _, _)) && ins.1 == ri))
                    },
                    empty_obs matches Some(e) ==> {
                        &&& mode is Spsc
                        &&& total < limit
                        &&& trace_refused.is_none()
                        &&& e.registry() == self.spsc_registry_id()
                        &&& e.ticket() == orig_pub + total as int
                        &&& e.observed_from().contains(orig_view)
                        &&& view@.contains(e.observed_from())
                        &&& active.spsc.unwrap().held.is_none()
                        &&& !reader.unwrap()@.republished
                    },
                ensures
                    sink_transferred(
                        orig_sink,
                        *sink,
                        trace_items,
                        TransferTrace { states: trace_states, step_views: trace_views, refused: trace_refused },
                    ),
                    (mode is Spsc) ==> (empty_obs.is_some() <==> (total < limit && trace_refused.is_none())),
                    !(mode is Spsc) ==> empty_obs.is_none(),
                    (limit > 0 && orig_front_ready) ==> (total > 0 || trace_refused.is_some()),
                decreases limit - total,
            {
                let ghost iter_view = view@;
                let ghost iter_total = total;
                let ghost prev_sink = *sink;
                let ghost prior_inspected = inspected;
                let ghost prior_items = trace_items;
                let ghost prior_states = trace_states;
                let ghost prior_views = trace_views;
                let ghost prior_claims = claims;
                let ghost prior_mp_receipts = mp_receipts;
                // SAFETY: The sole consumer owns the active cursor.
                let (more, _step, _step_ins, _step_empty) = unsafe {
                    Self::sc_transfer_step(
                        self, sink, inspect, &mut commit.head, &mut total, limit,
                        Tracked(&mut head_cursor), Tracked(&mut *active), Tracked(&mut *reader),
                        Tracked(&mut *view), Tracked(&mut claims), Tracked(&mut mp_receipts),
                        Ghost(orig_pub),
                    )
                };
                proof {
                    ThreadView::contains_trans(view@, iter_view, orig_view);
                    assert forall |i: int| 0 <= i < iter_total as int implies
                        view@.contains((#[trigger] trace_views[i]).1) by {
                        ThreadView::contains_trans(view@, iter_view, trace_views[i].1);
                    };
                    match _step@ {
                        TransferStep::Empty => {
                            if mode is Spsc {
                                let tracked e = _step_empty.get().tracked_unwrap();
                                ThreadView::contains_trans(e.observed_from(), iter_view, orig_view);
                                empty_obs = Some(e);
                            }
                        }
                        TransferStep::Accepted { accepted_before, accepted_after } => {
                            let ghost new_item = if mode is Spsc {
                                S::item(claims[iter_total as int].record().payload)
                            } else {
                                mp_receipts[iter_total as int].1@.3
                            };
                            extend_sink_transferred_accepted(
                                orig_sink, prev_sink, *sink,
                                prior_items, prior_states, prior_views,
                                new_item, accepted_before, accepted_after,
                            );
                            trace_states = prior_states.push(*sink);
                            trace_views = prior_views.push((accepted_before, accepted_after));
                            trace_items = prior_items.push(new_item);
                            assert(trace_views[iter_total as int] == (accepted_before, accepted_after));
                            assert(trace_items[iter_total as int] == new_item);
                            assert forall |i: int| 0 <= i < total as int implies #[trigger] trace_items[i] == (
                                if mode is Spsc {
                                    S::item(claims[i].record().payload)
                                } else {
                                    mp_receipts[i].1@.3
                                }
                            ) by {
                                if i < iter_total as int {
                                    assert(trace_items[i] == prior_items[i]);
                                    if mode is Spsc {
                                        assert(claims[i] == prior_claims[i]);
                                    } else {
                                        assert(mp_receipts[i] == prior_mp_receipts[i]);
                                    }
                                }
                            };
                            extend_inspected_trace::<T, S, I>(
                                mode, orig_inspect, prior_inspected, _step_ins@.unwrap(),
                                iter_total, total, prior_claims, claims, prior_mp_receipts, mp_receipts, None,
                            );
                            inspected = prior_inspected.push(_step_ins@.unwrap());
                        }
                        TransferStep::Refused { refused_item, refused_before, refused_after } => {
                            finish_sink_transferred_refused(
                                orig_sink, prev_sink, *sink,
                                prior_items, prior_states, prior_views,
                                refused_item, refused_before, refused_after,
                            );
                            trace_refused = Some((refused_item, refused_before, refused_after));
                            extend_inspected_trace::<T, S, I>(
                                mode, orig_inspect, prior_inspected, _step_ins@.unwrap(),
                                iter_total, total, prior_claims, claims, prior_mp_receipts, mp_receipts, trace_refused,
                            );
                            inspected = prior_inspected.push(_step_ins@.unwrap());
                        }
                    }
                }
                if !more {
                    break;
                }
            }
        }
        proof_decl! {
            let ghost before_finish = view@;
            let tracked mut spsc_cursor_rest = None;
            let tracked mut spsc_held_saved: Option<SpscHeldFront<T, S>> = None;
            let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
            let tracked mut mp_tok_opt: Option<ConsumerHeadTok> = None;
            let tracked mut mp_cursor_rest = None;
            let tracked mut mp_held_saved: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
            let ghost mut mp_cursor_before_finish: Option<MpConsumerCursor<T, S>> = None;
            match mode {
                ConsumerMode::Spsc => {
                    let tracked sa = active.spsc.tracked_take();
                    spsc_held_saved = sa.held;
                    if !self.configuration().bounded_mode() {
                        let tracked ConsumerCursor {
                            head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                        } = sa.cursor.tracked_unwrap();
                        rmeta_opt = Some(rmeta);
                        spsc_cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
                    }
                }
                ConsumerMode::LiveMp => {
                    let tracked MpActiveFront { cursor, held } = active.mp.tracked_take();
                    mp_cursor_before_finish = Some(cursor);
                    mp_held_saved = held;
                    let tracked MpConsumerCursor {
                        head_tok, share, reader: mp_rd, entry, give, head_chunk, gen_receipt,
                    } = cursor;
                    mp_tok_opt = Some(head_tok);
                    mp_cursor_rest = Some((share, mp_rd, entry, give, head_chunk, gen_receipt));
                }
                ConsumerMode::BoundedMp => {
                    assert(false);
                }
            }
            let tracked head_read_opt;
        }
        // SAFETY: Every slot strictly before `orig_pub + total` is retired.
        unsafe {
            proof_with! {
                Ghost(mode), Tracked(spsc_inv), Tracked(mp_inv), Tracked(bmp_inv),
                Tracked(bmp_access), Tracked(&mut *reader), Tracked(&mut rmeta_opt),
                Tracked(&mut mp_tok_opt), Tracked(&mut *view), Ghost(orig_pub + total as int)
                => Tracked(head_read_opt)
            }
            commit.finish::<T, S>();
        }
        proof_decl! {
            let tracked mut out_mp_head: Option<(HeadRead, StartBound)> = None;
            assert(trace_items =~= Seq::new(total as nat, |i: int|
                if mode is Spsc {
                    S::item(claims[i].record().payload)
                } else {
                    mp_receipts[i].1@.3
                }
            ));
            ThreadView::contains_trans(view@, before_finish, orig_view);
            sink.sink_ready_later(before_finish, view@);
            assert forall |i: int| 0 <= i < total as int implies
                view@.contains((#[trigger] trace_views[i]).1) by {
                ThreadView::contains_trans(view@, before_finish, trace_views[i].1);
            };
            if let Some((_, _, rv1)) = trace_refused {
                ThreadView::contains_trans(view@, before_finish, rv1);
            }
            if let Some(e) = &empty_obs {
                ThreadView::contains_trans(view@, before_finish, e.observed_from());
            }
            match mode {
                ConsumerMode::Spsc => {
                    let tracked cursor_out = if !self.configuration().bounded_mode() {
                        let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                            spsc_cursor_rest.tracked_unwrap();
                        let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                        let tracked next_c = ConsumerCursor {
                            head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                        };
                        let tracked proto = self.borrow_growing_protocol();
                        next_c.valid_later(proto.consumer_park.constant(), before_finish, view@);
                        Some(next_c)
                    } else {
                        ThreadView::contains_trans(view@, before_finish, self.initial_allocation_view().unwrap());
                        None
                    };
                    let tracked held_out = if spsc_held_saved.is_some() {
                        let tracked hf_val = spsc_held_saved.tracked_unwrap();
                        let ghost slots = super::spsc_active_slots(self, cursor_out);
                        let tracked (_, reg) = self.borrow_spsc_invariant();
                        S::spsc_parked_front_valid_later(
                            slots, reg.id(), reader.unwrap()@.claim.unwrap(), before_finish, view@, hf_val.front,
                        );
                        Some(hf_val)
                    } else {
                        None
                    };
                    active.spsc = Some(SpscActiveFront { cursor: cursor_out, held: held_out });
                }
                ConsumerMode::LiveMp => {
                    let tracked hr = head_read_opt.tracked_unwrap();
                    let tracked (share, mp_rd, entry, give, head_chunk, gen_receipt) =
                        mp_cursor_rest.tracked_unwrap();
                    let tracked new_cur = MpConsumerCursor {
                        head_tok: mp_tok_opt.tracked_unwrap(),
                        share, reader: mp_rd, entry, give, head_chunk, gen_receipt,
                    };
                    mp_cursor_after_head_commit(
                        self, mp_cursor_before_finish.unwrap(), new_cur, mp_held_saved,
                        before_finish, view@, hr.1@.0.observation().stamp, orig_pub + total as int,
                    );
                    ThreadView::contains_trans(view@, orig_view, self.mp_live_shared().constant().base);
                    active.mp = Some(MpActiveFront { cursor: new_cur, held: mp_held_saved });
                    out_mp_head = Some((hr, head_bound.tracked_unwrap()));
                }
                ConsumerMode::BoundedMp => {
                    assert(false);
                }
            }
        }
        proof_with! { |= (
            Tracked(claims),
            Ghost(TransferTrace { states: trace_states, step_views: trace_views, refused: trace_refused }),
            Ghost(SpscInspectTrace { inspected }),
            Tracked(empty_obs),
            Tracked(mp_receipts),
            Tracked(out_mp_head),
        ) }
        total
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ScDrainStep<T, S> for Core<T, S> {
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    unsafe fn sc_drain_step<F: FnMut(T), G: FnMut(&T) -> bool>(
        core: &Core<T, S>,
        consume: &mut F,
        stop: &mut G,
        head: &mut i64,
        total: &mut u64,
        _limit: u64,
        _head_cursor: Tracked<&mut SpscHeadCursor>,
        _active: Tracked<&mut UnifiedActiveFront<T, S>>,
        _reader: Tracked<&mut Option<PhysicalReader>>,
        _view: Tracked<&mut ViewSeen>,
        _claims: Tracked<&mut Map<int, SpscClaimed<S>>>,
        _mp_receipts: Tracked<&mut Map<int, ErasedPubReceipt<T>>>,
        _orig_published: Ghost<int>,
    ) -> DrainStepResult<T, F, G> {
        proof_decl! {
            let tracked head_cursor = _head_cursor.get();
            let tracked active = _active.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked claims = _claims.get();
            let tracked mp_receipts = _mp_receipts.get();
            let ghost orig_pub = _orig_published@;
            let ghost start_view = view@;
            let ghost cur_total = *total;
            core.expose_consumer_mode();
            let ghost mode = core.consumer_mode();
            let tracked (spsc_inv, mp_inv, bmp_inv, _, spsc_shared_opt, spsc_reg_opt) = core.borrow_unified_invs();
            let tracked bmp_access = if mode is BoundedMp {
                Some(core.borrow_bounded_mp_protocol())
            } else {
                None
            };
            let tracked sel_empty;
        }
        let Some((chunk_ptr, idx)) = (unsafe {
            proof_with! {
                Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view), Ghost(true)
                => Tracked(sel_empty)
            }
            core.sc_slot_select(*head)
        }) else {
            return (
                false,
                verus_exec_expr! { Ghost(DrainStep::Empty) },
                verus_exec_expr! { Tracked(sel_empty) },
            );
        };
        proof_decl! {
            let ghost stop_before = *stop;
            let ghost peeked_item: T;
            let ghost stop_witness: &T;
        }
        let should_stop = {
            proof_decl! {
                let ghost cur_slots = unified_active_slots(core, *active);
                let tracked active_ref = &*active;
                let tracked view_ref = &*view;
                let tracked spsc_share_ref: Option<&Frac<ChunkLease<T, S>>> =
                    if mode is Spsc && !core.configuration().bounded_mode() {
                        let tracked c = active_ref.spsc.tracked_borrow().cursor.tracked_borrow();
                        ThreadView::contains_trans(view_ref@, c.seen, c.share.resource().initialized_at());
                        Some(&c.share)
                    } else {
                        None
                    };
                let tracked mp_share_ref: Option<&ConsumerShare<T, S>> =
                    if mode is LiveMp && !core.configuration().bounded_mode() {
                        Some(active_ref.mp.tracked_borrow().cursor.share.tracked_borrow())
                    } else {
                        None
                    };
                if mode is BoundedMp {
                    ThreadView::contains_trans(
                        view_ref@, start_view, core.initial_allocation_view().unwrap(),
                    );
                }
            }
            // SAFETY: `chunk_ptr` is the live current head chunk.
            let slot = unsafe {
                proof_with! { Tracked(spsc_share_ref), Tracked(mp_share_ref), Tracked(view_ref) }
                core.borrow_unified_slot(chunk_ptr, idx)
            };
            proof_decl! {
                let tracked (readable_ref, word_loan_ref): (
                    &S::FrontReadable,
                    Option<&AtomicPointsTo<S::MarkerWord>>,
                ) = match mode {
                    ConsumerMode::Spsc => {
                        let tracked (_, reg) = core.borrow_spsc_invariant();
                        let tracked hf = active_ref.spsc.tracked_borrow().held.tracked_borrow();
                        S::spsc_parked_front_claim_facts(
                            cur_slots, reg.id(), reader.unwrap()@.claim.unwrap(), view_ref@, hf.front,
                        );
                        let tracked wl: Option<&AtomicPointsTo<S::MarkerWord>> = match &hf.word_loan {
                            Some(w) => if w.bounded.is_some() {
                                Some(w.bounded.tracked_borrow().borrow_point())
                            } else {
                                Some(w.growing.tracked_borrow())
                            },
                            None => None,
                        };
                        S::front_readable_matches_implies_valid(
                            slot, hf.front.readable, hf.front.point, hf.front.message,
                            S::item(hf.front.claim.record().payload),
                            match wl { Some(pt) => Some(*pt), None => None },
                            view_ref@,
                        );
                        (&hf.front.readable, wl)
                    }
                    ConsumerMode::LiveMp => {
                        let tracked h = active_ref.mp.tracked_borrow().held.tracked_borrow();
                        h.meta.point.get_timestamp_monotonic(view_ref@, h.meta.seen);
                        ThreadView::contains_trans(view_ref@, h.meta.seen, h.meta.msg.message);
                        let tracked wl: Option<&AtomicPointsTo<S::MarkerWord>> = match &h.word_loan {
                            Some(pt) => Some(pt),
                            None => None,
                        };
                        S::front_readable_matches_implies_valid(
                            slot, h.readable, h.meta.point, h.meta.msg, h.meta.item,
                            match wl { Some(pt) => Some(*pt), None => None },
                            view_ref@,
                        );
                        (&h.readable, wl)
                    }
                    ConsumerMode::BoundedMp => {
                        let tracked bh = active_ref.bmp_held.tracked_borrow();
                        S::front_readable_matches_implies_valid(
                            slot, bh.readable, bh.meta.point, bh.meta.msg, bh.meta.occ.value,
                            None, view_ref@,
                        );
                        (&bh.readable, None)
                    }
                };
            }
            // SAFETY: `readable_ref`, `word_loan_ref`, and `view_ref` stay live through `stop`.
            let item_ref = verus_exec_expr! { unsafe {
                slot.peek_front_readable(
                    Tracked(readable_ref), Tracked(word_loan_ref), Tracked(view_ref),
                )
            } };
            proof! { peeked_item = *item_ref; }
            let stopped = stop(item_ref);
            proof! {
                stop_witness = item_ref;
                assert(*stop_witness == peeked_item);
                assert(call_ensures(stop_before, (stop_witness,), stopped));
            }
            stopped
        };
        proof_decl! {
            let ghost stop_after = *stop;
        }
        if should_stop {
            proof! {
                let tracked restore_credit = create_open_invariant_credit();
                let ghost before_release = view@;
                core.release_unified_peek_loan(&mut *active, &mut *reader, &mut *view, restore_credit, true);
                ThreadView::contains_trans(view@, before_release, start_view);
                if mode is Spsc {
                    let tracked (_, reg) = core.borrow_spsc_invariant();
                    let ghost cur_slots = unified_active_slots(core, *active);
                    S::spsc_parked_front_claim_facts(
                        cur_slots, reg.id(), reader.unwrap()@.claim.unwrap(), view@,
                        active.spsc.unwrap().held.unwrap().front,
                    );
                }
                assert(*stop_witness == peeked_item && call_ensures(stop_before, (stop_witness,), true));
            }
            return (
                false,
                verus_exec_expr! { Ghost(DrainStep::Stopped { stop_s0: stop_before, stop_item: peeked_item, stop_s1: stop_after }) },
                verus_exec_expr! { Tracked(None) },
            );
        }
        proof_decl! {
            let tracked restore_credit = create_open_invariant_credit();
            let ghost before_release = view@;
            core.release_unified_peek_loan(&mut *active, &mut *reader, &mut *view, restore_credit, false);
            ThreadView::contains_trans(view@, before_release, start_view);
            let ghost after_sel = view@;
            let ghost cur_slots = unified_active_slots(core, *active);
            let tracked mut spsc_cursor_rest = None;
            let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
            let tracked mut inst_opt: Option<SpscTicketInstance> = None;
            let tracked mut spsc_held_in: Option<SpscHeldFront<T, S>> = None;
            let tracked mut mp_cursor_opt: Option<MpConsumerCursor<T, S>> = None;
            let tracked mut mp_share_holder: Option<ConsumerShare<T, S>> = None;
            let tracked mut mp_held_in: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
            let tracked mut bmp_held_in: Option<UnifiedBmpHeld<T, S, Chunk<T, S>>> = None;
            let ghost mut mp_cursor_before_take: Option<MpConsumerCursor<T, S>> = None;
            let ghost mut mp_held_before_take: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;

            match mode {
                ConsumerMode::Spsc => {
                    let tracked reg = spsc_reg_opt.tracked_unwrap();
                    let tracked mut sa = active.spsc.tracked_take();
                    let tracked held = sa.held.tracked_take();
                    S::spsc_parked_front_claim_facts(
                        cur_slots, reg.id(), reader.unwrap()@.claim.unwrap(), after_sel, held.front,
                    );
                    spsc_held_in = Some(held);
                    if !core.configuration().bounded_mode() {
                        let tracked ConsumerCursor {
                            head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                        } = sa.cursor.tracked_take();
                        ThreadView::contains_trans(after_sel, c_seen, share.resource().initialized_at());
                        rmeta_opt = Some(rmeta);
                        inst_opt = Some(instance.clone());
                        spsc_cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
                    }
                }
                ConsumerMode::LiveMp => {
                    let tracked MpActiveFront { mut cursor, held } = active.mp.tracked_take();
                    let tracked sh = cursor.share.tracked_take();
                    mp_cursor_before_take = Some(cursor);
                    mp_held_before_take = held;
                    mp_share_holder = Some(sh);
                    mp_cursor_opt = Some(cursor);
                    mp_held_in = held;
                }
                ConsumerMode::BoundedMp => {
                    ThreadView::contains_trans(
                        after_sel, start_view, core.initial_allocation_view().unwrap(),
                    );
                    bmp_held_in = Some(active.bmp_held.tracked_take());
                }
            }
        }
        let (item, _take_out) = {
            proof_decl! {
                let tracked spsc_share_ref: Option<&Frac<ChunkLease<T, S>>> =
                    if mode is Spsc && !core.configuration().bounded_mode() {
                        Some(&spsc_cursor_rest.tracked_borrow().1)
                    } else {
                        None
                    };
                let tracked mp_share_ref: Option<&ConsumerShare<T, S>> =
                    if mode is LiveMp && !core.configuration().bounded_mode() {
                        Some(mp_share_holder.tracked_borrow())
                    } else {
                        None
                    };
            }
            // SAFETY: `chunk_ptr` is the live current head chunk.
            let slot = unsafe {
                proof_with! { Tracked(spsc_share_ref), Tracked(mp_share_ref), Tracked(&*view) }
                core.borrow_unified_slot(chunk_ptr, idx)
            };
            // SAFETY: The sole consumer owns the claimed front slot.
            verus_exec_expr! { unsafe {
                slot.take_poll_unified::<Chunk<T, S>>(
                    Ghost(mode),
                    Tracked(spsc_inv),
                    Tracked(mp_inv),
                    Tracked(bmp_inv),
                    Tracked(spsc_shared_opt),
                    Tracked(spsc_reg_opt),
                    Tracked(bmp_access),
                    Tracked(&mut *reader),
                    Tracked(&mut rmeta_opt),
                    Tracked(inst_opt),
                    Tracked(spsc_held_in),
                    Tracked(&mut mp_cursor_opt),
                    Tracked(mp_held_in),
                    Tracked(bmp_held_in),
                    Tracked(&mut *view),
                    Ghost(cur_slots),
                )
            } }
        };
        proof! {
            ThreadView::contains_trans(view@, after_sel, start_view);
            let tracked take_out = _take_out.get();
            match mode {
                ConsumerMode::Spsc => {
                    let tracked cursor_out = if !core.configuration().bounded_mode() {
                        let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                            spsc_cursor_rest.tracked_unwrap();
                        let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                        let tracked next_c = ConsumerCursor {
                            head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                        };
                        let tracked proto = core.borrow_growing_protocol();
                        next_c.valid_later(proto.consumer_park.constant(), after_sel, view@);
                        Some(next_c)
                    } else {
                        ThreadView::contains_trans(view@, after_sel, core.initial_allocation_view().unwrap());
                        None
                    };
                    active.spsc = Some(SpscActiveFront { cursor: cursor_out, held: None });
                    let tracked cl = take_out.spsc.tracked_unwrap();
                    assert(cl.registry() == core.spsc_registry_id());
                    assert(cl.record().ticket == orig_pub + cur_total as int);
                    claims.tracked_insert(cur_total as int, cl);
                }
                ConsumerMode::LiveMp => {
                    let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                    let tracked sh = mp_share_holder.tracked_unwrap();
                    cur.share = Some(sh);
                    mp_cursor_restore_active_after_consume(
                        core, mp_cursor_before_take.unwrap(), mp_held_before_take, cur, sh, after_sel, view@,
                    );
                    active.mp = Some(MpActiveFront { cursor: cur, held: None });
                    let tracked rcpt = take_out.mp.tracked_unwrap();
                    mp_receipts.tracked_insert(cur_total as int, rcpt);
                }
                ConsumerMode::BoundedMp => {
                    active.bmp_held = None;
                }
            }
        }
        *head = {
            proof_with! { Tracked(&mut *head_cursor) }
            QueueWord::sc_advance::<true>(*head)
        };
        *total = {
            proof_with! { Tracked(&mut *head_cursor) }
            QueueWord::sc_accept(*total)
        };
        proof_decl! {
            let ghost cons_before = *consume;
            let ghost item_val = item;
        }
        consume(item);
        proof! {
            assert(item_val == peeked_item);
            assert(*stop_witness == item_val && call_ensures(stop_before, (stop_witness,), false));
            assert(call_ensures(cons_before, (item_val,), ()));
        }
        (
            true,
            verus_exec_expr! { Ghost(DrainStep::Consumed { cons_s0: stop_before, cons_item: item_val, cons_s1: stop_after, cons_c0: cons_before, cons_c1: *consume }) },
            verus_exec_expr! { Tracked(None) },
        )
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ScTransferStep<T, S> for Core<T, S> {
    #[inline(always)]
    #[allow(
        clippy::unnecessary_unwrap,
        reason = "avoid guarded enum-move resolution assume in VIR"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn sc_transfer_step<K: Sink<T>, I: FnMut(&T)>(
        core: &Core<T, S>,
        sink: &mut K,
        inspect: &mut I,
        head: &mut i64,
        total: &mut u64,
        _limit: u64,
        _head_cursor: Tracked<&mut SpscHeadCursor>,
        _active: Tracked<&mut UnifiedActiveFront<T, S>>,
        _reader: Tracked<&mut Option<PhysicalReader>>,
        _view: Tracked<&mut ViewSeen>,
        _claims: Tracked<&mut Map<int, SpscClaimed<S>>>,
        _mp_receipts: Tracked<&mut Map<int, ErasedPubReceipt<T>>>,
        _orig_published: Ghost<int>,
    ) -> TransferStepResult<T, I> {
        proof_decl! {
            let tracked head_cursor = _head_cursor.get();
            let tracked active = _active.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked claims = _claims.get();
            let tracked mp_receipts = _mp_receipts.get();
            let ghost orig_pub = _orig_published@;
            let ghost start_view = view@;
            let ghost cur_total = *total;
            let ghost orig_sink = *sink;
            core.expose_consumer_mode();
            let ghost mode = core.consumer_mode();
            let tracked (spsc_inv, mp_inv, _, _, spsc_shared_opt, spsc_reg_opt) = core.borrow_unified_invs();
            let tracked sel_empty;
        }
        let Some((chunk_ptr, idx)) = (unsafe {
            proof_with! {
                Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view), Ghost(true)
                => Tracked(sel_empty)
            }
            core.sc_slot_select(*head)
        }) else {
            proof! { sink.sink_ready_later(start_view, view@); }
            return (
                false,
                verus_exec_expr! { Ghost(TransferStep::Empty) },
                verus_exec_expr! { Ghost(None) },
                verus_exec_expr! { Tracked(sel_empty) },
            );
        };
        proof_decl! {
            let ghost ins_before = *inspect;
            let ghost peeked_item: T;
            let ghost ins_witness: &T;
        }
        {
            proof_decl! {
                let ghost cur_slots = unified_active_slots(core, *active);
                let tracked active_ref = &*active;
                let tracked view_ref = &*view;
                let tracked spsc_share_ref: Option<&Frac<ChunkLease<T, S>>> =
                    if mode is Spsc && !core.configuration().bounded_mode() {
                        let tracked c = active_ref.spsc.tracked_borrow().cursor.tracked_borrow();
                        ThreadView::contains_trans(view_ref@, c.seen, c.share.resource().initialized_at());
                        Some(&c.share)
                    } else {
                        None
                    };
                let tracked mp_share_ref: Option<&ConsumerShare<T, S>> =
                    if mode is LiveMp && !core.configuration().bounded_mode() {
                        Some(active_ref.mp.tracked_borrow().cursor.share.tracked_borrow())
                    } else {
                        None
                    };
            }
            // SAFETY: `chunk_ptr` is the live current head chunk.
            let slot = unsafe {
                proof_with! { Tracked(spsc_share_ref), Tracked(mp_share_ref), Tracked(view_ref) }
                core.borrow_unified_slot(chunk_ptr, idx)
            };
            proof_decl! {
                let tracked (readable_ref, word_loan_ref): (
                    &S::FrontReadable,
                    Option<&AtomicPointsTo<S::MarkerWord>>,
                ) = match mode {
                    ConsumerMode::Spsc => {
                        let tracked (_, reg) = core.borrow_spsc_invariant();
                        let tracked hf = active_ref.spsc.tracked_borrow().held.tracked_borrow();
                        S::spsc_parked_front_claim_facts(
                            cur_slots, reg.id(), reader.unwrap()@.claim.unwrap(), view_ref@, hf.front,
                        );
                        let tracked wl: Option<&AtomicPointsTo<S::MarkerWord>> = match &hf.word_loan {
                            Some(w) => if w.bounded.is_some() {
                                Some(w.bounded.tracked_borrow().borrow_point())
                            } else {
                                Some(w.growing.tracked_borrow())
                            },
                            None => None,
                        };
                        S::front_readable_matches_implies_valid(
                            slot, hf.front.readable, hf.front.point, hf.front.message,
                            S::item(hf.front.claim.record().payload),
                            match wl { Some(pt) => Some(*pt), None => None },
                            view_ref@,
                        );
                        (&hf.front.readable, wl)
                    }
                    ConsumerMode::LiveMp => {
                        let tracked h = active_ref.mp.tracked_borrow().held.tracked_borrow();
                        h.meta.point.get_timestamp_monotonic(view_ref@, h.meta.seen);
                        ThreadView::contains_trans(view_ref@, h.meta.seen, h.meta.msg.message);
                        let tracked wl: Option<&AtomicPointsTo<S::MarkerWord>> = match &h.word_loan {
                            Some(pt) => Some(pt),
                            None => None,
                        };
                        S::front_readable_matches_implies_valid(
                            slot, h.readable, h.meta.point, h.meta.msg, h.meta.item,
                            match wl { Some(pt) => Some(*pt), None => None },
                            view_ref@,
                        );
                        (&h.readable, wl)
                    }
                    ConsumerMode::BoundedMp => {
                        assert(false);
                        proof_from_false()
                    }
                };
            }
            // SAFETY: `readable_ref`, `word_loan_ref`, and `view_ref` stay live through `inspect`.
            let item_ref = verus_exec_expr! { unsafe {
                slot.peek_front_readable(
                    Tracked(readable_ref), Tracked(word_loan_ref), Tracked(view_ref),
                )
            } };
            proof! { peeked_item = *item_ref; }
            inspect(item_ref);
            proof! {
                ins_witness = item_ref;
                assert(*inspect == ins_before);
                assert(*ins_witness == peeked_item);
                assert(call_ensures(ins_before, (ins_witness,), ()));
            }
        }
        proof_decl! {
            let ghost ins_entry = (ins_before, peeked_item, *inspect);
            let tracked restore_credit = create_open_invariant_credit();
            let ghost before_release = view@;
            core.release_unified_peek_loan(&mut *active, &mut *reader, &mut *view, restore_credit, false);
            ThreadView::contains_trans(view@, before_release, start_view);
            let ghost after_sel = view@;
            let ghost cur_slots = unified_active_slots(core, *active);
            let tracked mut spsc_cursor_rest = None;
            let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
            let tracked mut inst_take: Option<SpscTicketInstance> = None;
            let tracked mut inst_finish: Option<SpscTicketInstance> = None;
            let tracked mut spsc_held_in: Option<SpscHeldFront<T, S>> = None;
            let tracked mut mp_cursor_opt: Option<MpConsumerCursor<T, S>> = None;
            let tracked mut mp_share_holder: Option<ConsumerShare<T, S>> = None;
            let tracked mut mp_held_in: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
            let ghost mut mp_cursor_before_take: Option<MpConsumerCursor<T, S>> = None;
            let ghost mut mp_held_before_take: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;

            match mode {
                ConsumerMode::Spsc => {
                    let tracked reg = spsc_reg_opt.tracked_unwrap();
                    let tracked mut sa = active.spsc.tracked_take();
                    let tracked held = sa.held.tracked_take();
                    S::spsc_parked_front_claim_facts(
                        cur_slots, reg.id(), reader.unwrap()@.claim.unwrap(), after_sel, held.front,
                    );
                    spsc_held_in = Some(held);
                    if !core.configuration().bounded_mode() {
                        let tracked ConsumerCursor {
                            head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                        } = sa.cursor.tracked_take();
                        ThreadView::contains_trans(after_sel, c_seen, share.resource().initialized_at());
                        rmeta_opt = Some(rmeta);
                        inst_take = Some(instance.clone());
                        inst_finish = Some(instance.clone());
                        spsc_cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
                    }
                }
                ConsumerMode::LiveMp => {
                    let tracked MpActiveFront { mut cursor, held } = active.mp.tracked_take();
                    let tracked sh = cursor.share.tracked_take();
                    mp_cursor_before_take = Some(cursor);
                    mp_held_before_take = held;
                    mp_share_holder = Some(sh);
                    mp_cursor_opt = Some(cursor);
                    mp_held_in = held;
                }
                ConsumerMode::BoundedMp => {
                    assert(false);
                }
            }
        }
        let (item, _taken_out) = {
            proof_decl! {
                let tracked spsc_share_ref: Option<&Frac<ChunkLease<T, S>>> =
                    if mode is Spsc && !core.configuration().bounded_mode() {
                        Some(&spsc_cursor_rest.tracked_borrow().1)
                    } else {
                        None
                    };
                let tracked mp_share_ref: Option<&ConsumerShare<T, S>> =
                    if mode is LiveMp && !core.configuration().bounded_mode() {
                        Some(mp_share_holder.tracked_borrow())
                    } else {
                        None
                    };
            }
            // SAFETY: `chunk_ptr` is the live current head chunk.
            let slot = unsafe {
                proof_with! { Tracked(spsc_share_ref), Tracked(mp_share_ref), Tracked(&*view) }
                core.borrow_unified_slot(chunk_ptr, idx)
            };
            // SAFETY: The sole consumer owns the claimed front slot.
            verus_exec_expr! { unsafe {
                slot.take_transfer_unified::<Chunk<T, S>>(
                    Ghost(mode),
                    Tracked(spsc_inv),
                    Tracked(mp_inv),
                    Tracked(spsc_shared_opt),
                    Tracked(spsc_reg_opt),
                    Tracked(&mut *reader),
                    Tracked(&mut rmeta_opt),
                    Tracked(inst_take),
                    Tracked(spsc_held_in),
                    Tracked(&mut mp_cursor_opt),
                    Tracked(mp_held_in),
                    Tracked(&mut *view),
                    Ghost(cur_slots),
                )
            } }
        };
        proof! {
            assert(item == peeked_item);
            let ghost after_take = view@;
            ThreadView::contains_trans(after_take, after_sel, start_view);
            sink.sink_ready_later(start_view, after_take);
        }
        // Advance before pushing, so a sink that panics has consumed the element and nothing else.
        *head = {
            proof_with! { Tracked(&mut *head_cursor) }
            QueueWord::sc_advance::<true>(*head)
        };
        proof_decl! {
            let ghost before_push = view@;
            assert((_limit - *total) as nat >= 1);
        }
        let pushed = {
            proof_with! { Tracked(&mut *view) }
            sink.push(item)
        };
        #[allow(
            clippy::unnecessary_unwrap,
            reason = "moving the refused item out with `match` leaves a resolved-value assumption in the proof log"
        )]
        if pushed.is_ok() {
            proof_decl! { let ghost after_push = view@; }
            proof! {
                assert(after_push.contains(before_push));
                assert(K::sink_accepted(&orig_sink, sink, peeked_item, before_push, after_push));
                ThreadView::contains_trans(view@, before_push, after_sel);
                ThreadView::contains_trans(view@, after_sel, start_view);
                let tracked taken_out = _taken_out.get();
                match mode {
                    ConsumerMode::Spsc => {
                        let tracked spsc_tk = taken_out.spsc.tracked_unwrap();
                        ThreadView::contains_trans(view@, before_push, spsc_tk.seen);
                        ThreadView::contains_trans(view@, before_push, reader.unwrap()@.seen);
                        let tracked retire_credit = create_open_invariant_credit();
                        let tracked claim = S::retire_spsc_transfer(
                            spsc_shared_opt.tracked_unwrap(),
                            spsc_reg_opt.tracked_unwrap(),
                            reader.tracked_borrow_mut(),
                            &mut rmeta_opt,
                            inst_finish,
                            spsc_tk,
                            retire_credit,
                            cur_slots,
                            view@,
                        );
                        let tracked cursor_out = if !core.configuration().bounded_mode() {
                            let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                                spsc_cursor_rest.tracked_unwrap();
                            let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                            let tracked next_c = ConsumerCursor {
                                head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                            };
                            let tracked proto = core.borrow_growing_protocol();
                            next_c.valid_later(proto.consumer_park.constant(), after_sel, view@);
                            Some(next_c)
                        } else {
                            ThreadView::contains_trans(view@, after_sel, core.initial_allocation_view().unwrap());
                            None
                        };
                        active.spsc = Some(SpscActiveFront { cursor: cursor_out, held: None });
                        claims.tracked_insert(cur_total as int, claim);
                        assert(S::item(claims[cur_total as int].record().payload) == peeked_item);
                    }
                    ConsumerMode::LiveMp => {
                        let tracked mp_tk = taken_out.mp.tracked_unwrap();
                        let ghost tk_idx = mp_tk.meta.index;
                        let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                        ThreadView::contains_trans(view@, before_push, mp_tk.meta.seen);
                        ThreadView::contains_trans(view@, before_push, cur.reader@.floor);
                        let tracked proto = core.borrow_mp_protocol();
                        let tracked retire_credit = create_open_invariant_credit();
                        let tracked rcpt = retire_mp_transfer(
                            proto.shared.borrow(),
                            &mut cur,
                            mp_tk,
                            retire_credit,
                            &cur_slots[tk_idx as int],
                            cur_slots,
                            view@,
                        );
                        let tracked sh = mp_share_holder.tracked_unwrap();
                        cur.share = Some(sh);
                        mp_cursor_restore_active_after_consume(
                            core, mp_cursor_before_take.unwrap(), mp_held_before_take, cur, sh, after_sel, view@,
                        );
                        active.mp = Some(MpActiveFront { cursor: cur, held: None });
                        mp_receipts.tracked_insert(cur_total as int, rcpt);
                        assert(mp_receipts[cur_total as int].1@.3 == peeked_item);
                    }
                    ConsumerMode::BoundedMp => {
                        assert(false);
                    }
                }
                ThreadView::contains_refl(after_push);
                assert(ins_entry.0 == ins_before && ins_entry.2 == *inspect && ins_entry.2 == ins_entry.0);
                assert(exists |v: &T| *v == ins_entry.1 && #[trigger] call_ensures(*old(inspect), (v,), ())) by {
                    assert(*ins_witness == ins_entry.1 && call_ensures(*old(inspect), (ins_witness,), ()));
                };
            }
            *total = {
                proof_with! { Tracked(&mut *head_cursor) }
                QueueWord::sc_accept(*total)
            };
            (
                true,
                verus_exec_expr! { Ghost(TransferStep::Accepted { accepted_before: before_push, accepted_after: after_push }) },
                verus_exec_expr! { Ghost(Some(ins_entry)) },
                verus_exec_expr! { Tracked(None) },
            )
        } else {
            let item = pushed.unwrap_err();
            proof_decl! {
                let ghost after_push = view@;
                let ghost refused_item = item;
                assert(refused_item == peeked_item);
                assert(after_push.contains(before_push));
                assert(K::sink_refused(&orig_sink, sink, refused_item, before_push, after_push));
                ThreadView::contains_trans(after_push, before_push, after_sel);
                let tracked taken_out = _taken_out.get();
                let tracked spsc_tk_opt = taken_out.spsc;
                let tracked mp_tk_opt = taken_out.mp;
                if mode is Spsc {
                    ThreadView::contains_trans(after_push, before_push, spsc_tk_opt.unwrap().seen);
                    ThreadView::contains_trans(after_push, before_push, reader.unwrap()@.seen);
                } else {
                    ThreadView::contains_trans(after_push, before_push, mp_tk_opt.unwrap().meta.seen);
                    ThreadView::contains_trans(after_push, before_push, mp_cursor_opt.unwrap().reader@.floor);
                }
            }
            // Nothing else touches this slot while the head stays put: return the element to it.
            {
                proof_decl! {
                    let tracked spsc_share_ref: Option<&Frac<ChunkLease<T, S>>> =
                        if mode is Spsc && !core.configuration().bounded_mode() {
                            Some(&spsc_cursor_rest.tracked_borrow().1)
                        } else {
                            None
                        };
                    let tracked mp_share_ref: Option<&ConsumerShare<T, S>> =
                        if mode is LiveMp && !core.configuration().bounded_mode() {
                            Some(mp_share_holder.tracked_borrow())
                        } else {
                            None
                        };
                }
                // SAFETY: `chunk_ptr` is the live current head chunk.
                let slot = unsafe {
                    proof_with! { Tracked(spsc_share_ref), Tracked(mp_share_ref), Tracked(&*view) }
                    core.borrow_unified_slot(chunk_ptr, idx)
                };
                // SAFETY: The sole consumer owns the taken front slot.
                verus_exec_expr! { unsafe {
                    slot.republish_transfer_unified::<Chunk<T, S>>(
                        item,
                        Ghost(mode),
                        Tracked(spsc_inv),
                        Tracked(mp_inv),
                        Tracked(spsc_shared_opt),
                        Tracked(spsc_reg_opt),
                        Tracked(&mut *reader),
                        Tracked(&mut rmeta_opt),
                        Tracked(inst_finish),
                        Tracked(spsc_tk_opt),
                        Tracked(&mut mp_cursor_opt),
                        Tracked(mp_tk_opt),
                        Tracked(&mut *view),
                        Ghost(cur_slots),
                    );
                } }
            }
            proof! {
                assert(view@.contains(after_push));
                ThreadView::contains_trans(view@, after_push, before_push);
                ThreadView::contains_trans(view@, before_push, after_sel);
                ThreadView::contains_trans(view@, after_sel, start_view);
                sink.sink_ready_later(after_push, view@);
                match mode {
                    ConsumerMode::Spsc => {
                        let tracked cursor_out = if !core.configuration().bounded_mode() {
                            let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                                spsc_cursor_rest.tracked_unwrap();
                            let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                            let tracked next_c = ConsumerCursor {
                                head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                            };
                            let tracked proto = core.borrow_growing_protocol();
                            next_c.valid_later(proto.consumer_park.constant(), after_sel, view@);
                            Some(next_c)
                        } else {
                            ThreadView::contains_trans(view@, after_sel, core.initial_allocation_view().unwrap());
                            None
                        };
                        active.spsc = Some(SpscActiveFront { cursor: cursor_out, held: None });
                    }
                    ConsumerMode::LiveMp => {
                        let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                        let tracked sh = mp_share_holder.tracked_unwrap();
                        cur.share = Some(sh);
                        mp_cursor_restore_active_after_republish(
                            core, mp_cursor_before_take.unwrap(), mp_held_before_take, cur, sh, after_sel, view@,
                        );
                        active.mp = Some(MpActiveFront { cursor: cur, held: None });
                    }
                    ConsumerMode::BoundedMp => {
                        assert(false);
                    }
                }
                assert(ins_entry.0 == ins_before && ins_entry.2 == *inspect && ins_entry.2 == ins_entry.0);
                assert(exists |v: &T| *v == ins_entry.1 && #[trigger] call_ensures(*old(inspect), (v,), ())) by {
                    assert(*ins_witness == ins_entry.1 && call_ensures(*old(inspect), (ins_witness,), ()));
                };
            }
            *head = {
                proof_with! { Tracked(&mut *head_cursor) }
                QueueWord::sc_restore(*head)
            };
            (
                false,
                verus_exec_expr! { Ghost(TransferStep::Refused { refused_item, refused_before: before_push, refused_after: after_push }) },
                verus_exec_expr! { Ghost(Some(ins_entry)) },
                verus_exec_expr! { Tracked(None) },
            )
        }
    }
}
