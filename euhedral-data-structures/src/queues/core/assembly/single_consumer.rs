// verus: proven
//! Verified single-consumer poll, peek, drain, transfer, and size operations on [`Core`]
//! uniformly across SPSC, live multi-producer, and stationary bounded multi-producer protocols.

use super::super::trusted_drop::{HeadCommit, forget_head_commit};
use super::drain_guard::{self, DrainGuard, Payment};
use super::{Core, SlotStorage, UnifiedActiveFront};
use crate::atomics::padding::padded_get;
use crate::queues::SpscEmptyObs;
use crate::queues::chunk::raw_owner::borrow_raw;
use crate::queues::chunk::spsc_ops_types::{SpscClaimed, SpscHeadCursor};
use crate::queues::chunk::{Chunk, FULL, LINK};
use crate::queues::consumer_reader::PhysicalReader;
use crate::queues::queue::Sink;
use crate::queues::queue::role_types::SpscRollback;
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
use crate::queues::chunk::mp_consumer_window::{
    mp_cursor_borrowed_any, mp_held_entry_valid_later, restore_mp_word_loan, retire_mp_transfer,
};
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
    clone_publication, mp_entry_right_monotonic, publication_budget_bound, visible_at,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::observations::{self, PubReceipt, StartBound};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_mp::{BoundedMpAccess, BoundedMpOptInv};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::entry_markers::MarkerInvariant;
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
use crate::queues::{IdleSize, SizeObservation};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::invariant::create_open_invariant_credit;
#[cfg(verus_keep_ghost)]
use vstd::resource::frac_opt::Frac;

use crate::queues::chunk::live_window_types::PubReceipt as ErasedPubReceipt;
use crate::queues::erased_queue_types::TransferBound;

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
        forall |i: int| 0 <= i < items.len() ==> v0.contains((#[trigger] views[i]).1),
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
    assert forall |i: int, j: int| 0 <= i < j < next_items.len() implies
        (#[trigger] next_views[j]).0.contains((#[trigger] next_views[i]).1) by {
        assert(next_views[i] == views[i]);
        if j < n {
            assert(next_views[j] == views[j]);
        } else {
            assert(next_views[j] == (v0, v1));
        }
    };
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
        forall |i: int| 0 <= i < items.len() ==> v0.contains((#[trigger] views[i]).1),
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
#[verifier::spinoff_prover]
proof fn sc_transfer_step_accepted_proof<T, S: SlotStorage<T>, K: SinkSpec<T>, I: FnMut(&T)>(
    mode: ConsumerMode,
    orig_sink: K,
    prev_sink: K,
    new_sink: K,
    orig_inspect: I,
    prior_items: Seq<T>,
    prior_states: Seq<K>,
    prior_views: Seq<(ThreadView, ThreadView)>,
    new_ins: (I, T, I),
    iter_total: u64,
    total: u64,
    prior_claims: Map<int, SpscClaimed<S>>,
    claims: Map<int, SpscClaimed<S>>,
    prior_mp_receipts: Map<int, PubReceipt<T>>,
    mp_receipts: Map<int, PubReceipt<T>>,
    accepted_before: ThreadView,
    accepted_after: ThreadView,
    iter_view: ThreadView,
    after_view: ThreadView,
)
    requires
        total as int == iter_total as int + 1,
        prior_items.len() == iter_total as int,
        prior_views.len() == iter_total as int,
        after_view.contains(iter_view),
        accepted_before.contains(iter_view),
        after_view.contains(accepted_after),
        forall |i: int| 0 <= i < iter_total as int ==> iter_view.contains((#[trigger] prior_views[i]).1),
        sink_transferred(
            orig_sink,
            prev_sink,
            prior_items,
            TransferTrace { states: prior_states, step_views: prior_views, refused: None },
        ),
        accepted_after.contains(accepted_before),
        K::sink_accepted(
            &prev_sink,
            &new_sink,
            if mode is Spsc {
                S::item(claims[iter_total as int].record().payload)
            } else {
                mp_receipts[iter_total as int].1@.3
            },
            accepted_before,
            accepted_after,
        ),
        forall |i: int| 0 <= i < iter_total as int ==> #[trigger] prior_items[i] == (
            if mode is Spsc {
                S::item(prior_claims[i].record().payload)
            } else {
                prior_mp_receipts[i].1@.3
            }
        ),
        mode is Spsc ==> (forall |i: int| 0 <= i < iter_total as int ==> claims[i] == prior_claims[i]),
        !(mode is Spsc) ==> (forall |i: int| 0 <= i < iter_total as int ==> mp_receipts[i] == prior_mp_receipts[i]),
        new_ins.0 == orig_inspect,
        new_ins.2 == orig_inspect,
        new_ins.1 == (if mode is Spsc {
            S::item(claims[iter_total as int].record().payload)
        } else {
            mp_receipts[iter_total as int].1@.3
        }),
        exists |v: &T| *v == new_ins.1 && #[trigger] call_ensures(orig_inspect, (v,), ()),
    ensures
        ({
            let new_item = new_ins.1;
            let next_states = prior_states.push(new_sink);
            let next_views = prior_views.push((accepted_before, accepted_after));
            let next_items = prior_items.push(new_item);
            &&& sink_transferred(
                orig_sink,
                new_sink,
                next_items,
                TransferTrace { states: next_states, step_views: next_views, refused: None },
            )
            &&& next_views.len() == total as int
            &&& next_items.len() == total as int
            &&& (forall |i: int| 0 <= i < total as int ==>
                after_view.contains((#[trigger] next_views[i]).1))
            &&& (forall |i: int| 0 <= i < total as int ==> #[trigger] next_items[i] == (
                if mode is Spsc {
                    S::item(claims[i].record().payload)
                } else {
                    mp_receipts[i].1@.3
                }
            ))
        }),
{
    let new_item = new_ins.1;
    assert forall |i: int| 0 <= i < prior_items.len() implies
        accepted_before.contains((#[trigger] prior_views[i]).1) by {
        ThreadView::contains_trans(accepted_before, iter_view, prior_views[i].1);
    };
    extend_sink_transferred_accepted(
        orig_sink, prev_sink, new_sink,
        prior_items, prior_states, prior_views,
        new_item, accepted_before, accepted_after,
    );
    let next_views = prior_views.push((accepted_before, accepted_after));
    let next_items = prior_items.push(new_item);
    assert forall |i: int| 0 <= i < total as int implies
        after_view.contains((#[trigger] next_views[i]).1) by {
        if i < iter_total as int {
            assert(next_views[i] == prior_views[i]);
            ThreadView::contains_trans(after_view, iter_view, prior_views[i].1);
        }
    };
    assert forall |i: int| 0 <= i < total as int implies #[trigger] next_items[i] == (
        if mode is Spsc {
            S::item(claims[i].record().payload)
        } else {
            mp_receipts[i].1@.3
        }
    ) by {
        if i < iter_total as int {
            assert(next_items[i] == prior_items[i]);
            if mode is Spsc {
                assert(claims[i] == prior_claims[i]);
            } else {
                assert(mp_receipts[i] == prior_mp_receipts[i]);
            }
        }
    };
}

#[cfg(verus_keep_ghost)]
#[verifier::spinoff_prover]
proof fn sc_transfer_post_views_proof<T, S: SlotStorage<T>>(
    mode: ConsumerMode,
    total: u64,
    orig_view: ThreadView,
    before_finish: ThreadView,
    after_view: ThreadView,
    trace_items: Seq<T>,
    trace_views: Seq<(ThreadView, ThreadView)>,
    trace_refused: Option<(T, ThreadView, ThreadView)>,
    empty_obs: Option<EmptyObservation>,
    claims: Map<int, SpscClaimed<S>>,
    mp_receipts: Map<int, PubReceipt<T>>,
)
    requires
        after_view.contains(before_finish),
        before_finish.contains(orig_view),
        trace_items.len() == total as int,
        trace_views.len() == total as int,
        forall |i: int| 0 <= i < total as int ==> #[trigger] trace_items[i] == (
            if mode is Spsc {
                S::item(claims[i].record().payload)
            } else {
                mp_receipts[i].1@.3
            }
        ),
        forall |i: int| 0 <= i < total as int ==> before_finish.contains((#[trigger] trace_views[i]).1),
        trace_refused matches Some((_, _, rv1)) ==> before_finish.contains(rv1),
        empty_obs matches Some(e) ==> before_finish.contains(e.observed_from()),
    ensures
        after_view.contains(orig_view),
        trace_items =~= Seq::new(total as nat, |i: int|
            if mode is Spsc {
                S::item(claims[i].record().payload)
            } else {
                mp_receipts[i].1@.3
            }
        ),
        forall |i: int| 0 <= i < total as int ==> after_view.contains((#[trigger] trace_views[i]).1),
        trace_refused matches Some((_, _, rv1)) ==> after_view.contains(rv1),
        empty_obs matches Some(e) ==> after_view.contains(e.observed_from()),
{
    ThreadView::contains_trans(after_view, before_finish, orig_view);
    assert forall |i: int| 0 <= i < total as int implies
        after_view.contains((#[trigger] trace_views[i]).1) by {
        ThreadView::contains_trans(after_view, before_finish, trace_views[i].1);
    };
    if let Some((_, _, rv1)) = trace_refused {
        ThreadView::contains_trans(after_view, before_finish, rv1);
    }
    if let Some(e) = empty_obs {
        ThreadView::contains_trans(after_view, before_finish, e.observed_from());
    }
}

#[cfg(verus_keep_ghost)]
#[verifier::opaque]
spec fn transfer_inspections<T, I: FnMut(&T)>(
    inspect: I,
    inspected: Seq<(I, T, I)>,
    items: Seq<T>,
    refused: Option<(T, ThreadView, ThreadView)>,
) -> bool {
    &&& inspected.len() == items.len() + if refused.is_some() { 1int } else { 0int }
    &&& forall |i: int| 0 <= i < inspected.len() ==> {
        let ins = #[trigger] inspected[i];
        &&& ins.0 == if i == 0 { inspect } else { inspected[i - 1].2 }
        &&& ins.0 == inspect
        &&& ins.2 == inspect
        &&& (i < items.len() ==> ins.1 == items[i])
        &&& (i == items.len() ==> (refused matches Some((ri, _, _)) && ins.1 == ri))
    }
}

#[cfg(verus_keep_ghost)]
proof fn start_transfer_inspections<T, I: FnMut(&T)>(inspect: I)
    ensures transfer_inspections::<T, I>(inspect, Seq::empty(), Seq::empty(), None),
{
    reveal(transfer_inspections);
}

#[cfg(verus_keep_ghost)]
#[verifier::spinoff_prover]
proof fn extend_inspected_trace<T, I: FnMut(&T)>(
    inspect: I,
    prior: Seq<(I, T, I)>,
    next: (I, T, I),
    items: Seq<T>,
    refused: Option<(T, ThreadView, ThreadView)>,
)
    requires
        transfer_inspections(inspect, prior, items, None),
        forall |i: int| 0 <= i < prior.len() ==> {
            let ins = #[trigger] prior[i];
            call_ensures(ins.0, (&ins.1,), ())
        },
        next.0 == inspect,
        next.2 == inspect,
        exists |v: &T| *v == next.1 && #[trigger] call_ensures(inspect, (v,), ()),
        refused matches Some((item, _, _)) ==> item == next.1,
    ensures
        transfer_inspections(
            inspect, prior.push(next), if refused.is_some() { items } else { items.push(next.1) }, refused,
        ),
        ({
            let inspected = prior.push(next);
            forall |i: int| 0 <= i < inspected.len() ==> {
                let ins = #[trigger] inspected[i];
                call_ensures(ins.0, (&ins.1,), ())
            }
        }),
{
    reveal(transfer_inspections);
    let inspected = prior.push(next);
    let accepted = if refused.is_some() { items } else { items.push(next.1) };
    assert forall |i: int| 0 <= i < inspected.len() implies ({
        let ins = #[trigger] inspected[i];
        &&& ins.0 == if i == 0 { inspect } else { inspected[i - 1].2 }
        &&& ins.0 == inspect
        &&& ins.2 == inspect
        &&& call_ensures(ins.0, (&ins.1,), ())
        &&& (i < accepted.len() ==> ins.1 == accepted[i])
        &&& (i == accepted.len() ==> (refused matches Some((ri, _, _)) && ins.1 == ri))
    }) by {
        if i > 0 {
            assert(inspected[i - 1] == prior[i - 1]);
        }
        if i < prior.len() {
            assert(inspected[i] == prior[i]);
            assert(accepted[i] == items[i]);
        } else {
            assert(i == prior.len());
            assert(inspected[i] == next);
            let v = choose |v: &T| *v == next.1 && #[trigger] call_ensures(inspect, (v,), ());
            assert(v == &inspected[i].1);
        }
    };
}

#[cfg(verus_keep_ghost)]
pub(in crate::queues) open spec fn inspected_prefix<T, S: SlotStorage<T>, I: FnMut(&T)>(
    mode: ConsumerMode,
    total: u64,
    inspect: I,
    inspected: Seq<(I, T, I)>,
    refused: Option<(T, ThreadView, ThreadView)>,
    claims: Map<int, SpscClaimed<S>>,
    receipts: Map<int, PubReceipt<T>>,
) -> bool {
    forall |i: int| 0 <= i < inspected.len() ==> {
        let ins = #[trigger] inspected[i];
        &&& ins.0 == if i == 0 { inspect } else { inspected[i - 1].2 }
        &&& ins.0 == inspect
        &&& ins.2 == inspect
        &&& (i < total as int ==> ins.1 == (if mode is Spsc {
            S::item(claims[i].record().payload)
        } else {
            receipts[i].1@.3
        }))
        &&& (i == total as int ==> (refused matches Some((ri, _, _)) && ins.1 == ri))
    }
}

// Match the accepted inspection prefix against the authenticated dequeue
// records once. The optional final inspection belongs to the refused item.
#[cfg(verus_keep_ghost)]
#[verifier::spinoff_prover]
proof fn finish_transfer_inspections<T, S: SlotStorage<T>, I: FnMut(&T)>(
    mode: ConsumerMode,
    total: u64,
    inspect: I,
    inspected: Seq<(I, T, I)>,
    items: Seq<T>,
    refused: Option<(T, ThreadView, ThreadView)>,
    claims: Map<int, SpscClaimed<S>>,
    receipts: Map<int, PubReceipt<T>>,
)
    requires
        transfer_inspections(inspect, inspected, items, refused),
        items =~= Seq::new(total as nat, |i: int|
            if mode is Spsc { S::item(claims[i].record().payload) } else { receipts[i].1@.3 }
        ),
    ensures
        inspected.len() == total as int + (if refused.is_some() { 1int } else { 0int }),
        inspected_prefix::<T, S, I>(mode, total, inspect, inspected, refused, claims, receipts),
{
    reveal(transfer_inspections);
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
type DrainAttemptResult<T, F, G> = (u8, Ghost<DrainStep<T, F, G>>, Tracked<Option<SpscEmptyObs>>);
type PeekWithAttemptResult<T, R, F> = (Option<Result<R, F>>, Option<F>, Ghost<Option<T>>, Tracked<Option<SpscEmptyObs>>);
type TransferStepResult<T, I> = (
    bool,
    Ghost<TransferStep<T>>,
    Ghost<Option<(I, T, I)>>,
    Tracked<Option<SpscEmptyObs>>,
);
type TransferAttemptResult<T, I> = (
    u8,
    Ghost<TransferStep<T>>,
    Ghost<Option<(I, T, I)>>,
    Tracked<Option<SpscEmptyObs>>,
);

type PollAttemptResult<T, S> = (
    u8,
    Option<T>,
    Tracked<Option<SpscClaimed<S>>>,
    Tracked<Option<SpscEmptyObs>>,
    Tracked<Option<ErasedPubReceipt<T>>>,
);

/// Single fused observe-and-take poll attempt kept in a `verus!` trait so `sc_poll` keeps the
/// resolved `&S` pointer live across the Acquire load without a loop attribute.
trait ScPollSlotAttempt<T, S: SlotStorage<T>> {
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn sc_poll_slot_attempt(
        core: &Core<T, S>,
        head: i64,
        Tracked(active): Tracked<&mut UnifiedActiveFront<T, S>>,
        Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(orig_pub): Ghost<int>,
        Ghost(crossed): Ghost<bool>,
    ) -> (res: PollAttemptResult<T, S>)
        requires
            0 <= orig_pub,
            0 <= core.slot_index(head) < core.ring_layout().slots(),
            core.slot_index(head) == orig_pub % (core.ring_layout().slots() as int),
            represents(head, 2 * orig_pub),
            unified_consumer_active(core, *old(active), *old(reader), old(view)@, false),
            unified_front_ticket(core, *old(active), *old(reader)) == orig_pub,
            core.consumer_mode() is Spsc ==> old(reader).unwrap()@.published == orig_pub,
            core.consumer_mode() is LiveMp ==>
                old(active).mp.unwrap().cursor.head_tok@.head_pos == 2 * orig_pub,
            core.consumer_mode() is BoundedMp ==> {
                &&& old(active).bmp_held.is_none()
                &&& old(reader).unwrap()@.at_published_head()
                &&& core.initial_allocation_view() matches Some(a) && old(view)@.contains(a)
            },
            crossed ==> {
                &&& !core.configuration().bounded_mode()
                &&& !(core.consumer_mode() is BoundedMp)
                &&& !unified_held_some(core, *old(active))
                &&& (core.consumer_mode() is Spsc ==> (
                    old(active).spsc.unwrap().cursor matches Some(c)
                    && c.rmeta@.life_key.first == orig_pub
                ))
                &&& (core.consumer_mode() is LiveMp ==> (
                    old(active).mp.unwrap().cursor.gen_receipt.1@.1.key.first == orig_pub
                ))
            },
        ensures
            final(view)@.contains(old(view)@),
            unified_consumer_active(core, *final(active), *final(reader), final(view)@, false),
            res.0 == 0u8 || res.0 == 1u8 || res.0 == 2u8,
            crossed ==> res.0 != 0u8,
            core.consumer_mode() is BoundedMp ==> res.0 != 0u8,
            unified_front_ready(core, *old(active), *old(reader)) ==> res.0 == 1u8,
            core.consumer_mode() is LiveMp
                && old(active).mp.unwrap().cursor.visible_front(core.mp_live_shared().constant(), old(view)@)
                ==> res.0 == 1u8 || (res.0 == 0u8
                    && final(active).mp.unwrap().cursor.visible_front(core.mp_live_shared().constant(), final(view)@)),
            core.consumer_mode() is LiveMp && res.0 == 2u8 ==> {
                let cursor = final(active).mp.unwrap().cursor;
                &&& cursor.vacancy matches Some(read)
                &&& read.observed(core.mp_live_shared().constant())
                &&& read.position() == orig_pub
                &&& read.observed_from() == old(view)@
                &&& read.observed_at() == final(view)@
            },
            (res.0 == 1u8) == res.1.is_some(),
            res.0 == 0u8 ==> {
                &&& !core.configuration().bounded_mode()
                &&& !(core.consumer_mode() is BoundedMp)
                &&& !unified_front_ready(core, *old(active), *old(reader))
                &&& !unified_held_some(core, *final(active))
                &&& !unified_front_ready(core, *final(active), *final(reader))
                &&& res.2@.is_none()
                &&& res.3@.is_none()
                &&& res.4@.is_none()
                &&& unified_front_ticket(core, *final(active), *final(reader)) == orig_pub
                &&& (core.consumer_mode() is Spsc ==> {
                    let fr = final(reader).unwrap();
                    let or = old(reader).unwrap();
                    &&& fr.id() == or.id()
                    &&& fr@.published == orig_pub
                    &&& fr@.published == spsc_front_ticket(fr)
                    &&& fr@.ticket == or@.ticket
                    &&& fr@.claim == or@.claim
                    &&& fr@.republished == or@.republished
                    &&& final(active).spsc.unwrap().held.is_none()
                    &&& final(active).spsc.unwrap().cursor matches Some(c)
                    &&& c.rmeta@.life_key.first == orig_pub
                })
                &&& (core.consumer_mode() is LiveMp ==> {
                    let fc = final(active).mp.unwrap().cursor;
                    &&& *final(reader) == *old(reader)
                    &&& fc.head_tok@.gen_consumed == orig_pub
                    &&& fc.head_tok@.head_pos == 2 * orig_pub
                    &&& fc.gen_receipt.1@.1.key.first == orig_pub
                    &&& final(active).mp.unwrap().held.is_none()
                })
            },
            res.0 == 1u8 ==> {
                &&& !unified_held_some(core, *final(active))
                &&& !unified_front_ready(core, *final(active), *final(reader))
                &&& res.3@.is_none()
                &&& (core.consumer_mode() is Spsc) == res.2@.is_some()
                &&& (core.consumer_mode() is LiveMp) == res.4@.is_some()
                &&& unified_front_ticket(core, *final(active), *final(reader)) == orig_pub + 1
                &&& (core.consumer_mode() is Spsc ==> {
                    let fr = final(reader).unwrap();
                    &&& fr.id() == old(reader).unwrap().id()
                    &&& !fr@.claimed()
                    &&& !fr@.republished
                    &&& fr@.published == orig_pub
                    &&& fr@.ticket == orig_pub + 1
                    &&& res.2@ matches Some(c)
                    &&& c.registry() == core.spsc_registry_id()
                    &&& c.record().ticket == orig_pub
                    &&& final(view)@.contains(c.record().message.message)
                    &&& S::item(c.record().payload) == res.1.unwrap()
                })
                &&& (core.consumer_mode() is LiveMp ==> {
                    let key = core.mp_live_shared().constant();
                    let fc = final(active).mp.unwrap().cursor;
                    &&& *final(reader) == *old(reader)
                    &&& fc.head_tok@.gen_consumed == orig_pub + 1
                    &&& fc.head_tok@.head_pos == 2 * orig_pub
                    &&& res.4@ matches Some(rcpt)
                        && observations::pub_issued(rcpt, key.pub_log)
                        && final(view)@.contains(rcpt.1@.4)
                        && rcpt.1@.0 == orig_pub
                        && rcpt.1@.3 == res.1.unwrap()
                })
                &&& (core.consumer_mode() is BoundedMp ==> {
                    let fr = final(reader).unwrap();
                    &&& fr.id() == old(reader).unwrap().id()
                    &&& fr@.published == orig_pub
                    &&& fr@.ticket == orig_pub + 1
                })
            },
            res.0 == 2u8 ==> {
                &&& !unified_held_some(core, *final(active))
                &&& !unified_front_ready(core, *final(active), *final(reader))
                &&& res.2@.is_none()
                &&& res.4@.is_none()
                &&& (core.consumer_mode() is Spsc) == res.3@.is_some()
                &&& unified_front_ticket(core, *final(active), *final(reader)) == orig_pub
                &&& (core.consumer_mode() is Spsc ==> {
                    let fr = final(reader).unwrap();
                    &&& fr.id() == old(reader).unwrap().id()
                    &&& !fr@.claimed()
                    &&& !fr@.republished
                    &&& fr@.published == orig_pub
                    &&& fr@.published == spsc_front_ticket(fr)
                    &&& res.3@ matches Some(e)
                        && e.registry() == core.spsc_registry_id()
                        && e.ticket() == orig_pub
                        && e.observed_from().contains(old(view)@)
                        && final(view)@.contains(e.observed_from())
                })
                &&& (core.consumer_mode() is LiveMp ==> {
                    let fc = final(active).mp.unwrap().cursor;
                    &&& *final(reader) == *old(reader)
                    &&& fc.head_tok@.gen_consumed == orig_pub
                    &&& fc.head_tok@.head_pos == 2 * orig_pub
                })
                &&& (core.consumer_mode() is BoundedMp ==> {
                    let fr = final(reader).unwrap();
                    &&& fr.id() == old(reader).unwrap().id()
                    &&& fr@.at_published_head()
                    &&& fr@.published == orig_pub
                })
            },
        opens_invariants any;
}

/// Single fused observe-and-peek-callback attempt kept in a `verus!` trait so `sc_peek_with` keeps
/// the resolved `&S` pointer live across the Acquire load and restores the peek loan on exit.
trait ScPeekWithAttempt<T, S: SlotStorage<T>> {
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn sc_peek_with_attempt<R, F: FnOnce(&T) -> R>(
        core: &Core<T, S>,
        head: i64,
        look: F,
        Tracked(active): Tracked<&mut UnifiedActiveFront<T, S>>,
        Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(orig_pub): Ghost<int>,
        Ghost(crossed): Ghost<bool>,
    ) -> (res: PeekWithAttemptResult<T, R, F>)
        requires
            0 <= orig_pub,
            0 <= core.slot_index(head) < core.ring_layout().slots(),
            core.slot_index(head) == orig_pub % (core.ring_layout().slots() as int),
            represents(head, 2 * orig_pub),
            unified_consumer_active(core, *old(active), *old(reader), old(view)@, false),
            unified_front_ticket(core, *old(active), *old(reader)) == orig_pub,
            forall |x: &T| #[trigger] call_requires(look, (x,)),
            core.consumer_mode() is Spsc ==> old(reader).unwrap()@.published == orig_pub,
            core.consumer_mode() is LiveMp ==>
                old(active).mp.unwrap().cursor.head_tok@.head_pos == 2 * orig_pub,
            core.consumer_mode() is BoundedMp ==> {
                &&& old(active).bmp_held.is_none()
                &&& old(reader).unwrap()@.at_published_head()
                &&& core.initial_allocation_view() matches Some(a) && old(view)@.contains(a)
            },
            crossed ==> {
                &&& !core.configuration().bounded_mode()
                &&& !(core.consumer_mode() is BoundedMp)
                &&& !unified_held_some(core, *old(active))
                &&& (core.consumer_mode() is Spsc ==> (
                    old(active).spsc.unwrap().cursor matches Some(c)
                    && c.rmeta@.life_key.first == orig_pub
                ))
                &&& (core.consumer_mode() is LiveMp ==> (
                    old(active).mp.unwrap().cursor.gen_receipt.1@.1.key.first == orig_pub
                ))
            },
        ensures
            final(view)@.contains(old(view)@),
            unified_consumer_active(core, *final(active), *final(reader), final(view)@, false),
            unified_front_ticket(core, *final(active), *final(reader)) == orig_pub,
            crossed ==> res.0.is_some(),
            core.consumer_mode() is BoundedMp ==> res.0.is_some(),
            core.consumer_mode() is LiveMp ==> {
                let cur = old(active).mp.unwrap().cursor;
                let key = core.mp_live_shared().constant();
                &&& (cur.visible_front(key, old(view)@) ==>
                    (res.0 matches Some(Ok(_))) || (res.0.is_none()
                        && final(active).mp.unwrap().cursor.visible_front(key, final(view)@)))
                &&& (res.0 matches Some(Ok(_)) ==> final(active).mp.unwrap().held matches Some(h)
                    && res.2@ == Some(h.meta.item)
                    && h.meta.pos == orig_pub
                    && observations::pub_issued(h.meta.receipt, key.pub_log)
                    && final(view)@.contains(h.meta.receipt.1@.4)
                    && h.meta.receipt.1@.0 == orig_pub
                    && h.meta.receipt.1@.3 == h.meta.item)
            },
            core.consumer_mode() is Spsc && (res.0 matches Some(Ok(_))) ==> {
                &&& final(active).spsc.unwrap().held matches Some(hf)
                &&& res.2@ == Some(S::item(hf.front.claim.record().payload))
                &&& hf.front.claim.registry() == core.spsc_registry_id()
                &&& hf.front.claim.record().ticket == orig_pub
                &&& final(view)@.contains(hf.front.claim.record().message.message)
            },
            core.consumer_mode() is Spsc && (res.0 matches Some(Err(_))) ==> {
                &&& res.3@ matches Some(e)
                &&& e.registry() == core.spsc_registry_id()
                &&& e.ticket() == orig_pub
                &&& e.observed_from().contains(old(view)@)
                &&& final(view)@.contains(e.observed_from())
            },
            core.consumer_mode() is LiveMp && (res.0 matches Some(Err(_))) ==> {
                let cursor = final(active).mp.unwrap().cursor;
                &&& cursor.vacancy matches Some(read)
                &&& read.observed(core.mp_live_shared().constant())
                &&& read.position() == orig_pub
                &&& read.observed_from() == old(view)@
                &&& read.observed_at() == final(view)@
            },
            res.0.is_none() == res.1.is_some(),
            core.consumer_mode() is Spsc ==> {
                let fr = final(reader).unwrap();
                &&& fr.id() == old(reader).unwrap().id()
                &&& fr@.published == orig_pub
                &&& fr@.published == spsc_front_ticket(fr)
                &&& !fr@.republished
            },
            core.consumer_mode() is LiveMp ==> {
                let fc = final(active).mp.unwrap().cursor;
                &&& *final(reader) == *old(reader)
                &&& fc.head_tok@.gen_consumed == orig_pub
                &&& fc.head_tok@.head_pos == 2 * orig_pub
            },
            core.consumer_mode() is BoundedMp ==> {
                let fr = final(reader).unwrap();
                &&& fr.id() == old(reader).unwrap().id()
                &&& fr@.published == orig_pub
                &&& fr@.ticket == orig_pub
                &&& fr@.at_published_head()
                &&& final(active).bmp_held.is_none()
            },
            res.0.is_none() ==> {
                &&& !core.configuration().bounded_mode()
                &&& !(core.consumer_mode() is BoundedMp)
                &&& !unified_held_some(core, *final(active))
                &&& res.1 matches Some(back) && back == look
                &&& res.2@.is_none()
                &&& (core.consumer_mode() is Spsc ==> (
                    final(active).spsc.unwrap().cursor matches Some(c)
                    && c.rmeta@.life_key.first == orig_pub
                ))
                &&& (core.consumer_mode() is LiveMp ==> (
                    final(active).mp.unwrap().cursor.gen_receipt.1@.1.key.first == orig_pub
                ))
            },
            res.0.is_some() ==> res.1.is_none(),
            res.0 matches Some(done_out) ==> res.2@.is_some() == done_out.is_ok(),
            res.0 matches Some(Ok(r)) ==> res.2@ matches Some(item)
                && (exists |v: &T| *v == item && #[trigger] call_ensures(look, (v,), r)),
            res.0 matches Some(Err(back)) ==> back == look,
        opens_invariants any;
}

/// Single fused observe-peek-take drain attempt kept in a `verus!` trait so `sc_drain_step` keeps
/// the resolved `&S` pointer live across the Acquire load, `stop`, and `take_poll_unified`.
trait ScDrainSlotAttempt<T, S: SlotStorage<T>> {
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn sc_drain_slot_attempt<F: FnMut(T), G: FnMut(&T) -> bool, D: DrainGuard>(
        core: &Core<T, S>,
        guard: &D,
        Tracked(payment): Tracked<&mut Payment>,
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
        Ghost(crossed): Ghost<bool>,
    ) -> (res: DrainAttemptResult<T, F, G>)
        requires
            drain_guard::ready(guard, *old(payment), core, orig_published + *old(total) as int),
            *old(total) < limit,
            0 <= orig_published,
            0 <= core.slot_index(*old(head)) < core.ring_layout().slots(),
            core.slot_index(*old(head))
                == (orig_published + *old(total) as int) % (core.ring_layout().slots() as int),
            represents(*old(head), 2 * (orig_published + *old(total) as int)),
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
            crossed ==> {
                &&& !core.configuration().bounded_mode()
                &&& !(core.consumer_mode() is BoundedMp)
                &&& !unified_held_some(core, *old(active))
                &&& (core.consumer_mode() is Spsc ==> (
                    old(active).spsc.unwrap().cursor matches Some(c)
                    && c.rmeta@.life_key.first == orig_published + *old(total) as int
                ))
                &&& (core.consumer_mode() is LiveMp ==> (
                    old(active).mp.unwrap().cursor.gen_receipt.1@.1.key.first
                        == orig_published + *old(total) as int
                ))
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
            drain_guard::ready(guard, *final(payment), core, orig_published + *final(total) as int),
            drain_guard::added(*old(payment), *final(payment), *final(total) as int - *old(total) as int),
            core.consumer_mode() is LiveMp && old(active).mp.unwrap().cursor.visible_front(
                core.mp_live_shared().constant(), old(view)@,
            ) ==> res.0 != 3u8 && (res.0 == 0u8 ==> final(active).mp.unwrap().cursor.visible_front(
                core.mp_live_shared().constant(), final(view)@,
            )),
            core.consumer_mode() is LiveMp && res.0 == 3u8 ==> {
                let cursor = final(active).mp.unwrap().cursor;
                &&& cursor.vacancy matches Some(read)
                &&& read.observed(core.mp_live_shared().constant())
                &&& read.position() == orig_published + *old(total) as int
                &&& read.observed_from() == old(view)@
                &&& read.observed_at() == final(view)@
            },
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
                &&& res.0 != 0u8
            },
            forall |x: T| #[trigger] call_requires(*final(consume), (x,)),
            forall |x: &T| #[trigger] call_requires(*final(stop), (x,)),
            res.0 == 0u8 || res.0 == 1u8 || res.0 == 2u8 || res.0 == 3u8,
            crossed ==> res.0 != 0u8,
            unified_front_ready(core, *old(active), *old(reader)) ==> (res.0 == 1u8 || res.0 == 2u8),
            res.0 == 0u8 ==> {
                &&& !core.configuration().bounded_mode()
                &&& !(core.consumer_mode() is BoundedMp)
                &&& !unified_front_ready(core, *old(active), *old(reader))
                &&& !unified_held_some(core, *final(active))
                &&& !unified_front_ready(core, *final(active), *final(reader))
                &&& *final(head) == *old(head)
                &&& *final(total) == *old(total)
                &&& *final(consume) == *old(consume)
                &&& *final(stop) == *old(stop)
                &&& *final(claims) == *old(claims)
                &&& *final(mp_receipts) == *old(mp_receipts)
                &&& res.2@.is_none()
                &&& (core.consumer_mode() is Spsc ==> (
                    final(active).spsc.unwrap().cursor matches Some(c)
                    && c.rmeta@.life_key.first == orig_published + *old(total) as int
                ))
                &&& (core.consumer_mode() is LiveMp ==> (
                    final(active).mp.unwrap().cursor.gen_receipt.1@.1.key.first
                        == orig_published + *old(total) as int
                ))
            },
            res.0 == 1u8 ==> {
                &&& *final(total) == *old(total) + 1
                &&& !unified_held_some(core, *final(active))
                &&& !unified_front_ready(core, *final(active), *final(reader))
                &&& res.1@ matches DrainStep::Consumed { cons_s0, cons_item, cons_s1, cons_c0, cons_c1 }
                &&& res.2@.is_none()
                &&& cons_s0 == *old(stop) && cons_s1 == *final(stop) && cons_s1 == cons_s0
                &&& cons_c0 == *old(consume) && cons_c1 == *final(consume) && cons_c1 == cons_c0
                &&& (core.consumer_mode() is Spsc ==>
                    cons_item == S::item(final(claims)[*old(total) as int].record().payload))
                &&& (core.consumer_mode() is LiveMp ==>
                    cons_item == final(mp_receipts)[*old(total) as int].1@.3)
                &&& call_ensures(cons_c0, (cons_item,), ())
                &&& (exists |v: &T| *v == cons_item && #[trigger] call_ensures(*old(stop), (v,), false))
            },
            res.0 == 2u8 ==> {
                &&& *final(total) == *old(total)
                &&& *final(consume) == *old(consume)
                &&& res.2@.is_none()
                &&& res.1@ matches DrainStep::Stopped { stop_s0, stop_item, stop_s1 }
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
                &&& (exists |v: &T| *v == stop_item && #[trigger] call_ensures(*old(stop), (v,), true))
            },
            res.0 == 3u8 ==> {
                &&& *final(total) == *old(total)
                &&& *final(consume) == *old(consume)
                &&& *final(stop) == *old(stop)
                &&& res.1@ is Empty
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
            core.consumer_mode() is Spsc ==> {
                &&& (forall |i: int| #[trigger] final(claims).contains_key(i) <==> 0 <= i < *final(total) as int)
                &&& (forall |i: int| 0 <= i < *old(total) as int ==> final(claims)[i] == old(claims)[i])
                &&& (forall |i: int| 0 <= i < *final(total) as int ==> {
                    let c = #[trigger] final(claims)[i];
                    &&& c.registry() == core.spsc_registry_id()
                    &&& c.record().ticket == orig_published + i
                    &&& (*old(total) as int <= i ==> final(view)@.contains(c.record().message.message))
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
                    &&& (*old(total) as int <= i ==> final(view)@.contains(r.1@.4))
                    &&& r.1@.0 == orig_published + i
                })
            },
            !(core.consumer_mode() is LiveMp) ==> final(mp_receipts).dom().is_empty(),
        opens_invariants any;
}

/// Single fused observe-inspect-take-push-republish transfer attempt kept in a `verus!` trait so
/// `sc_transfer_step` keeps the resolved `&S` pointer live across all slot accesses.
trait ScTransferSlotAttempt<T, S: SlotStorage<T>> {
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn sc_transfer_slot_attempt<K: Sink<T>, I: FnMut(&T)>(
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
        Tracked(bound): Tracked<Option<&TransferBound<T, S>>>,
        Tracked(rollback): Tracked<&mut Map<(), ErasedPubReceipt<T>>>,
        Tracked(spsc_rollback): Tracked<&mut Map<(), SpscRollback<T, S>>>,
        Ghost(orig_published): Ghost<int>,
        Ghost(crossed): Ghost<bool>,
    ) -> (res: TransferAttemptResult<T, I>)
        requires
            !old(rollback).contains_key(()),
            !old(spsc_rollback).contains_key(()),
            bound matches Some(b) ==> b.bounds(core, orig_published),
            *old(total) <= TransferBound::steps(bound, limit),
            *old(total) < limit,
            0 <= orig_published,
            0 <= core.slot_index(*old(head)) < core.ring_layout().slots(),
            core.slot_index(*old(head))
                == (orig_published + *old(total) as int) % (core.ring_layout().slots() as int),
            represents(*old(head), 2 * (orig_published + *old(total) as int)),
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
            crossed ==> {
                &&& !core.configuration().bounded_mode()
                &&& !unified_held_some(core, *old(active))
                &&& (core.consumer_mode() is Spsc ==> (
                    old(active).spsc.unwrap().cursor matches Some(c)
                    && c.rmeta@.life_key.first == orig_published + *old(total) as int
                ))
                &&& (core.consumer_mode() is LiveMp ==> (
                    old(active).mp.unwrap().cursor.gen_receipt.1@.1.key.first
                        == orig_published + *old(total) as int
                ))
            },
            old(sink).sink_ready(old(view)@),
            crate::queues::queue::sink::sink_has_budget(old(sink), (TransferBound::steps(bound, limit) - *old(total)) as nat),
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
            core.consumer_mode() is LiveMp && old(active).mp.unwrap().cursor.visible_front(
                core.mp_live_shared().constant(), old(view)@,
            ) ==> res.0 != 3u8 && (res.0 == 0u8 ==> final(active).mp.unwrap().cursor.visible_front(
                core.mp_live_shared().constant(), final(view)@,
            )),
            core.consumer_mode() is LiveMp && res.0 == 3u8 ==> {
                let cursor = final(active).mp.unwrap().cursor;
                &&& cursor.vacancy matches Some(read)
                &&& read.observed(core.mp_live_shared().constant())
                &&& read.position() == orig_published + *old(total) as int
                &&& read.observed_from() == old(view)@
                &&& read.observed_at() == final(view)@
            },
            res.0 == 2u8 ==> *final(total) < TransferBound::steps(bound, limit),
            core.consumer_mode() is Spsc && bound.is_some() ==> (
                res.1@ matches TransferStep::Refused { refused_item, .. } ==> (
                    bound.unwrap().recorded_item(*final(total) as int) matches Some(recorded)
                    ==> refused_item == recorded)
            ),
            final(spsc_rollback).contains_key(()) == (core.consumer_mode() is Spsc && res.0 == 2u8),
            final(spsc_rollback).contains_key(()) ==> {
                let r = final(spsc_rollback)[()];
                &&& r.registry() == core.spsc_registry_id()
                &&& r.ticket() == orig_published + *final(total) as int
                &&& res.1@ matches TransferStep::Refused { refused_item, refused_before, .. }
                    && r.item() == refused_item && refused_before.contains(r.published_view())
            },
            final(rollback).contains_key(()) == (core.consumer_mode() is LiveMp && res.0 == 2u8),
            final(rollback).contains_key(()) ==> {
                let r = final(rollback)[()];
                &&& observations::pub_issued(r, core.mp_live_shared().constant().pub_log)
                &&& r.1@.0 == orig_published + *final(total) as int
                &&& res.1@ matches TransferStep::Refused { refused_item, refused_before, .. }
                    && r.1@.3 == refused_item && refused_before.contains(r.1@.4)
            },
            *final(total) <= TransferBound::steps(bound, limit),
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
            crate::queues::queue::sink::sink_has_budget(final(sink), (TransferBound::steps(bound, limit) - *final(total)) as nat),
            forall |x: &T| #[trigger] call_requires(*final(inspect), (x,)),
            res.0 == 0u8 || res.0 == 1u8 || res.0 == 2u8 || res.0 == 3u8,
            crossed ==> res.0 != 0u8,
            unified_front_ready(core, *old(active), *old(reader)) ==> (res.0 == 1u8 || res.0 == 2u8),
            res.0 == 0u8 ==> {
                &&& !core.configuration().bounded_mode()
                &&& !unified_front_ready(core, *old(active), *old(reader))
                &&& !unified_held_some(core, *final(active))
                &&& !unified_front_ready(core, *final(active), *final(reader))
                &&& *final(head) == *old(head)
                &&& *final(total) == *old(total)
                &&& *final(sink) == *old(sink)
                &&& *final(inspect) == *old(inspect)
                &&& *final(claims) == *old(claims)
                &&& *final(mp_receipts) == *old(mp_receipts)
                &&& res.2@.is_none()
                &&& res.3@.is_none()
                &&& (core.consumer_mode() is Spsc ==> (
                    final(active).spsc.unwrap().cursor matches Some(c)
                    && c.rmeta@.life_key.first == orig_published + *old(total) as int
                ))
                &&& (core.consumer_mode() is LiveMp ==> (
                    final(active).mp.unwrap().cursor.gen_receipt.1@.1.key.first
                        == orig_published + *old(total) as int
                ))
            },
            res.0 == 1u8 ==> {
                let item = if core.consumer_mode() is Spsc {
                    S::item(final(claims)[*old(total) as int].record().payload)
                } else {
                    final(mp_receipts)[*old(total) as int].1@.3
                };
                &&& *final(total) == *old(total) + 1
                &&& !unified_front_ready(core, *final(active), *final(reader))
                &&& res.1@ matches TransferStep::Accepted { accepted_before, accepted_after }
                &&& res.3@.is_none()
                &&& accepted_before.contains(old(view)@)
                &&& accepted_after.contains(accepted_before)
                &&& final(view)@.contains(accepted_after)
                &&& K::sink_accepted(old(sink), final(sink), item, accepted_before, accepted_after)
                &&& (core.consumer_mode() is LiveMp ==>
                    accepted_before.contains(final(mp_receipts)[*old(total) as int].1@.4))
                &&& (core.consumer_mode() is Spsc ==>
                    accepted_before.contains(final(claims)[*old(total) as int].record().message.message))
                &&& res.2@ matches Some(ins)
                    && ins.0 == *old(inspect)
                    && ins.2 == *final(inspect)
                    && ins.2 == ins.0
                    && ins.1 == item
                &&& (exists |v: &T| *v == item && #[trigger] call_ensures(*old(inspect), (v,), ()))
            },
            res.0 == 2u8 ==> {
                &&& *final(total) == *old(total)
                &&& res.1@ matches TransferStep::Refused { refused_item, refused_before, refused_after }
                &&& res.3@.is_none()
                &&& (core.consumer_mode() is Spsc ==> final(reader).unwrap()@.republished)
                &&& refused_before.contains(old(view)@)
                &&& refused_after.contains(refused_before)
                &&& final(view)@.contains(refused_after)
                &&& K::sink_refused(old(sink), final(sink), refused_item, refused_before, refused_after)
                &&& res.2@ matches Some(ins)
                    && ins.0 == *old(inspect)
                    && ins.2 == *final(inspect)
                    && ins.2 == ins.0
                    && ins.1 == refused_item
                &&& (exists |v: &T| *v == refused_item && #[trigger] call_ensures(*old(inspect), (v,), ()))
            },
            res.0 == 3u8 ==> {
                &&& *final(total) == *old(total)
                &&& *final(sink) == *old(sink)
                &&& *final(inspect) == *old(inspect)
                &&& res.1@ is Empty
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
                    &&& (*old(total) as int <= i ==> final(view)@.contains(r.1@.4))
                    &&& r.1@.0 == orig_published + i
                })
            },
            !(core.consumer_mode() is LiveMp) ==> final(mp_receipts).dom().is_empty(),
        opens_invariants any;
}

/// Per-iteration verified drain step kept in a `verus!` trait so `sc_drain` carries no loop attribute.
trait ScDrainStep<T, S: SlotStorage<T>> {
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    unsafe fn sc_drain_step<F: FnMut(T), G: FnMut(&T) -> bool, D: DrainGuard>(
        core: &Core<T, S>,
        guard: &D,
        Tracked(payment): Tracked<&mut Payment>,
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
            drain_guard::ready(guard, *old(payment), core, orig_published + *old(total) as int),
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
            drain_guard::ready(guard, *final(payment), core, orig_published + *final(total) as int),
            drain_guard::added(*old(payment), *final(payment), *final(total) as int - *old(total) as int),
            core.consumer_mode() is LiveMp && res.1@ is Empty ==> {
                let key = core.mp_live_shared().constant();
                let cursor = final(active).mp.unwrap().cursor;
                &&& !old(active).mp.unwrap().cursor.visible_front(key, old(view)@)
                &&& cursor.vacancy matches Some(read)
                &&& read.observed(key)
                &&& read.position() == orig_published + *old(total) as int
                &&& read.observed_from().contains(old(view)@)
                &&& read.observed_at() == final(view)@
            },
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
                    &&& (*old(total) as int <= i ==> final(view)@.contains(c.record().message.message))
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
                    &&& (*old(total) as int <= i ==> final(view)@.contains(r.1@.4))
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
        Tracked(bound): Tracked<Option<&TransferBound<T, S>>>,
        Tracked(rollback): Tracked<&mut Map<(), ErasedPubReceipt<T>>>,
        Tracked(spsc_rollback): Tracked<&mut Map<(), SpscRollback<T, S>>>,
        Ghost(orig_published): Ghost<int>,
    ) -> (res: TransferStepResult<T, I>)
        requires
            !old(rollback).contains_key(()),
            !old(spsc_rollback).contains_key(()),
            bound matches Some(b) ==> b.bounds(core, orig_published),
            *old(total) <= TransferBound::steps(bound, limit),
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
            crate::queues::queue::sink::sink_has_budget(old(sink), (TransferBound::steps(bound, limit) - *old(total)) as nat),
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
            core.consumer_mode() is LiveMp && res.1@ is Empty ==> {
                let key = core.mp_live_shared().constant();
                let cursor = final(active).mp.unwrap().cursor;
                &&& !old(active).mp.unwrap().cursor.visible_front(key, old(view)@)
                &&& cursor.vacancy matches Some(read)
                &&& read.observed(key)
                &&& read.position() == orig_published + *old(total) as int
                &&& read.observed_from().contains(old(view)@)
                &&& read.observed_at() == final(view)@
            },
            res.1@ is Refused ==> *final(total) < TransferBound::steps(bound, limit),
            core.consumer_mode() is Spsc && bound.is_some() ==> (
                res.1@ matches TransferStep::Refused { refused_item, .. } ==> (
                    bound.unwrap().recorded_item(*final(total) as int) matches Some(recorded)
                    ==> refused_item == recorded)
            ),
            final(spsc_rollback).contains_key(()) == (core.consumer_mode() is Spsc && res.1@ is Refused),
            final(spsc_rollback).contains_key(()) ==> {
                let r = final(spsc_rollback)[()];
                &&& r.registry() == core.spsc_registry_id()
                &&& r.ticket() == orig_published + *final(total) as int
                &&& res.1@ matches TransferStep::Refused { refused_item, refused_before, .. }
                    && r.item() == refused_item && refused_before.contains(r.published_view())
            },
            final(rollback).contains_key(()) == (core.consumer_mode() is LiveMp && res.1@ is Refused),
            final(rollback).contains_key(()) ==> {
                let r = final(rollback)[()];
                &&& observations::pub_issued(r, core.mp_live_shared().constant().pub_log)
                &&& r.1@.0 == orig_published + *final(total) as int
                &&& res.1@ matches TransferStep::Refused { refused_item, refused_before, .. }
                    && r.1@.3 == refused_item && refused_before.contains(r.1@.4)
            },
            *final(total) <= TransferBound::steps(bound, limit),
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
            crate::queues::queue::sink::sink_has_budget(final(sink), (TransferBound::steps(bound, limit) - *final(total)) as nat),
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
                &&& accepted_before.contains(old(view)@)
                &&& accepted_after.contains(accepted_before)
                &&& final(view)@.contains(accepted_after)
                &&& K::sink_accepted(old(sink), final(sink), item, accepted_before, accepted_after)
                &&& (core.consumer_mode() is LiveMp ==>
                    accepted_before.contains(final(mp_receipts)[*old(total) as int].1@.4))
                &&& (core.consumer_mode() is Spsc ==>
                    accepted_before.contains(final(claims)[*old(total) as int].record().message.message))
                &&& res.2@ matches Some(ins)
                    && ins.0 == *old(inspect)
                    && ins.2 == *final(inspect)
                    && ins.2 == ins.0
                    && ins.1 == item
            },
            res.1@ matches TransferStep::Refused { refused_item, refused_before, refused_after } ==> {
                &&& res.3@.is_none()
                &&& (core.consumer_mode() is Spsc ==> final(reader).unwrap()@.republished)
                &&& refused_before.contains(old(view)@)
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
                    &&& (*old(total) as int <= i ==> final(view)@.contains(r.1@.4))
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
                        &&& frm@.last_head.position == 2 * target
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

verus! {
impl<T, S: SlotStorage<T>> Core<T, S> {
    pub(in crate::queues) open spec fn size_ready(&self, idle: IdleSize, before: ThreadView) -> bool {
        &&& before.contains(idle.ready)
        &&& idle.first <= idle.end
        &&& (self.spsc_attached() && idle.spsc(self.spsc_reader_id(), self.spsc_writer_id())
            && (idle.checkout matches Some(token) ==> self.reserved_consumption(*token)
                && self.mc_reader_enrolled(self.spsc_reader_id()))
            || {
            &&& self.mp_attached()
            &&& idle.live(self.mp_live_shared().constant())
            &&& (idle.reader matches Some(reader) ==> reader.id() == self.mp_reader_id())
            &&& idle.checkout matches Some(token) ==> {
                &&& self.reserved_consumption(*token)
                &&& self.mc_reader_enrolled(self.mp_reader_id())
            }
        })
    }

    pub(in crate::queues) open spec fn sampled_size(
        &self, obs: SizeObservation, before: ThreadView, after: ThreadView,
    ) -> bool {
        &&& obs.acquired(
            self.head_counter().loc(), self.tail_counter().loc(),
            self.configuration().bounded_mode(), self.configuration().credit_window(), before, after,
        )
        &&& !obs.is_bounded() ==> obs.window() == 2 * (self.ring_layout().slots() as int - 1)
    }

}
}

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    /// The element count at rest within the counter range, or an estimate during concurrent changes.
    #[inline]
    #[verus_spec(size =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(idle): Tracked<Option<&IdleSize>>
            -> sampled: Ghost<SizeObservation>
        requires
            self.has_consumer_protocol(),
            idle matches Some(bound) ==> self.size_ready(*bound, old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            size < (1u64 << 63),
            self.sampled_size(sampled@, old(view)@, final(view)@),
            sampled@.is_bounded() == self.bounded_capacity().is_some(),
            self.bounded_capacity() matches Some(cap) ==> sampled@.window() == 2 * cap as int,
            !sampled@.is_bounded() ==> sampled@.window() == 2 * (self.ring_layout().slots() as int - 1),
            size == sampled@.count(),
            idle matches Some(bound) ==> sampled@.positions(*bound),
            idle matches Some(bound) ==> sampled@.is_bounded() ==> sampled@.in_range(bound.count()),
            idle matches Some(bound) ==> sampled@.in_range(bound.count()) ==> size == bound.count(),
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
            let ghost head_read;
            let tracked sample_read;
            let ghost tail_read;
            if mode is LiveMp { let tracked _ = self.borrow_mp_protocol(); }
            self.config.0.size_geometry();
            let tracked (_, enrollment) = self.borrow_mc_lock_parts();
        }
        // Read head first. In single-producer mode, tail can still lag behind head.
        // The size calculation reports zero for a lag within the publication window.
        let head = {
            proof_with! {
                Ghost(mode), Tracked(spsc_inv), Tracked(mp_inv), Tracked(bmp_inv),
                Tracked(bmp_access), Tracked(&mut *view), Tracked(idle),
                Tracked(&self.mc_lock.0), Tracked(enrollment) => (Ghost(head_read), Tracked(sample_read))
            }
            self.head_word().acquire_head_unified::<T, S>()
        };
        proof! {
            before_tail = view@;
            if let Some(bound) = idle {
                ThreadView::contains_trans(before_tail, old(view)@, bound.ready);
                if self.spsc_attached() && self.configuration().bounded_mode() && bound.checkout.is_none() {
                    self.bounded_spsc_window(
                        bound.writer.tracked_unwrap(), bound.reader.tracked_unwrap(),
                        create_open_invariant_credit(),
                    );
                }
                if bound.parked() {
                    self.identify_parked_head(
                        bound, sample_read.tracked_borrow(), head_read, old(view)@,
                        create_open_invariant_credit(), create_open_invariant_credit(), create_open_invariant_credit(),
                    );
                }
            }
        }
        let tail = {
            proof_with! {
                Ghost(mode), Tracked(spsc_inv), Tracked(mp_inv), Tracked(bmp_inv),
                Tracked(bmp_access), Tracked(&mut *view), Tracked(idle) => Ghost(tail_read)
            }
            self.tail_word().acquire_tail_unified::<T, S>()
        };
        proof_decl! {
            ThreadView::contains_trans(view@, before_tail, old(view)@);
            let ghost config = self.configuration();
            let ghost sample = SizeObservation {
                head: head_read, tail: tail_read, bounded: config.bounded_mode(), window: config.credit_window(),
            };
            sample.expose();
            if let Some(bound) = idle {
                bound.expose();
                assert(sample.is_bounded() ==> 2 * bound.count() <= sample.window());
                assert(sample.positions(*bound));
                if sample.in_range(bound.count()) {
                    sample.exact_count(*bound);
                }
            }
        }
        let distance = tail.wrapping_sub(head);
        if distance >= 0 {
            let out = (distance as u64) >> SHIFT;
            proof! {
                assert(SHIFT == 1) by (compute);
                assert(out < (1u64 << 63)) by (bit_vector)
                    requires out == (distance as u64) >> 1u32;
            }
            return {
                proof_with! { |= Ghost(sample) }
                out
            };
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
            return {
                proof_with! { |= Ghost(sample) }
                0
            };
        }
        let out = (distance as u64) >> SHIFT;
        proof! {
            assert(SHIFT == 1) by (compute);
            assert(out < (1u64 << 63)) by (bit_vector)
                requires out == (distance as u64) >> 1u32;
        }
        proof_with! { |= Ghost(sample) }
        out
    }

    /// Removes and returns the first item if its slot is published.
    ///
    /// # Safety
    ///
    /// Hold the sole consumer role for the entire operation, including callbacks. Do not reenter
    /// the consumer on this queue. End all borrows of front items, including returned references,
    /// before another consumer operation, handoff, or slot reuse. On a handoff, the previous
    /// consumer's accesses, including clears, must happen before the new consumer's accesses.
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
            self.consumer_mode() is LiveMp && result.is_none() ==> {
                let cursor = final(active).mp.unwrap().cursor;
                &&& cursor.vacancy matches Some(read)
                &&& read.observed(self.mp_live_shared().constant())
                &&& read.position() == old(active).mp.unwrap().cursor.head_tok@.gen_consumed
                &&& read.observed_from().contains(old(view)@)
                &&& read.observed_at() == final(view)@
            },
            self.consumer_mode() is LiveMp && old(active).mp.unwrap().cursor.visible_front(
                self.mp_live_shared().constant(), old(view)@,
            ) ==> result.is_some(),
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
                        &&& final(view)@.contains(c.record().message.message)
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
                            && final(view)@.contains(rcpt.1@.4)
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
        self.ring_config().slots_are_power_of_two();
        proof_decl! {
            self.expose_consumer_mode();
            let ghost mode = self.consumer_mode();
            let tracked (spsc_inv, mp_inv, bmp_inv, _, _, _) = self.borrow_unified_invs();
            let tracked bmp_access = if mode is BoundedMp {
                Some(self.borrow_bounded_mp_protocol())
            } else {
                None
            };
            let ghost visible = mode is LiveMp
                && active.mp.unwrap().cursor.visible_front(self.mp_live_shared().constant(), view@);
            let ghost orig_view = view@;
            let ghost orig_pub = unified_front_ticket(self, *active, *reader);
            let ghost orig_reader = *reader;
            let ghost orig_front_ready = unified_front_ready(self, *active, *reader);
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
            if visible {
                ThreadView::contains_trans(after_load, orig_view, active.mp.unwrap().cursor.expected.unwrap().1@.4);
            }
            unified_consumer_active_later(self, *active, *reader, orig_view, after_load, false);
            if mode is BoundedMp {
                ThreadView::contains_trans(after_load, orig_view, reader.unwrap()@.seen);
                ThreadView::contains_trans(
                    after_load, reader.unwrap()@.seen, bmp_access.unwrap().allocation_view(),
                );
            }
            self.index_in_ring(head, orig_pub);
            let ghost slot_idx = self.slot_index(head);
            let ghost mut crossed = false;
            let tracked mut out_claim: Option<SpscClaimed<S>> = None;
            let tracked mut out_empty: Option<EmptyObservation> = None;
            let tracked mut out_mp_rcpt: Option<PubReceipt<T>> = None;
            let tracked mut out_mp_head: Option<(HeadRead, StartBound)> = None;
        }
        let mut _took = false;
        let _result: Option<T>;
        verus_exec_expr! {
            loop
                invariant_except_break
                    visible ==> mode is LiveMp,
                    visible ==> active.mp.unwrap().cursor.visible_front(self.mp_live_shared().constant(), view@),
                    unified_consumer_active(self, *active, *reader, view@, false),
                    unified_front_ticket(self, *active, *reader) == orig_pub,
                    out_claim.is_none(),
                    out_empty.is_none(),
                    out_mp_rcpt.is_none(),
                    unified_front_ready(self, *active, *reader) == orig_front_ready,
                    mode is Spsc ==> {
                        let r = reader.unwrap();
                        &&& r.id() == orig_reader.unwrap().id()
                        &&& r@.published == orig_pub
                    },
                    mode is LiveMp ==> {
                        &&& *reader == orig_reader
                        &&& active.mp.unwrap().cursor.head_tok@.head_pos == 2 * orig_pub
                    },
                    mode is BoundedMp ==> {
                        &&& active.bmp_held.is_none()
                        &&& reader.unwrap().id() == orig_reader.unwrap().id()
                        &&& reader.unwrap()@.at_published_head()
                        &&& reader.unwrap()@.published == orig_pub
                        &&& self.initial_allocation_view() matches Some(a) && view@.contains(a)
                    },
                    crossed ==> {
                        &&& !self.configuration().bounded_mode()
                        &&& !(mode is BoundedMp)
                        &&& !unified_held_some(self, *active)
                        &&& (mode is Spsc ==> (
                            active.spsc.unwrap().cursor matches Some(c)
                            && c.rmeta@.life_key.first == orig_pub
                        ))
                        &&& (mode is LiveMp ==> (
                            active.mp.unwrap().cursor.gen_receipt.1@.1.key.first == orig_pub
                        ))
                    },
                invariant
                    mode == self.consumer_mode(),
                    0 <= orig_pub,
                    (mode is Spsc || mode is BoundedMp) ==> orig_reader is Some,
                    self.slot_index(head) == slot_idx,
                    0 <= slot_idx < self.ring_layout().slots(),
                    slot_idx == orig_pub % (self.ring_layout().slots() as int),
                    represents(head, 2 * orig_pub),
                    view@.contains(after_load),
                    view@.contains(orig_view),
                ensures
                    mode is LiveMp && !_took ==> {
                        let cursor = active.mp.unwrap().cursor;
                        &&& cursor.vacancy matches Some(read)
                        &&& read.observed(self.mp_live_shared().constant())
                        &&& read.position() == orig_pub
                        &&& read.observed_from().contains(orig_view)
                        &&& read.observed_at() == view@
                    },
                    visible ==> _took,
                    view@.contains(orig_view),
                    unified_consumer_active(self, *active, *reader, view@, false),
                    !unified_held_some(self, *active),
                    !unified_front_ready(self, *active, *reader),
                    orig_front_ready ==> _took,
                    _took == _result.is_some(),
                    (mode is Spsc) ==> (_took == out_claim.is_some()),
                    !(mode is Spsc) ==> out_claim.is_none(),
                    (mode is Spsc) ==> (!_took == out_empty.is_some()),
                    !(mode is Spsc) ==> out_empty.is_none(),
                    (mode is LiveMp) ==> (_took == out_mp_rcpt.is_some()),
                    !(mode is LiveMp) ==> out_mp_rcpt.is_none(),
                    mode is Spsc ==> {
                        let fr = reader.unwrap();
                        &&& fr.id() == orig_reader.unwrap().id()
                        &&& !fr@.claimed()
                        &&& !fr@.republished
                        &&& fr@.published == orig_pub
                        &&& match _result {
                            Some(v) => {
                                &&& fr@.ticket == orig_pub + 1
                                &&& out_claim matches Some(c)
                                &&& c.registry() == self.spsc_registry_id()
                                &&& c.record().ticket == orig_pub
                                &&& view@.contains(c.record().message.message)
                                &&& S::item(c.record().payload) == v
                            }
                            None => {
                                &&& fr@.published == spsc_front_ticket(fr)
                                &&& out_empty matches Some(e)
                                    && e.registry() == self.spsc_registry_id()
                                    && e.ticket() == orig_pub
                                    && e.observed_from().contains(orig_view)
                                    && view@.contains(e.observed_from())
                            }
                        }
                    },
                    mode is LiveMp ==> {
                        let key = self.mp_live_shared().constant();
                        let fc = active.mp.unwrap().cursor;
                        &&& *reader == orig_reader
                        &&& fc.head_tok@.head_pos == 2 * orig_pub
                        &&& match _result {
                            Some(v) => {
                                &&& fc.head_tok@.gen_consumed == orig_pub + 1
                                &&& out_mp_rcpt matches Some(rcpt)
                                    && observations::pub_issued(rcpt, key.pub_log)
                                    && view@.contains(rcpt.1@.4)
                                    && rcpt.1@.0 == orig_pub
                                    && rcpt.1@.3 == v
                            }
                            None => {
                                &&& fc.head_tok@.gen_consumed == orig_pub
                            }
                        }
                    },
                    mode is BoundedMp ==> {
                        let fr = reader.unwrap();
                        &&& fr.id() == orig_reader.unwrap().id()
                        &&& fr@.published == orig_pub
                        &&& match _result {
                            Some(_) => fr@.ticket == orig_pub + 1,
                            None => fr@.at_published_head(),
                        }
                    },
                decreases if crossed { 0nat } else { 1nat },
            {
                let ghost iter_view = view@;
                // SAFETY: The sole consumer owns its active cursor at `head`.
                let (tag, item, _claim, _empty, _mp_rcpt) = unsafe {
                    Self::sc_poll_slot_attempt(
                        self, head, Tracked(&mut *active),
                        Tracked(&mut *reader), Tracked(&mut *view),
                        Ghost(orig_pub), Ghost(crossed),
                    )
                };
                proof {
                    ThreadView::contains_trans(view@, iter_view, after_load);
                    ThreadView::contains_trans(view@, iter_view, orig_view);
                    if tag == 1u8 {
                        out_claim = _claim.get();
                        out_mp_rcpt = _mp_rcpt.get();
                    } else if tag == 2u8 {
                        out_empty = _empty.get();
                        if let Some(e) = &out_empty {
                            ThreadView::contains_trans(e.observed_from(), iter_view, orig_view);
                        }
                    }
                }
                if tag != 0u8 {
                    _took = tag == 1u8;
                    _result = item;
                    break;
                }
                proof { crossed = true; }
            }
        }
        if _took {
            let next_head = {
                proof_with! { Tracked(&mut head_cursor) }
                QueueWord::sc_advance::<false>(head)
            };
            proof_decl! {
                let ghost after_take = view@;
                let tracked mut spsc_cursor_rest = None;
                let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
                let tracked mut mp_tok_opt: Option<ConsumerHeadTok> = None;
                let tracked mut mp_cursor_rest = None;
                let ghost mut mp_cursor_after_take: Option<MpConsumerCursor<T, S>> = None;
                match mode {
                    ConsumerMode::Spsc => {
                        let tracked sa = active.spsc.tracked_take();
                        if !self.configuration().bounded_mode() {
                            let tracked ConsumerCursor {
                                head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                            } = sa.cursor.tracked_unwrap();
                            rmeta_opt = Some(rmeta);
                            spsc_cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
                        }
                    }
                    ConsumerMode::LiveMp => {
                        let tracked MpActiveFront { cursor, held: _ } =
                            active.mp.tracked_take();
                        mp_cursor_after_take = Some(cursor);
                        let tracked MpConsumerCursor {
                            head_tok, share, reader: mp_rd, entry, give, head_chunk, gen_receipt, expected: _, vacancy: _,
                        } = cursor;
                        mp_tok_opt = Some(head_tok);
                        mp_cursor_rest = Some((share, mp_rd, entry, give, head_chunk, gen_receipt));
                    }
                    ConsumerMode::BoundedMp => {}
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
                ThreadView::contains_trans(view@, after_take, orig_view);
                if let Some(c) = &out_claim {
                    ThreadView::contains_trans(view@, after_take, c.record().message.message);
                }
                if let Some(r) = &out_mp_rcpt {
                    ThreadView::contains_trans(view@, after_take, r.1@.4);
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
                            next_c.valid_later(proto.consumer_park.constant(), after_take, view@);
                            Some(next_c)
                        } else {
                            ThreadView::contains_trans(view@, after_take, self.initial_allocation_view().unwrap());
                            None
                        };
                        active.spsc = Some(SpscActiveFront {
                            cursor: cursor_out,
                            held: None,
                        });
                    }
                    ConsumerMode::LiveMp => {
                        let tracked (share, mp_rd, entry, give, head_chunk, gen_receipt) =
                            mp_cursor_rest.tracked_unwrap();
                        let tracked new_cur = MpConsumerCursor {
                            head_tok: mp_tok_opt.tracked_unwrap(), expected: None, vacancy: None,
                            share, reader: mp_rd, entry, give, head_chunk, gen_receipt,
                        };
                        mp_cursor_after_head_commit(
                            self, mp_cursor_after_take.unwrap(), new_cur, None,
                            after_take, view@, head_write.timestamp, orig_pub + 1,
                        );
                        ThreadView::contains_trans(view@, orig_view, self.mp_live_shared().constant().base);
                        active.mp = Some(MpActiveFront {
                            cursor: new_cur,
                            held: None,
                        });
                        out_mp_head = Some((head_read_opt.tracked_unwrap(), head_bound.tracked_unwrap()));
                    }
                    ConsumerMode::BoundedMp => {
                        active.bmp_held = None;
                    }
                }
            }
        }
        proof_with! { |= (Tracked(out_claim), Tracked(out_empty), Tracked(out_mp_rcpt), Tracked(out_mp_head)) }
        _result
    }

    /// Borrows the first item if its slot is published.
    ///
    /// # Safety
    ///
    /// As for [`sc_poll`](Self::sc_poll).
    #[inline]
    #[allow(
        dead_code,
        clippy::needless_lifetimes,
        reason = "the checked proof arguments share the borrow lifetime; unit tests exercise sc_peek directly"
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
                        &&& final(view)@.contains(h.meta.receipt.1@.4)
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
            let tracked raw_empty;
        }
        let selected = unsafe {
            proof_with! {
                Tracked(&mut *active), Tracked(&mut *reader), Tracked(&mut *view), Ghost(true)
                => Tracked(raw_empty)
            }
            self.sc_slot_select(head)
        };
        proof_decl! {
            ThreadView::contains_trans(view@, after_load, orig_view);
            let tracked mut sel_empty: Option<EmptyObservation> = None;
            let tracked mut out_claim: Option<&'a SpscClaimed<S>> = None;
        }
        let result = if let Some((chunk_ptr, slot_idx)) = selected {
            proof_decl! {
                let ghost cur_slots = unified_active_slots(self, *active);
                if mode is BoundedMp {
                    ThreadView::contains_trans(
                        view@, after_load, self.initial_allocation_view().unwrap(),
                    );
                }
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
                self.borrow_unified_slot(chunk_ptr, slot_idx)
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
                        h.meta.point.covers_later(h.meta.msg.stamp, h.meta.seen, view_ref@);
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
            // SAFETY: The consumer carries prior clears and acquired this
            // publication. The lease and word loan stay live for `'a`.
            let item = verus_exec_expr! { unsafe {
                slot.peek_front_readable(
                    Tracked(readable_ref), Tracked(word_loan_ref), Tracked(view_ref),
                )
            } };
            Some(item)
        } else {
            proof! {
                if mode is Spsc {
                    let tracked e = raw_empty.tracked_unwrap();
                    ThreadView::contains_trans(e.observed_from(), after_load, orig_view);
                    sel_empty = Some(e);
                }
            }
            None
        };
        proof_with! { |= (Tracked(out_claim), Tracked(sel_empty)) }
        result
    }

    /// Runs `look` on the first published item while keeping the resolved slot pointer live across
    /// the Acquire load, releasing any peek loan before returning.
    ///
    /// # Safety
    ///
    /// As for [`sc_poll`](Self::sc_poll).
    #[inline]
    #[allow(
        clippy::unnecessary_unwrap,
        reason = "avoid guarded enum-move resolution assume in VIR"
    )]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(result =>
        with Tracked(active): Tracked<&mut UnifiedActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> observed: (Ghost<Option<T>>, Tracked<Option<SpscEmptyObs>>)
        requires
            unified_consumer_active(self, *old(active), *old(reader), old(view)@, false),
            self.consumer_mode() is Spsc ==>
                old(reader).unwrap()@.published == spsc_front_ticket(old(reader).unwrap()),
            self.consumer_mode() is LiveMp ==>
                old(active).mp.unwrap().cursor.head_tok@.head_pos
                    == 2 * old(active).mp.unwrap().cursor.head_tok@.gen_consumed,
            self.consumer_mode() is BoundedMp ==> old(reader).unwrap()@.at_published_head(),
            forall |x: &T| #[trigger] call_requires(look, (x,)),
        ensures
            self.consumer_mode() is Spsc && result.is_ok() ==> {
                &&& final(active).spsc.unwrap().held matches Some(hf)
                &&& observed.0@ == Some(S::item(hf.front.claim.record().payload))
                &&& hf.front.claim.registry() == self.spsc_registry_id()
                &&& hf.front.claim.record().ticket == old(reader).unwrap()@.published
                &&& final(view)@.contains(hf.front.claim.record().message.message)
            },
            self.consumer_mode() is Spsc && result.is_err() ==> {
                &&& observed.1@ matches Some(e)
                &&& e.registry() == self.spsc_registry_id()
                &&& e.ticket() == old(reader).unwrap()@.published
                &&& e.observed_from().contains(old(view)@)
                &&& final(view)@.contains(e.observed_from())
            },
            self.consumer_mode() is LiveMp && result.is_err() ==> {
                let cursor = final(active).mp.unwrap().cursor;
                &&& cursor.vacancy matches Some(read)
                &&& read.observed(self.mp_live_shared().constant())
                &&& read.position() == old(active).mp.unwrap().cursor.head_tok@.gen_consumed
                &&& read.observed_from().contains(old(view)@)
                &&& read.observed_at() == final(view)@
            },
            self.consumer_mode() is LiveMp && old(active).mp.unwrap().cursor.visible_front(
                self.mp_live_shared().constant(), old(view)@,
            ) ==> result.is_ok(),
            final(view)@.contains(old(view)@),
            unified_consumer_active(self, *final(active), *final(reader), final(view)@, false),
            unified_front_ticket(self, *final(active), *final(reader))
                == unified_front_ticket(self, *old(active), *old(reader)),
            self.consumer_mode() is Spsc ==> {
                let orig_pub = old(reader).unwrap()@.published;
                let fr = final(reader).unwrap();
                &&& fr.id() == old(reader).unwrap().id()
                &&& fr@.published == orig_pub
                &&& fr@.published == spsc_front_ticket(fr)
                &&& !fr@.republished
            },
            self.consumer_mode() is LiveMp ==> {
                let orig_pos = old(active).mp.unwrap().cursor.head_tok@.gen_consumed;
                let fc = final(active).mp.unwrap().cursor;
                &&& *final(reader) == *old(reader)
                &&& fc.head_tok@.gen_consumed == orig_pos
                &&& fc.head_tok@.head_pos == 2 * orig_pos
            },
            self.consumer_mode() is BoundedMp ==> {
                let fr = final(reader).unwrap();
                &&& fr.id() == old(reader).unwrap().id()
                &&& fr@.published == old(reader).unwrap()@.published
                &&& fr@.ticket == old(reader).unwrap()@.ticket
                &&& fr@.at_published_head()
                &&& final(active).bmp_held.is_none()
            },
            self.consumer_mode() is LiveMp && result.is_ok() ==> {
                let front = final(active).mp.unwrap();
                &&& front.held matches Some(h)
                &&& observed.0@ == Some(h.meta.item)
                &&& h.meta.pos == front.cursor.head_tok@.gen_consumed
                &&& observations::pub_issued(h.meta.receipt, self.mp_live_shared().constant().pub_log)
                &&& final(view)@.contains(h.meta.receipt.1@.4)
                &&& h.meta.receipt.1@.0 == h.meta.pos
                &&& h.meta.receipt.1@.3 == h.meta.item
            },
            observed.0@.is_some() == result.is_ok(),
            result matches Ok(r) ==> observed.0@ matches Some(item)
                && (exists |v: &T| *v == item && #[trigger] call_ensures(look, (v,), r)),
            result matches Err(back) ==> back == look,
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sc_peek_with<R, F: FnOnce(&T) -> R>(
        &self,
        look: F,
    ) -> Result<R, F> {
        self.ring_config().slots_are_power_of_two();
        proof_decl! {
            self.expose_consumer_mode();
            let ghost mode = self.consumer_mode();
            let tracked (spsc_inv, mp_inv, bmp_inv, _, _, _) = self.borrow_unified_invs();
            let tracked bmp_access = if mode is BoundedMp {
                Some(self.borrow_bounded_mp_protocol())
            } else {
                None
            };
            let ghost visible = mode is LiveMp
                && active.mp.unwrap().cursor.visible_front(self.mp_live_shared().constant(), view@);
            let ghost orig_view = view@;
            let ghost orig_pub = unified_front_ticket(self, *active, *reader);
            let ghost orig_reader = *reader;
            let ghost orig_look = look;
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
            if visible {
                ThreadView::contains_trans(after_load, orig_view, active.mp.unwrap().cursor.expected.unwrap().1@.4);
            }
            unified_consumer_active_later(self, *active, *reader, orig_view, after_load, false);
            if mode is BoundedMp {
                ThreadView::contains_trans(after_load, orig_view, reader.unwrap()@.seen);
                ThreadView::contains_trans(
                    after_load, reader.unwrap()@.seen, bmp_access.unwrap().allocation_view(),
                );
            }
            self.index_in_ring(head, orig_pub);
            let ghost slot_idx = self.slot_index(head);
            let ghost mut crossed = false;
            let ghost mut out_obs: Option<T> = None;
            let tracked mut out_empty: Option<EmptyObservation> = None;
        }
        let mut cur_look = look;
        let result: Result<R, F>;
        verus_exec_expr! {
            loop
                invariant_except_break
                    visible ==> mode is LiveMp,
                    visible ==> active.mp.unwrap().cursor.visible_front(self.mp_live_shared().constant(), view@),
                    unified_consumer_active(self, *active, *reader, view@, false),
                    unified_front_ticket(self, *active, *reader) == orig_pub,
                    cur_look == orig_look,
                    out_obs.is_none(),
                    out_empty.is_none(),
                    mode is Spsc ==> {
                        let r = reader.unwrap();
                        &&& r.id() == orig_reader.unwrap().id()
                        &&& r@.published == orig_pub
                    },
                    mode is LiveMp ==> {
                        &&& *reader == orig_reader
                        &&& active.mp.unwrap().cursor.head_tok@.head_pos == 2 * orig_pub
                    },
                    mode is BoundedMp ==> {
                        &&& active.bmp_held.is_none()
                        &&& reader.unwrap().id() == orig_reader.unwrap().id()
                        &&& reader.unwrap()@.at_published_head()
                        &&& reader.unwrap()@.published == orig_pub
                        &&& self.initial_allocation_view() matches Some(a) && view@.contains(a)
                    },
                    crossed ==> {
                        &&& !self.configuration().bounded_mode()
                        &&& !(mode is BoundedMp)
                        &&& !unified_held_some(self, *active)
                        &&& (mode is Spsc ==> (
                            active.spsc.unwrap().cursor matches Some(c)
                            && c.rmeta@.life_key.first == orig_pub
                        ))
                        &&& (mode is LiveMp ==> (
                            active.mp.unwrap().cursor.gen_receipt.1@.1.key.first == orig_pub
                        ))
                    },
                invariant
                    mode == self.consumer_mode(),
                    0 <= orig_pub,
                    (mode is Spsc || mode is BoundedMp) ==> orig_reader is Some,
                    self.slot_index(head) == slot_idx,
                    0 <= slot_idx < self.ring_layout().slots(),
                    slot_idx == orig_pub % (self.ring_layout().slots() as int),
                    represents(head, 2 * orig_pub),
                    view@.contains(after_load),
                    view@.contains(orig_view),
                    forall |x: &T| #[trigger] call_requires(orig_look, (x,)),
                ensures
                    mode is Spsc && result.is_ok() ==> {
                        &&& active.spsc.unwrap().held matches Some(hf)
                        &&& out_obs == Some(S::item(hf.front.claim.record().payload))
                        &&& hf.front.claim.registry() == self.spsc_registry_id()
                        &&& hf.front.claim.record().ticket == orig_pub
                        &&& view@.contains(hf.front.claim.record().message.message)
                    },
                    mode is Spsc && result.is_err() ==> {
                        &&& out_empty matches Some(e)
                        &&& e.registry() == self.spsc_registry_id()
                        &&& e.ticket() == orig_pub
                        &&& e.observed_from().contains(orig_view)
                        &&& view@.contains(e.observed_from())
                    },
                    mode is LiveMp && result.is_err() ==> {
                        let cursor = active.mp.unwrap().cursor;
                        &&& cursor.vacancy matches Some(read)
                        &&& read.observed(self.mp_live_shared().constant())
                        &&& read.position() == orig_pub
                        &&& read.observed_from().contains(orig_view)
                        &&& read.observed_at() == view@
                    },
                    visible ==> result.is_ok(),
                    view@.contains(orig_view),
                    unified_consumer_active(self, *active, *reader, view@, false),
                    unified_front_ticket(self, *active, *reader) == orig_pub,
                    mode is Spsc ==> {
                        let fr = reader.unwrap();
                        &&& fr.id() == orig_reader.unwrap().id()
                        &&& fr@.published == orig_pub
                        &&& fr@.published == spsc_front_ticket(fr)
                        &&& !fr@.republished
                    },
                    mode is LiveMp ==> {
                        let fc = active.mp.unwrap().cursor;
                        &&& *reader == orig_reader
                        &&& fc.head_tok@.gen_consumed == orig_pub
                        &&& fc.head_tok@.head_pos == 2 * orig_pub
                    },
                    mode is BoundedMp ==> {
                        let fr = reader.unwrap();
                        &&& fr.id() == orig_reader.unwrap().id()
                        &&& fr@.published == orig_pub
                        &&& fr@.ticket == orig_pub
                        &&& fr@.at_published_head()
                        &&& active.bmp_held.is_none()
                    },
                    self.consumer_mode() is LiveMp && result.is_ok() ==> {
                        let front = active.mp.unwrap();
                        &&& front.held matches Some(h)
                        &&& out_obs == Some(h.meta.item)
                        &&& h.meta.pos == front.cursor.head_tok@.gen_consumed
                        &&& observations::pub_issued(h.meta.receipt, self.mp_live_shared().constant().pub_log)
                        &&& view@.contains(h.meta.receipt.1@.4)
                        &&& h.meta.receipt.1@.0 == h.meta.pos
                        &&& h.meta.receipt.1@.3 == h.meta.item
                    },
                    out_obs.is_some() == result.is_ok(),
                    result matches Ok(r) ==> out_obs matches Some(item)
                        && (exists |v: &T| *v == item && #[trigger] call_ensures(orig_look, (v,), r)),
                    result matches Err(back) ==> back == orig_look,
                decreases if crossed { 0nat } else { 1nat },
            {
                let ghost iter_view = view@;
                // SAFETY: The sole consumer owns its active cursor at `head`.
                let (done_res, retry_look, _step_obs, _step_empty) = unsafe {
                    Self::sc_peek_with_attempt(
                        self, head, cur_look, Tracked(&mut *active), Tracked(&mut *reader),
                        Tracked(&mut *view), Ghost(orig_pub), Ghost(crossed),
                    )
                };
                proof {
                    ThreadView::contains_trans(view@, iter_view, after_load);
                    ThreadView::contains_trans(view@, iter_view, orig_view);
                }
                if done_res.is_some() {
                    proof {
                        out_obs = _step_obs@;
                        out_empty = _step_empty.get();
                        if mode is Spsc && done_res.unwrap().is_err() {
                            ThreadView::contains_trans(out_empty.unwrap().observed_from(), iter_view, orig_view);
                        }
                    }
                    result = done_res.unwrap();
                    break;
                }
                cur_look = retry_look.unwrap();
                proof { crossed = true; }
            }
        }
        proof_with! { |= (Ghost(out_obs), Tracked(out_empty)) }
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
    #[verus_verify(rlimit(24))]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(total =>
        with Tracked(active): Tracked<&mut UnifiedActiveFront<T, S>>,
            Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(prefix): Tracked<Option<&Map<int, PubReceipt<T>>>>, Tracked(payment): Tracked<&mut Payment>
            -> out: (
                Tracked<Map<int, SpscClaimed<S>>>,
                Ghost<SpscDrainTrace<T, F, G>>,
                Tracked<Option<EmptyObservation>>,
                Tracked<Map<int, PubReceipt<T>>>,
                Tracked<Option<(HeadRead, StartBound)>>,
            )
        requires
            drain_guard::ready(guard, *old(payment), self, unified_front_ticket(self, *old(active), *old(reader))),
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
            drain_guard::ready(guard, *final(payment), self, unified_front_ticket(self, *old(active), *old(reader)) + total as int),
            drain_guard::added(*old(payment), *final(payment), total as int),
            self.consumer_mode() is LiveMp && total < limit && out.1@.checked.len() == total as int ==> {
                let key = self.mp_live_shared().constant();
                let pos = unified_front_ticket(self, *old(active), *old(reader)) + total as int;
                let cursor = final(active).mp.unwrap().cursor;
                &&& !visible_at(prefix, key, pos, old(view)@)
                &&& cursor.vacancy matches Some(read)
                &&& read.observed(key)
                &&& read.position() == pos
                &&& read.observed_from().contains(old(view)@)
                &&& final(view)@.contains(read.observed_at())
            },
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
                    &&& final(view)@.contains(c.record().message.message)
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
                    &&& final(view)@.contains(r.1@.4)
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
            out.1@.checked_prefix(*old(stop), total),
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
            limit == 0 && !(self.consumer_mode() is BoundedMp) ==> {
                &&& unified_front_ready(self, *final(active), *final(reader))
                    == unified_front_ready(self, *old(active), *old(reader))
                &&& unified_held_some(self, *final(active)) == unified_held_some(self, *old(active))
                &&& (unified_held_some(self, *old(active)) ==>
                    unified_held_item(self, *final(active)) == unified_held_item(self, *old(active)))
            },
            (limit > 0 && unified_front_ready(self, *old(active), *old(reader)))
                ==> (total > 0 || out.1@.checked.len() == 1),
            (limit > 0 && out.1@.checked.len() == total as int)
                ==> !unified_held_some(self, *final(active)),
        opens_invariants any
    )]
    pub(in crate::queues) unsafe fn sc_drain<F: FnMut(T), G: FnMut(&T) -> bool, D: DrainGuard>(
        &self,
        guard: &D,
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
            let ghost orig_active = *active;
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
                            &&& view@.contains(c.record().message.message)
                        })
                    },
                    !(mode is Spsc) ==> claims.dom().is_empty(),
                    mode is LiveMp ==> {
                        let key = self.mp_live_shared().constant();
                        &&& (forall |i: int| #[trigger] mp_receipts.contains_key(i) <==> 0 <= i < total as int)
                        &&& (forall |i: int| 0 <= i < total as int ==> {
                            let r = #[trigger] mp_receipts[i];
                            &&& observations::pub_issued(r, key.pub_log)
                            &&& view@.contains(r.1@.4)
                            &&& r.1@.0 == orig_pub + i
                        })
                    },
                    !(mode is LiveMp) ==> mp_receipts.dom().is_empty(),
                    drain_guard::ready(guard, *payment, self, orig_pub + total as int),
                    drain_guard::added(*old(payment), *payment, total as int),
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
                    limit == 0 ==> *active == orig_active && *reader == orig_reader,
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
                    mode is LiveMp && total < limit && checked.len() == total as int ==> {
                        let key = self.mp_live_shared().constant();
                        let cursor = active.mp.unwrap().cursor;
                        &&& !visible_at(prefix, key, orig_pub + total as int, orig_view)
                        &&& cursor.vacancy matches Some(read)
                        &&& read.observed(key)
                        &&& read.position() == orig_pub + total as int
                        &&& read.observed_from().contains(orig_view)
                        &&& read.observed_at() == view@
                    },
                    (mode is Spsc) ==> (empty_obs.is_some() <==> (total < limit && checked.len() == total as int)),
                    !(mode is Spsc) ==> empty_obs.is_none(),
                    (limit > 0 && orig_front_ready) ==> (total > 0 || checked.len() == 1),
                    (limit > 0 && checked.len() == total as int) ==> !unified_held_some(self, *active),
                decreases limit - total,
            {
                let ghost iter_view = view@;
                proof {
                    if mode is LiveMp {
                        let key = self.mp_live_shared().constant();
                        let pos = orig_pub + total as int;
                        if visible_at(prefix, key, pos, orig_view) {
                            let tracked proto = self.borrow_mp_protocol();
                            let tracked entries = prefix.tracked_unwrap();
                            let tracked pr = clone_publication(
                                proto.shared.borrow(), create_open_invariant_credit(), entries.tracked_borrow(pos),
                            );
                            ThreadView::contains_trans(view@, orig_view, pr.1@.4);
                            active.mp.tracked_borrow_mut().cursor.expected = Some(pr);
                            assert(active.mp.unwrap().cursor.visible_front(key, view@));
                        }
                    }
                }
                let ghost iter_total = total;
                // SAFETY: The sole consumer owns the active cursor.
                let (more, _step, _step_empty) = unsafe {
                    Self::sc_drain_step(
                        self, guard, Tracked(&mut *payment), consume, stop, &mut commit.head, &mut total, limit,
                        Tracked(&mut head_cursor), Tracked(&mut *active), Tracked(&mut *reader),
                        Tracked(&mut *view), Tracked(&mut claims), Tracked(&mut mp_receipts),
                        Ghost(orig_pub),
                    )
                };
                proof {
                    if mode is Spsc {
                        assert forall |i: int| 0 <= i < total as int implies
                            view@.contains((#[trigger] claims[i]).record().message.message) by {
                            if i < iter_total as int {
                                ThreadView::contains_trans(view@, iter_view, claims[i].record().message.message);
                            }
                        };
                    }
                    if mode is LiveMp {
                        assert forall |i: int| 0 <= i < total as int implies
                            view@.contains((#[trigger] mp_receipts[i]).1@.4) by {
                            if i < iter_total as int {
                                ThreadView::contains_trans(view@, iter_view, mp_receipts[i].1@.4);
                            }
                        };
                    }
                    ThreadView::contains_trans(view@, iter_view, orig_view);
                    if mode is BoundedMp {
                        ThreadView::contains_trans(
                            view@, iter_view, self.initial_allocation_view().unwrap(),
                        );
                    }
                    match _step@ {
                        DrainStep::Empty => {
                            if mode is LiveMp {
                                let read = active.mp.unwrap().cursor.vacancy.unwrap();
                                ThreadView::contains_trans(read.observed_from(), iter_view, orig_view);
                            }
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
                        head_tok, share, reader: mp_rd, entry, give, head_chunk, gen_receipt, expected: _, vacancy,
                    } = cursor;
                    mp_tok_opt = Some(head_tok);
                    mp_cursor_rest = Some((share, mp_rd, entry, give, head_chunk, gen_receipt, vacancy));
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
            if mode is Spsc {
                assert forall |i: int| 0 <= i < total as int implies
                    view@.contains((#[trigger] claims[i]).record().message.message) by {
                    ThreadView::contains_trans(view@, before_finish, claims[i].record().message.message);
                };
            }
            if mode is LiveMp {
                assert forall |i: int| 0 <= i < total as int implies
                    view@.contains((#[trigger] mp_receipts[i]).1@.4) by {
                    ThreadView::contains_trans(view@, before_finish, mp_receipts[i].1@.4);
                };
            }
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
                    active.spsc = Some(SpscActiveFront {
                        cursor: cursor_out,
                        held: held_out,
                    });
                }
                ConsumerMode::LiveMp => {
                    let tracked hr = head_read_opt.tracked_unwrap();
                    let tracked (share, mp_rd, entry, give, head_chunk, gen_receipt, vacancy) =
                        mp_cursor_rest.tracked_unwrap();
                    let tracked new_cur = MpConsumerCursor {
                        head_tok: mp_tok_opt.tracked_unwrap(), expected: None, vacancy,
                        share, reader: mp_rd, entry, give, head_chunk, gen_receipt,
                    };
                    mp_cursor_after_head_commit(
                        self, mp_cursor_before_finish.unwrap(), new_cur, mp_held_saved,
                        before_finish, view@, hr.1@.0.observation().stamp, orig_pub + total as int,
                    );
                    ThreadView::contains_trans(view@, orig_view, self.mp_live_shared().constant().base);
                    active.mp = Some(MpActiveFront {
                        cursor: new_cur,
                        held: mp_held_saved,
                    });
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
            Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(bound): Tracked<Option<&TransferBound<T, S>>>,
            Tracked(prefix): Tracked<Option<&Map<int, PubReceipt<T>>>>
            -> out: (
                Tracked<Map<int, SpscClaimed<S>>>,
                Ghost<TransferTrace<T, K>>,
                Ghost<SpscInspectTrace<T, I>>,
                Tracked<Option<EmptyObservation>>,
                Tracked<Map<int, PubReceipt<T>>>,
                Tracked<Option<(HeadRead, StartBound)>>,
                Tracked<Option<PubReceipt<T>>>,
                Tracked<Option<SpscRollback<T, S>>>,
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
            bound matches Some(b) ==> b.bounds(self, unified_front_ticket(self, *old(active), *old(reader))),
            crate::queues::queue::sink::sink_has_budget(old(sink), TransferBound::steps(bound, limit)),
            limit == 0 || (forall |x: &T| #[trigger] call_requires(*old(inspect), (x,))),
        ensures
            self.consumer_mode() is LiveMp && total < limit && out.1@.refused.is_none() ==> {
                let key = self.mp_live_shared().constant();
                let pos = unified_front_ticket(self, *old(active), *old(reader)) + total as int;
                let cursor = final(active).mp.unwrap().cursor;
                &&& !visible_at(prefix, key, pos, old(view)@)
                &&& cursor.vacancy matches Some(read)
                &&& read.observed(key)
                &&& read.position() == pos
                &&& read.observed_from().contains(old(view)@)
                &&& final(view)@.contains(read.observed_at())
            },
            final(view)@.contains(old(view)@),
            unified_consumer_active(self, *final(active), *final(reader), final(view)@, false),
            total <= limit,
            unified_front_ticket(self, *final(active), *final(reader))
                == unified_front_ticket(self, *old(active), *old(reader)) + total as int,
            final(sink).sink_ready(final(view)@),
            forall |i: int| 0 <= i < total as int ==> (#[trigger] out.1@.step_views[i]).0.contains(old(view)@),
            out.1@.refused matches Some((_, push, _)) ==> push.contains(old(view)@),
            out.1@.refused.is_some() ==> total < TransferBound::steps(bound, limit),
            self.consumer_mode() is Spsc && bound.is_some() ==> (
                out.1@.refused matches Some((item, _, _)) ==> (
                    bound.unwrap().recorded_item(total as int) matches Some(recorded)
                    ==> item == recorded)
            ),
            out.7@.is_some() == (self.consumer_mode() is Spsc && out.1@.refused.is_some()),
            out.7@ matches Some(r) ==> {
                &&& r.registry() == self.spsc_registry_id()
                &&& r.ticket() == unified_front_ticket(self, *old(active), *old(reader)) + total as int
                &&& out.1@.refused matches Some((item, push, _))
                    && r.item() == item && push.contains(r.published_view())
            },
            out.6@.is_some() == (self.consumer_mode() is LiveMp && out.1@.refused.is_some()),
            out.6@ matches Some(r) ==> {
                &&& observations::pub_issued(r, self.mp_live_shared().constant().pub_log)
                &&& r.1@.0 == unified_front_ticket(self, *old(active), *old(reader)) + total as int
                &&& out.1@.refused matches Some((item, push, _))
                    && r.1@.3 == item && push.contains(r.1@.4) && final(view)@.contains(r.1@.4)
            },
            total <= TransferBound::steps(bound, limit),
            crate::queues::queue::sink::sink_has_budget(final(sink), (TransferBound::steps(bound, limit) - total) as nat),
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
                    &&& out.1@.step_views[i].0.contains(c.record().message.message)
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
                    &&& final(view)@.contains(r.1@.4)
                    &&& out.1@.step_views[i].0.contains(r.1@.4)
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
            inspected_prefix::<T, S, I>(
                self.consumer_mode(), total, *old(inspect), out.2@.inspected,
                out.1@.refused, out.0@, out.4@,
            ),
            forall |i: int| 0 <= i < out.2@.inspected.len() ==> {
                let ins = #[trigger] out.2@.inspected[i];
                call_ensures(ins.0, (&ins.1,), ())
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
            start_transfer_inspections::<T, I>(orig_inspect);
            // A rollback records the retained publication separately from the accepted receipts.
            let tracked mut spsc_rollback: Map<(), SpscRollback<T, S>> = Map::tracked_empty();
            let tracked mut rollback: Map<(), PubReceipt<T>> = Map::tracked_empty();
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
                    bound matches Some(b) ==> b.bounds(self, orig_pub),
                    total <= TransferBound::steps(bound, limit),
                    crate::queues::queue::sink::sink_has_budget(sink, (TransferBound::steps(bound, limit) - total) as nat),
                    limit == 0 || (forall |x: &T| #[trigger] call_requires(*inspect, (x,))),
                    mode is Spsc ==> {
                        &&& (forall |i: int| #[trigger] claims.contains_key(i) <==> 0 <= i < total as int)
                        &&& (forall |i: int| 0 <= i < total as int ==> {
                            let c = #[trigger] claims[i];
                            &&& c.registry() == self.spsc_registry_id()
                            &&& c.record().ticket == orig_pub + i
                            &&& trace_views[i].0.contains(c.record().message.message)
                        })
                    },
                    !(mode is Spsc) ==> claims.dom().is_empty(),
                    mode is LiveMp ==> {
                        let key = self.mp_live_shared().constant();
                        &&& (forall |i: int| #[trigger] mp_receipts.contains_key(i) <==> 0 <= i < total as int)
                        &&& (forall |i: int| 0 <= i < total as int ==> {
                            let r = #[trigger] mp_receipts[i];
                            &&& observations::pub_issued(r, key.pub_log)
                            &&& view@.contains(r.1@.4)
                            &&& trace_views[i].0.contains(r.1@.4)
                            &&& r.1@.0 == orig_pub + i
                        })
                    },
                    !(mode is LiveMp) ==> mp_receipts.dom().is_empty(),
                    trace_views.len() == total as int,
                    forall |i: int| 0 <= i < total as int ==>
                        view@.contains((#[trigger] trace_views[i]).1),
                    forall |i: int| 0 <= i < total as int ==> (#[trigger] trace_views[i]).0.contains(orig_view),
                    trace_refused matches Some((_, push, _)) ==> push.contains(orig_view),
                    trace_refused.is_some() ==> total < TransferBound::steps(bound, limit),
                    mode is Spsc && bound.is_some() ==> (
                        trace_refused matches Some((item, _, _)) ==> (
                            bound.unwrap().recorded_item(total as int) matches Some(recorded)
                            ==> item == recorded)
                    ),
                    spsc_rollback.contains_key(()) == (mode is Spsc && trace_refused.is_some()),
                    spsc_rollback.contains_key(()) ==> {
                        let r = spsc_rollback[()];
                        &&& r.registry() == self.spsc_registry_id()
                        &&& r.ticket() == orig_pub + total as int
                        &&& trace_refused matches Some((item, push, _))
                            && r.item() == item && push.contains(r.published_view())
                    },
                    rollback.contains_key(()) == (mode is LiveMp && trace_refused.is_some()),
                    rollback.contains_key(()) ==> {
                        let r = rollback[()];
                        &&& observations::pub_issued(r, self.mp_live_shared().constant().pub_log)
                        &&& r.1@.0 == orig_pub + total as int
                        &&& trace_refused matches Some((item, push, _))
                            && r.1@.3 == item && push.contains(r.1@.4) && view@.contains(r.1@.4)
                    },
                    trace_refused matches Some((_, _, rv1)) ==> view@.contains(rv1),
                    trace_refused.is_some() ==> total < limit
                        && (mode is Spsc ==> reader.unwrap()@.republished),
                    *inspect == orig_inspect,
                    transfer_inspections(orig_inspect, inspected, trace_items, trace_refused),
                    forall |i: int| 0 <= i < inspected.len() ==> {
                        let ins = #[trigger] inspected[i];
                        call_ensures(ins.0, (&ins.1,), ())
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
                    mode is LiveMp && total < limit && trace_refused.is_none() ==> {
                        let key = self.mp_live_shared().constant();
                        let cursor = active.mp.unwrap().cursor;
                        &&& !visible_at(prefix, key, orig_pub + total as int, orig_view)
                        &&& cursor.vacancy matches Some(read)
                        &&& read.observed(key)
                        &&& read.position() == orig_pub + total as int
                        &&& read.observed_from().contains(orig_view)
                        &&& read.observed_at() == view@
                    },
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
                proof {
                    if mode is LiveMp {
                        let key = self.mp_live_shared().constant();
                        let pos = orig_pub + total as int;
                        if visible_at(prefix, key, pos, orig_view) {
                            let tracked proto = self.borrow_mp_protocol();
                            let tracked entries = prefix.tracked_unwrap();
                            let tracked pr = clone_publication(
                                proto.shared.borrow(), create_open_invariant_credit(), entries.tracked_borrow(pos),
                            );
                            ThreadView::contains_trans(view@, orig_view, pr.1@.4);
                            active.mp.tracked_borrow_mut().cursor.expected = Some(pr);
                            assert(active.mp.unwrap().cursor.visible_front(key, view@));
                        }
                    }
                }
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
                        Tracked(bound), Tracked(&mut rollback), Tracked(&mut spsc_rollback), Ghost(orig_pub),
                    )
                };
                proof {
                    if mode is LiveMp {
                        assert forall |i: int| 0 <= i < total as int implies
                            view@.contains((#[trigger] mp_receipts[i]).1@.4) by {
                            if i < iter_total as int {
                                ThreadView::contains_trans(view@, iter_view, mp_receipts[i].1@.4);
                            }
                        };
                    }
                    ThreadView::contains_trans(view@, iter_view, orig_view);
                    match _step@ {
                        TransferStep::Empty => {
                            if mode is LiveMp {
                                let read = active.mp.unwrap().cursor.vacancy.unwrap();
                                ThreadView::contains_trans(read.observed_from(), iter_view, orig_view);
                            }
                            assert forall |i: int| 0 <= i < iter_total as int implies
                                view@.contains((#[trigger] trace_views[i]).1) by {
                                ThreadView::contains_trans(view@, iter_view, trace_views[i].1);
                            };
                            if mode is Spsc {
                                let tracked e = _step_empty.get().tracked_unwrap();
                                ThreadView::contains_trans(e.observed_from(), iter_view, orig_view);
                                empty_obs = Some(e);
                            }
                        }
                        TransferStep::Accepted { accepted_before, accepted_after } => {
                            ThreadView::contains_trans(accepted_before, iter_view, orig_view);
                            let ghost new_item = if mode is Spsc {
                                S::item(claims[iter_total as int].record().payload)
                            } else {
                                mp_receipts[iter_total as int].1@.3
                            };
                            sc_transfer_step_accepted_proof::<T, S, K, I>(
                                mode, orig_sink, prev_sink, *sink, orig_inspect,
                                prior_items, prior_states, prior_views,
                                _step_ins@.unwrap(), iter_total, total,
                                prior_claims, claims, prior_mp_receipts, mp_receipts,
                                accepted_before, accepted_after, iter_view, view@,
                            );
                            extend_inspected_trace(
                                orig_inspect, prior_inspected, _step_ins@.unwrap(), prior_items, None,
                            );
                            trace_states = prior_states.push(*sink);
                            trace_views = prior_views.push((accepted_before, accepted_after));
                            trace_items = prior_items.push(new_item);
                            inspected = prior_inspected.push(_step_ins@.unwrap());
                        }
                        TransferStep::Refused { refused_item, refused_before, refused_after } => {
                            ThreadView::contains_trans(refused_before, iter_view, orig_view);
                            assert forall |i: int| 0 <= i < iter_total as int implies
                                view@.contains((#[trigger] trace_views[i]).1) by {
                                ThreadView::contains_trans(view@, iter_view, trace_views[i].1);
                            };
                            assert forall |i: int| 0 <= i < iter_total as int implies
                                refused_before.contains((#[trigger] trace_views[i]).1) by {
                                ThreadView::contains_trans(refused_before, iter_view, trace_views[i].1);
                            };
                            finish_sink_transferred_refused(
                                orig_sink, prev_sink, *sink,
                                prior_items, prior_states, prior_views,
                                refused_item, refused_before, refused_after,
                            );
                            trace_refused = Some((refused_item, refused_before, refused_after));
                            if rollback.contains_key(()) {
                                let tracked r = rollback.tracked_borrow(());
                                ThreadView::contains_trans(refused_after, refused_before, r.1@.4);
                                ThreadView::contains_trans(view@, refused_after, r.1@.4);
                            }
                            extend_inspected_trace(
                                orig_inspect, prior_inspected, _step_ins@.unwrap(), prior_items, trace_refused,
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
                        head_tok, share, reader: mp_rd, entry, give, head_chunk, gen_receipt, expected: _, vacancy,
                    } = cursor;
                    mp_tok_opt = Some(head_tok);
                    mp_cursor_rest = Some((share, mp_rd, entry, give, head_chunk, gen_receipt, vacancy));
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
            if mode is LiveMp {
                assert forall |i: int| 0 <= i < total as int implies
                    view@.contains((#[trigger] mp_receipts[i]).1@.4) by {
                    ThreadView::contains_trans(view@, before_finish, mp_receipts[i].1@.4);
                };
            }
            if rollback.contains_key(()) {
                let tracked r = rollback.tracked_borrow(());
                ThreadView::contains_trans(view@, before_finish, r.1@.4);
            }
            sc_transfer_post_views_proof::<T, S>(
                mode, total, orig_view, before_finish, view@,
                trace_items, trace_views, trace_refused, empty_obs, claims, mp_receipts,
            );
            finish_transfer_inspections::<T, S, I>(
                mode, total, orig_inspect, inspected, trace_items, trace_refused, claims, mp_receipts,
            );
            sink.sink_ready_later(before_finish, view@);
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
                    active.spsc = Some(SpscActiveFront {
                        cursor: cursor_out,
                        held: held_out,
                    });
                    assert(unified_front_ticket(self, *active, *reader) == orig_pub + total as int);
                    assert(unified_consumer_active(self, *active, *reader, view@, false));
                }
                ConsumerMode::LiveMp => {
                    let tracked hr = head_read_opt.tracked_unwrap();
                    let tracked (share, mp_rd, entry, give, head_chunk, gen_receipt, vacancy) =
                        mp_cursor_rest.tracked_unwrap();
                    let tracked new_cur = MpConsumerCursor {
                        head_tok: mp_tok_opt.tracked_unwrap(), expected: None, vacancy,
                        share, reader: mp_rd, entry, give, head_chunk, gen_receipt,
                    };
                    mp_cursor_after_head_commit(
                        self, mp_cursor_before_finish.unwrap(), new_cur, mp_held_saved,
                        before_finish, view@, hr.1@.0.observation().stamp, orig_pub + total as int,
                    );
                    ThreadView::contains_trans(view@, orig_view, self.mp_live_shared().constant().base);
                    active.mp = Some(MpActiveFront {
                        cursor: new_cur,
                        held: mp_held_saved,
                    });
                    out_mp_head = Some((hr, head_bound.tracked_unwrap()));
                    assert(unified_front_ticket(self, *active, *reader) == orig_pub + total as int);
                    assert(unified_consumer_active(self, *active, *reader, view@, false));
                }
                ConsumerMode::BoundedMp => {
                    assert(false);
                }
            }
        }
        proof_decl! {
            let tracked spsc_retained = if spsc_rollback.contains_key(()) {
                Some(spsc_rollback.tracked_remove(()))
            } else {
                None
            };
            let tracked retained = if rollback.contains_key(()) {
                Some(rollback.tracked_remove(()))
            } else {
                None
            };
        }
        proof_with! { |= (
            Tracked(claims),
            Ghost(TransferTrace { states: trace_states, step_views: trace_views, refused: trace_refused }),
            Ghost(SpscInspectTrace { inspected }),
            Tracked(empty_obs),
            Tracked(mp_receipts),
            Tracked(out_mp_head),
            Tracked(retained),
            Tracked(spsc_retained),
        ) }
        total
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ScDrainStep<T, S> for Core<T, S> {
    #[inline]
    #[verus_verify(spinoff_prover)]
    unsafe fn sc_drain_step<F: FnMut(T), G: FnMut(&T) -> bool, D: DrainGuard>(
        core: &Core<T, S>,
        guard: &D,
        _payment: Tracked<&mut Payment>,
        consume: &mut F,
        stop: &mut G,
        head: &mut i64,
        total: &mut u64,
        limit: u64,
        _head_cursor: Tracked<&mut SpscHeadCursor>,
        _active: Tracked<&mut UnifiedActiveFront<T, S>>,
        _reader: Tracked<&mut Option<PhysicalReader>>,
        _view: Tracked<&mut ViewSeen>,
        _claims: Tracked<&mut Map<int, SpscClaimed<S>>>,
        _mp_receipts: Tracked<&mut Map<int, ErasedPubReceipt<T>>>,
        _orig_published: Ghost<int>,
    ) -> DrainStepResult<T, F, G> {
        core.ring_config().slots_are_power_of_two();
        proof_decl! {
            let tracked payment = _payment.get();
            let tracked head_cursor = _head_cursor.get();
            let tracked active = _active.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked claims = _claims.get();
            let tracked mp_receipts = _mp_receipts.get();
            let ghost orig_pub = _orig_published@;
            let ghost visible = core.consumer_mode() is LiveMp
                && active.mp.unwrap().cursor.visible_front(core.mp_live_shared().constant(), view@);
            let ghost start_view = view@;
            let ghost start_head = *head;
            let ghost start_total = *total;
            let ghost start_consume = *consume;
            let ghost start_stop = *stop;
            let ghost start_reader = *reader;
            let ghost start_claims = *claims;
            let ghost start_payment = *payment;
            let ghost start_mp_receipts = *mp_receipts;
            let ghost start_front_ready = unified_front_ready(core, *active, *reader);
            core.expose_consumer_mode();
            let ghost mode = core.consumer_mode();
            core.index_in_ring(*head, orig_pub + start_total as int);
            let ghost slot_idx = core.slot_index(*head);
            let ghost mut crossed = false;
        }
        let result: DrainStepResult<T, F, G>;
        verus_exec_expr! {
            loop
                invariant_except_break
                    visible ==> core.consumer_mode() is LiveMp
                        && active.mp.unwrap().cursor.visible_front(core.mp_live_shared().constant(), view@),
                    *head == start_head,
                    *total == start_total,
                    drain_guard::ready(guard, *payment, core, orig_pub + *total as int),
                    drain_guard::added(start_payment, *payment, 0),
                    *consume == start_consume,
                    *stop == start_stop,
                    *claims == start_claims,
                    *mp_receipts == start_mp_receipts,
                    head_cursor.valid(),
                    head_cursor.at(*head),
                    !head_cursor.position().pending,
                    head_cursor.position().word == core.head_counter().loc(),
                    head_cursor.position().first == 2 * orig_pub,
                    head_cursor.position().completed == *total,
                    head_cursor.position().limit == limit,
                    unified_consumer_active(core, *active, *reader, view@, false),
                    unified_front_ticket(core, *active, *reader) == orig_pub + *total as int,
                    mode is Spsc ==>
                        reader.unwrap()@.published <= unified_front_ticket(core, *active, *reader),
                    mode is LiveMp ==> {
                        &&& *reader == start_reader
                        &&& 2 * orig_pub <= active.mp.unwrap().cursor.head_tok@.head_pos
                            <= 2 * (orig_pub + *total as int)
                    },
                    mode is BoundedMp ==> {
                        &&& active.bmp_held.is_none()
                        &&& reader.unwrap()@.published == orig_pub
                        &&& reader.unwrap()@.ticket == orig_pub + *total as int
                        &&& core.initial_allocation_view() matches Some(a) && view@.contains(a)
                    },
                    unified_front_ready(core, *active, *reader) == start_front_ready,
                    crossed ==> {
                        &&& !core.configuration().bounded_mode()
                        &&& !(mode is BoundedMp)
                        &&& !unified_held_some(core, *active)
                        &&& (mode is Spsc ==> (
                            active.spsc.unwrap().cursor matches Some(c)
                            && c.rmeta@.life_key.first == orig_pub + *total as int
                        ))
                        &&& (mode is LiveMp ==> (
                            active.mp.unwrap().cursor.gen_receipt.1@.1.key.first
                                == orig_pub + *total as int
                        ))
                    },
                invariant
                    mode == core.consumer_mode(),
                    start_total < limit,
                    0 <= orig_pub,
                    core.slot_index(start_head) == slot_idx,
                    0 <= slot_idx < core.ring_layout().slots(),
                    slot_idx == (orig_pub + start_total as int) % (core.ring_layout().slots() as int),
                    represents(start_head, 2 * (orig_pub + start_total as int)),
                    view@.contains(start_view),
                    forall |x: T| #[trigger] call_requires(*consume, (x,)),
                    forall |x: &T| #[trigger] call_requires(*stop, (x,)),
                    mode is Spsc ==> {
                        &&& (forall |i: int| #[trigger] start_claims.contains_key(i) <==> 0 <= i < start_total as int)
                        &&& (forall |i: int| 0 <= i < start_total as int ==> {
                            let c = #[trigger] start_claims[i];
                            &&& c.registry() == core.spsc_registry_id()
                            &&& c.record().ticket == orig_pub + i
                        })
                    },
                    !(mode is Spsc) ==> start_claims.dom().is_empty(),
                    mode is LiveMp ==> {
                        let key = core.mp_live_shared().constant();
                        &&& (forall |i: int| #[trigger] start_mp_receipts.contains_key(i) <==> 0 <= i < start_total as int)
                        &&& (forall |i: int| 0 <= i < start_total as int ==> {
                            let r = #[trigger] start_mp_receipts[i];
                            &&& observations::pub_issued(r, key.pub_log)
                            &&& r.1@.0 == orig_pub + i
                        })
                    },
                    !(mode is LiveMp) ==> start_mp_receipts.dom().is_empty(),
                ensures
                    drain_guard::ready(guard, *payment, core, orig_pub + *total as int),
                    drain_guard::added(start_payment, *payment, *total as int - start_total as int),
                    view@.contains(start_view),
                    head_cursor.valid(),
                    head_cursor.at(*head),
                    !head_cursor.position().pending,
                    head_cursor.position().word == core.head_counter().loc(),
                    head_cursor.position().first == 2 * orig_pub,
                    head_cursor.position().completed == *total,
                    head_cursor.position().limit == limit,
                    unified_consumer_active(core, *active, *reader, view@, false),
                    unified_front_ticket(core, *active, *reader) == orig_pub + *total as int,
                    mode is Spsc ==>
                        reader.unwrap()@.published <= unified_front_ticket(core, *active, *reader),
                    mode is LiveMp ==> {
                        &&& *reader == start_reader
                        &&& 2 * orig_pub <= active.mp.unwrap().cursor.head_tok@.head_pos
                            <= 2 * (orig_pub + *total as int)
                    },
                    mode is BoundedMp ==> {
                        &&& active.bmp_held.is_none()
                        &&& reader.unwrap()@.published == orig_pub
                        &&& reader.unwrap()@.ticket == orig_pub + *total as int
                    },
                    forall |x: T| #[trigger] call_requires(*consume, (x,)),
                    forall |x: &T| #[trigger] call_requires(*stop, (x,)),
                    result.0 == (result.1@ is Consumed),
                    result.0 ==> *total == start_total + 1
                        && !unified_held_some(core, *active)
                        && !unified_front_ready(core, *active, *reader),
                    !result.0 ==> *total == start_total,
                    core.consumer_mode() is LiveMp && result.1@ is Empty ==> {
                        let cursor = active.mp.unwrap().cursor;
                        &&& !visible
                        &&& cursor.vacancy matches Some(read)
                        &&& read.observed(core.mp_live_shared().constant())
                        &&& read.position() == orig_pub + *total as int
                        &&& read.observed_from().contains(start_view)
                        &&& read.observed_at() == view@
                    },
                    start_front_ready ==> !(result.1@ is Empty),
                    result.1@ is Empty ==> {
                        &&& *consume == start_consume
                        &&& *stop == start_stop
                        &&& !unified_held_some(core, *active)
                        &&& !unified_front_ready(core, *active, *reader)
                        &&& (mode is Spsc ==> (
                            result.2@ matches Some(e)
                            && e.registry() == core.spsc_registry_id()
                            && e.ticket() == orig_pub + start_total as int
                            && e.observed_from().contains(start_view)
                            && view@.contains(e.observed_from())
                        ))
                        &&& (!(mode is Spsc) ==> result.2@.is_none())
                    },
                    result.1@ matches DrainStep::Stopped { stop_s0, stop_item, stop_s1 } ==> {
                        &&& result.2@.is_none()
                        &&& *consume == start_consume
                        &&& stop_s0 == start_stop && stop_s1 == *stop && stop_s1 == stop_s0
                        &&& (mode is Spsc ==> (
                            active.spsc.unwrap().held matches Some(hf)
                            && S::item(hf.front.claim.record().payload) == stop_item
                        ))
                        &&& (mode is LiveMp ==> (
                            active.mp.unwrap().held matches Some(h)
                            && h.meta.item == stop_item
                            && h.meta.pos == orig_pub + start_total as int
                            && observations::pub_issued(h.meta.receipt, core.mp_live_shared().constant().pub_log)
                            && h.meta.receipt.1@.0 == orig_pub + start_total as int
                            && h.meta.receipt.1@.3 == h.meta.item
                        ))
                    },
                    result.1@ matches DrainStep::Stopped { stop_item, .. } ==>
                        exists |v: &T| *v == stop_item && #[trigger] call_ensures(start_stop, (v,), true),
                    mode is Spsc ==> {
                        &&& (forall |i: int| #[trigger] claims.contains_key(i) <==> 0 <= i < *total as int)
                        &&& (forall |i: int| 0 <= i < start_total as int ==> #[trigger] claims[i] == start_claims[i])
                        &&& (forall |i: int| 0 <= i < *total as int ==> {
                            let c = #[trigger] claims[i];
                            &&& c.registry() == core.spsc_registry_id()
                            &&& c.record().ticket == orig_pub + i
                            &&& (start_total as int <= i ==> view@.contains(c.record().message.message))
                        })
                    },
                    !(mode is Spsc) ==> claims.dom().is_empty(),
                    mode is LiveMp ==> {
                        let key = core.mp_live_shared().constant();
                        &&& (forall |i: int| #[trigger] mp_receipts.contains_key(i) <==> 0 <= i < *total as int)
                        &&& (forall |i: int| 0 <= i < start_total as int ==> #[trigger] mp_receipts[i] == start_mp_receipts[i])
                        &&& (forall |i: int| 0 <= i < *total as int ==> {
                            let r = #[trigger] mp_receipts[i];
                            &&& observations::pub_issued(r, key.pub_log)
                            &&& (start_total as int <= i ==> view@.contains(r.1@.4))
                            &&& r.1@.0 == orig_pub + i
                        })
                    },
                    !(mode is LiveMp) ==> mp_receipts.dom().is_empty(),
                    result.1@ matches DrainStep::Consumed { cons_s0, cons_item, cons_s1, cons_c0, cons_c1 } ==> {
                        &&& result.2@.is_none()
                        &&& cons_s0 == start_stop && cons_s1 == *stop && cons_s1 == cons_s0
                        &&& cons_c0 == start_consume && cons_c1 == *consume && cons_c1 == cons_c0
                        &&& (mode is Spsc ==>
                            cons_item == S::item(claims[start_total as int].record().payload))
                        &&& (mode is LiveMp ==>
                            cons_item == mp_receipts[start_total as int].1@.3)
                        &&& call_ensures(cons_c0, (cons_item,), ())
                    },
                    result.1@ matches DrainStep::Consumed { cons_item, .. } ==>
                        exists |v: &T| *v == cons_item && #[trigger] call_ensures(start_stop, (v,), false),
                decreases if crossed { 0nat } else { 1nat },
            {
                let ghost iter_view = view@;
                // SAFETY: The sole consumer owns the active cursor.
                let (tag, step, step_empty) = unsafe {
                    Self::sc_drain_slot_attempt(
                        core, guard, Tracked(&mut *payment), consume, stop, head, total, limit,
                        Tracked(&mut *head_cursor), Tracked(&mut *active), Tracked(&mut *reader),
                        Tracked(&mut *view), Tracked(&mut *claims), Tracked(&mut *mp_receipts),
                        Ghost(orig_pub), Ghost(crossed),
                    )
                };
                proof {
                    ThreadView::contains_trans(view@, iter_view, start_view);
                    if let Some(e) = &step_empty@ {
                        ThreadView::contains_trans(e.observed_from(), iter_view, start_view);
                    }
                }
                if tag != 0u8 {
                    result = (tag == 1u8, step, step_empty);
                    break;
                }
                proof { crossed = true; }
            }
        }
        result
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ScTransferStep<T, S> for Core<T, S> {
    #[inline]
    #[verus_verify(spinoff_prover)]
    unsafe fn sc_transfer_step<K: Sink<T>, I: FnMut(&T)>(
        core: &Core<T, S>,
        sink: &mut K,
        inspect: &mut I,
        head: &mut i64,
        total: &mut u64,
        limit: u64,
        _head_cursor: Tracked<&mut SpscHeadCursor>,
        _active: Tracked<&mut UnifiedActiveFront<T, S>>,
        _reader: Tracked<&mut Option<PhysicalReader>>,
        _view: Tracked<&mut ViewSeen>,
        _claims: Tracked<&mut Map<int, SpscClaimed<S>>>,
        _mp_receipts: Tracked<&mut Map<int, ErasedPubReceipt<T>>>,
        _bound: Tracked<Option<&TransferBound<T, S>>>,
        _rollback: Tracked<&mut Map<(), ErasedPubReceipt<T>>>,
        _spsc_rollback: Tracked<&mut Map<(), SpscRollback<T, S>>>,
        _orig_published: Ghost<int>,
    ) -> TransferStepResult<T, I> {
        core.ring_config().slots_are_power_of_two();
        proof_decl! {
            let tracked head_cursor = _head_cursor.get();
            let tracked active = _active.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked claims = _claims.get();
            let tracked mp_receipts = _mp_receipts.get();
            let tracked bound = _bound.get();
            let tracked rollback = _rollback.get();
            let tracked spsc_rollback = _spsc_rollback.get();
            let ghost orig_pub = _orig_published@;
            let ghost visible = core.consumer_mode() is LiveMp
                && active.mp.unwrap().cursor.visible_front(core.mp_live_shared().constant(), view@);
            let ghost start_view = view@;
            let ghost start_head = *head;
            let ghost start_total = *total;
            let ghost start_sink = *sink;
            let ghost start_inspect = *inspect;
            let ghost start_reader = *reader;
            let ghost start_claims = *claims;
            let ghost start_mp_receipts = *mp_receipts;
            let ghost start_front_ready = unified_front_ready(core, *active, *reader);
            core.expose_consumer_mode();
            let ghost mode = core.consumer_mode();
            core.index_in_ring(*head, orig_pub + start_total as int);
            let ghost slot_idx = core.slot_index(*head);
            let ghost mut crossed = false;
        }
        let result: TransferStepResult<T, I>;
        verus_exec_expr! {
            loop
                invariant_except_break
                    visible ==> core.consumer_mode() is LiveMp
                        && active.mp.unwrap().cursor.visible_front(core.mp_live_shared().constant(), view@),
                    !rollback.contains_key(()),
                    !spsc_rollback.contains_key(()),
                    *head == start_head,
                    *total == start_total,
                    *sink == start_sink,
                    *inspect == start_inspect,
                    *claims == start_claims,
                    *mp_receipts == start_mp_receipts,
                    head_cursor.valid(),
                    head_cursor.at(*head),
                    !head_cursor.position().pending,
                    head_cursor.position().word == core.head_counter().loc(),
                    head_cursor.position().first == 2 * orig_pub,
                    head_cursor.position().completed == *total,
                    head_cursor.position().limit == limit,
                    unified_consumer_active(core, *active, *reader, view@, false),
                    unified_front_ticket(core, *active, *reader) == orig_pub + *total as int,
                    mode is Spsc ==>
                        reader.unwrap()@.published <= unified_front_ticket(core, *active, *reader),
                    mode is LiveMp ==> {
                        &&& *reader == start_reader
                        &&& 2 * orig_pub <= active.mp.unwrap().cursor.head_tok@.head_pos
                            <= 2 * (orig_pub + *total as int)
                    },
                    sink.sink_ready(view@),
                    *total <= TransferBound::steps(bound, limit),
                    bound matches Some(b) ==> b.bounds(core, orig_pub),
                    crate::queues::queue::sink::sink_has_budget(sink, (TransferBound::steps(bound, limit) - *total) as nat),
                    unified_front_ready(core, *active, *reader) == start_front_ready,
                    crossed ==> {
                        &&& !core.configuration().bounded_mode()
                        &&& !unified_held_some(core, *active)
                        &&& (mode is Spsc ==> (
                            active.spsc.unwrap().cursor matches Some(c)
                            && c.rmeta@.life_key.first == orig_pub + *total as int
                        ))
                        &&& (mode is LiveMp ==> (
                            active.mp.unwrap().cursor.gen_receipt.1@.1.key.first
                                == orig_pub + *total as int
                        ))
                    },
                invariant
                    mode == core.consumer_mode(),
                    !(mode is BoundedMp),
                    start_total < limit,
                    0 <= orig_pub,
                    core.slot_index(start_head) == slot_idx,
                    0 <= slot_idx < core.ring_layout().slots(),
                    slot_idx == (orig_pub + start_total as int) % (core.ring_layout().slots() as int),
                    represents(start_head, 2 * (orig_pub + start_total as int)),
                    view@.contains(start_view),
                    forall |x: &T| #[trigger] call_requires(*inspect, (x,)),
                    mode is Spsc ==> {
                        &&& (forall |i: int| #[trigger] start_claims.contains_key(i) <==> 0 <= i < start_total as int)
                        &&& (forall |i: int| 0 <= i < start_total as int ==> {
                            let c = #[trigger] start_claims[i];
                            &&& c.registry() == core.spsc_registry_id()
                            &&& c.record().ticket == orig_pub + i
                        })
                    },
                    !(mode is Spsc) ==> start_claims.dom().is_empty(),
                    mode is LiveMp ==> {
                        let key = core.mp_live_shared().constant();
                        &&& (forall |i: int| #[trigger] start_mp_receipts.contains_key(i) <==> 0 <= i < start_total as int)
                        &&& (forall |i: int| 0 <= i < start_total as int ==> {
                            let r = #[trigger] start_mp_receipts[i];
                            &&& observations::pub_issued(r, key.pub_log)
                            &&& r.1@.0 == orig_pub + i
                        })
                    },
                    !(mode is LiveMp) ==> start_mp_receipts.dom().is_empty(),
                ensures
                    view@.contains(start_view),
                    head_cursor.valid(),
                    head_cursor.at(*head),
                    !head_cursor.position().pending,
                    head_cursor.position().word == core.head_counter().loc(),
                    head_cursor.position().first == 2 * orig_pub,
                    head_cursor.position().completed == *total,
                    head_cursor.position().limit == limit,
                    unified_consumer_active(core, *active, *reader, view@, false),
                    !unified_held_some(core, *active),
                    unified_front_ticket(core, *active, *reader) == orig_pub + *total as int,
                    mode is Spsc ==>
                        reader.unwrap()@.published <= unified_front_ticket(core, *active, *reader),
                    mode is LiveMp ==> {
                        &&& *reader == start_reader
                        &&& 2 * orig_pub <= active.mp.unwrap().cursor.head_tok@.head_pos
                            <= 2 * (orig_pub + *total as int)
                    },
                    sink.sink_ready(view@),
                    *total <= TransferBound::steps(bound, limit),
                    bound matches Some(b) ==> b.bounds(core, orig_pub),
                    crate::queues::queue::sink::sink_has_budget(sink, (TransferBound::steps(bound, limit) - *total) as nat),
                    forall |x: &T| #[trigger] call_requires(*inspect, (x,)),
                    result.0 == (result.1@ is Accepted),
                    result.0 ==> *total == start_total + 1
                        && !unified_front_ready(core, *active, *reader),
                    !result.0 ==> *total == start_total,
                    core.consumer_mode() is LiveMp && result.1@ is Empty ==> {
                        let cursor = active.mp.unwrap().cursor;
                        &&& !visible
                        &&& cursor.vacancy matches Some(read)
                        &&& read.observed(core.mp_live_shared().constant())
                        &&& read.position() == orig_pub + *total as int
                        &&& read.observed_from().contains(start_view)
                        &&& read.observed_at() == view@
                    },
                    start_front_ready ==> !(result.1@ is Empty),
                    result.1@ is Empty ==> {
                        &&& *sink == start_sink
                        &&& *inspect == start_inspect
                        &&& !unified_front_ready(core, *active, *reader)
                        &&& result.2@.is_none()
                        &&& (mode is Spsc ==> (
                            result.3@ matches Some(e)
                            && e.registry() == core.spsc_registry_id()
                            && e.ticket() == orig_pub + start_total as int
                            && e.observed_from().contains(start_view)
                            && view@.contains(e.observed_from())
                        ))
                        &&& (!(mode is Spsc) ==> result.3@.is_none())
                    },
                    mode is Spsc ==> {
                        &&& (forall |i: int| #[trigger] claims.contains_key(i) <==> 0 <= i < *total as int)
                        &&& (forall |i: int| 0 <= i < start_total as int ==> #[trigger] claims[i] == start_claims[i])
                        &&& (forall |i: int| 0 <= i < *total as int ==> {
                            let c = #[trigger] claims[i];
                            &&& c.registry() == core.spsc_registry_id()
                            &&& c.record().ticket == orig_pub + i
                        })
                    },
                    !(mode is Spsc) ==> claims.dom().is_empty(),
                    mode is LiveMp ==> {
                        let key = core.mp_live_shared().constant();
                        &&& (forall |i: int| #[trigger] mp_receipts.contains_key(i) <==> 0 <= i < *total as int)
                        &&& (forall |i: int| 0 <= i < start_total as int ==> #[trigger] mp_receipts[i] == start_mp_receipts[i])
                        &&& (forall |i: int| 0 <= i < *total as int ==> {
                            let r = #[trigger] mp_receipts[i];
                            &&& observations::pub_issued(r, key.pub_log)
                            &&& (start_total as int <= i ==> view@.contains(r.1@.4))
                            &&& r.1@.0 == orig_pub + i
                        })
                    },
                    !(mode is LiveMp) ==> mp_receipts.dom().is_empty(),
                    result.1@ matches TransferStep::Accepted { accepted_before, accepted_after } ==> {
                        let item = if mode is Spsc {
                            S::item(claims[start_total as int].record().payload)
                        } else {
                            mp_receipts[start_total as int].1@.3
                        };
                        &&& result.3@.is_none()
                        &&& accepted_before.contains(start_view)
                        &&& accepted_after.contains(accepted_before)
                        &&& view@.contains(accepted_after)
                        &&& K::sink_accepted(&start_sink, sink, item, accepted_before, accepted_after)
                        &&& (mode is LiveMp ==> accepted_before.contains(mp_receipts[start_total as int].1@.4))
                        &&& (mode is Spsc ==> accepted_before.contains(claims[start_total as int].record().message.message))
                        &&& result.2@ matches Some(ins)
                            && ins.0 == start_inspect
                            && ins.2 == *inspect
                            && ins.2 == ins.0
                            && ins.1 == item
                    },
                    result.1@ is Refused ==> *total < TransferBound::steps(bound, limit),
                    mode is Spsc && bound.is_some() ==> (
                        result.1@ matches TransferStep::Refused { refused_item, .. } ==> (
                            bound.unwrap().recorded_item(*total as int) matches Some(recorded)
                            ==> refused_item == recorded)
                    ),
                    spsc_rollback.contains_key(()) == (mode is Spsc && result.1@ is Refused),
                    spsc_rollback.contains_key(()) ==> {
                        let r = spsc_rollback[()];
                        &&& r.registry() == core.spsc_registry_id()
                        &&& r.ticket() == orig_pub + *total as int
                        &&& result.1@ matches TransferStep::Refused { refused_item, refused_before, .. }
                            && r.item() == refused_item && refused_before.contains(r.published_view())
                    },
                    rollback.contains_key(()) == (mode is LiveMp && result.1@ is Refused),
                    rollback.contains_key(()) ==> {
                        let r = rollback[()];
                        &&& observations::pub_issued(r, core.mp_live_shared().constant().pub_log)
                        &&& r.1@.0 == orig_pub + *total as int
                        &&& result.1@ matches TransferStep::Refused { refused_item, refused_before, .. }
                            && r.1@.3 == refused_item && refused_before.contains(r.1@.4)
                    },
                    result.1@ matches TransferStep::Refused { refused_item, refused_before, refused_after } ==> {
                        &&& result.3@.is_none()
                        &&& (mode is Spsc ==> reader.unwrap()@.republished)
                        &&& refused_before.contains(start_view)
                        &&& refused_after.contains(refused_before)
                        &&& view@.contains(refused_after)
                        &&& K::sink_refused(&start_sink, sink, refused_item, refused_before, refused_after)
                        &&& result.2@ matches Some(ins)
                            && ins.0 == start_inspect
                            && ins.2 == *inspect
                            && ins.2 == ins.0
                            && ins.1 == refused_item
                    },
                    result.2@ matches Some((_, ins_item, _)) ==>
                        exists |v: &T| *v == ins_item && #[trigger] call_ensures(start_inspect, (v,), ()),
                decreases if crossed { 0nat } else { 1nat },
            {
                let ghost iter_view = view@;
                // SAFETY: The sole consumer owns the active cursor.
                let (tag, step, step_ins, step_empty) = unsafe {
                    Self::sc_transfer_slot_attempt(
                        core, sink, inspect, head, total, limit,
                        Tracked(&mut *head_cursor), Tracked(&mut *active), Tracked(&mut *reader),
                        Tracked(&mut *view), Tracked(&mut *claims), Tracked(&mut *mp_receipts),
                        Tracked(bound), Tracked(&mut *rollback), Tracked(&mut *spsc_rollback), Ghost(orig_pub), Ghost(crossed),
                    )
                };
                proof {
                    ThreadView::contains_trans(view@, iter_view, start_view);
                    if let Some(e) = &step_empty@ {
                        ThreadView::contains_trans(e.observed_from(), iter_view, start_view);
                    }
                }
                if tag != 0u8 {
                    proof {
                        match step@ {
                            TransferStep::Accepted { accepted_before, .. } => {
                                ThreadView::contains_trans(accepted_before, iter_view, start_view);
                            }
                            TransferStep::Refused { refused_before, .. } => {
                                ThreadView::contains_trans(refused_before, iter_view, start_view);
                            }
                            _ => {}
                        }
                    }
                    result = (tag == 1u8, step, step_ins, step_empty);
                    break;
                }
                proof { crossed = true; }
            }
        }
        result
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ScPollSlotAttempt<T, S> for Core<T, S> {
    #[inline]
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn sc_poll_slot_attempt(
        core: &Core<T, S>,
        head: i64,
        _active: Tracked<&mut UnifiedActiveFront<T, S>>,
        _reader: Tracked<&mut Option<PhysicalReader>>,
        _view: Tracked<&mut ViewSeen>,
        _orig_pub: Ghost<int>,
        _crossed: Ghost<bool>,
    ) -> PollAttemptResult<T, S> {
        proof_decl! {
            let tracked active = _active.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let ghost orig_pub = _orig_pub@;
            let ghost crossed = _crossed@;
            core.expose_consumer_mode();
            let ghost mode = core.consumer_mode();
            let tracked (spsc_inv, mp_inv, bmp_inv, inactive_marker, spsc_shared_opt, spsc_reg_opt) =
                core.borrow_unified_invs();
            let tracked mut bmp_access_opt = None;
            let ghost iter_view = view@;
            let ghost iter_slots = unified_active_slots(core, *active);
            let ghost slot_idx = core.slot_index(head);

            let tracked mut spsc_cursor_rest: Option<(
                crate::queues::core::storage::PointsTo<*mut Chunk<T, S>>,
                Frac<ChunkLease<T, S>>,
                vstd::shared::Shared<crate::queues::verus::entry_markers::MarkerInvariant>,
                crate::queues::verus::entry_markers::EntrySeen,
                SpscTicketInstance,
                crate::queues::verus::chunk_window::SideRight,
                Ghost<ThreadView>,
            )> = None;
            let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
            let tracked mut inst_opt: Option<SpscTicketInstance> = None;
            let tracked mut spsc_held_in: Option<SpscHeldFront<T, S>> = None;
            let tracked mut mp_cursor_opt: Option<MpConsumerCursor<T, S>> = None;
            let tracked mut mp_share_holder: Option<ConsumerShare<T, S>> = None;
            let tracked mut mp_held_in: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
            let tracked mut bounded_pair: Option<(&ChunkLease<T, S>, &crate::queues::core::storage::PointsTo<*mut Chunk<T, S>>)> = None;

            match mode {
                ConsumerMode::Spsc => {
                    let tracked mut sa = active.spsc.tracked_take();
                    spsc_held_in = sa.held;
                    if core.configuration().bounded_mode() {
                        let ghost meta = core.bounded_meta_opt().unwrap();
                        let tracked initial = core.bounded_chunk.borrow().tracked_borrow();
                        let tracked pair = initial.head_loan(
                            core.head_chunk_id(), core.tail_chunk_loc(),
                            meta.binding.pointer(), meta.binding.slot_values(),
                        );
                        ThreadView::contains_trans(view@, initial.seen(), pair.0.initialized_at());
                        bounded_pair = Some(pair);
                    } else {
                        let tracked ConsumerCursor {
                            head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                        } = sa.cursor.tracked_take();
                        ThreadView::contains_trans(iter_view, c_seen, share.resource().initialized_at());
                        inst_opt = Some(instance.clone());
                        rmeta_opt = Some(rmeta);
                        spsc_cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
                    }
                }
                ConsumerMode::LiveMp => {
                    let tracked MpActiveFront { mut cursor, held } = active.mp.tracked_take();
                    let tracked sh = cursor.share.tracked_take();
                    let ghost meta = cursor.gen_receipt.1@.1;
                    meta.key.index_is_mod(orig_pub);
                    assert(meta.key.index(orig_pub) as int == slot_idx);
                    if core.configuration().bounded_mode() {
                        let ghost key = core.mp_live_shared().constant();
                        let tracked initial = core.bounded_chunk.borrow().tracked_borrow();
                        let tracked pair = initial.head_loan(
                            core.head_chunk_id(), core.tail_chunk_loc(),
                            key.first_pointer, key.first_slots,
                        );
                        bounded_pair = Some(pair);
                    }
                    mp_share_holder = Some(sh);
                    mp_cursor_opt = Some(cursor);
                    mp_held_in = held;
                }
                ConsumerMode::BoundedMp => {
                    let tracked bmp = core.borrow_bounded_mp_protocol();
                    bmp.expose_key();
                    bmp_access_opt = Some(bmp);
                    bmp.key().life_key.index_is_mod(orig_pub);
                    assert(bmp.key().life_key.index(orig_pub) as int == slot_idx);
                    let tracked initial = core.bounded_chunk.borrow().tracked_borrow();
                    let tracked pair = initial.head_loan(
                        core.head_chunk_id(), core.tail_chunk_loc(),
                        bmp.binding().pointer(), bmp.binding().slot_values(),
                    );
                    ThreadView::contains_trans(view@, initial.seen(), pair.0.initialized_at());
                    bounded_pair = Some(pair);
                }
            }
        }
        let chunk_ptr = {
            proof_decl! {
                let tracked head_chunk_ref: &crate::queues::core::storage::PointsTo<*mut Chunk<T, S>> =
                    if core.configuration().bounded_mode() {
                        bounded_pair.tracked_borrow().1
                    } else if mode is Spsc {
                        &spsc_cursor_rest.tracked_borrow().0
                    } else {
                        mp_cursor_opt.tracked_borrow().head_chunk.tracked_borrow()
                    };
            }
            // SAFETY: The sole consumer owns its head cursor and the matched chunk allocation stays live.
            unsafe {
                proof_with! { Tracked(head_chunk_ref) }
                padded_get(&core.consumer).read_chunk()
            }
        };
        proof_decl! {
            let tracked lease_ref: &ChunkLease<T, S> = if core.configuration().bounded_mode() {
                bounded_pair.tracked_borrow().0
            } else if mode is Spsc {
                spsc_cursor_rest.tracked_borrow().1.borrow()
            } else {
                mp_share_holder.tracked_borrow().borrow().0.tracked_borrow()
            };
            let ghost mp_share_ghost: Option<ConsumerShare<T, S>> = match &mp_share_holder {
                Some(sh) => Some(*sh),
                None => None,
            };
        }
        let chunk = verus_exec_expr! { unsafe {
            borrow_raw(chunk_ptr, Tracked(lease_ref), Tracked(&*view))
        } };
        // SAFETY: `head` indexes within the current chunk's power-of-two ring.
        let slot = unsafe { core.slot_at(chunk, head) };
        proof_decl! {
            assert(*slot == iter_slots[slot_idx]);
            if mode is Spsc && core.configuration().bounded_mode() {
                if let Some(hf) = &spsc_held_in {
                    assert(hf.word_loan_matches(spsc_shared_opt.unwrap(), reader.unwrap()));
                    assert(hf.valid_for(spsc_shared_opt.unwrap(), spsc_reg_opt.unwrap().id(), iter_slots, reader.unwrap(), view@, false));
                }
            }
        }
        // SAFETY: The sole consumer borrows the current head slot.
        let (state, _obs) = verus_exec_expr! { unsafe {
            slot.observe_unified::<Chunk<T, S>>(
                Ghost(mode),
                Tracked(spsc_inv),
                Tracked(mp_inv),
                Tracked(bmp_inv),
                Tracked(spsc_shared_opt),
                Tracked(spsc_reg_opt),
                Tracked(bmp_access_opt),
                Tracked(&mut *reader),
                Tracked(&mut rmeta_opt),
                Tracked(inst_opt),
                Tracked(spsc_held_in),
                Tracked(&mut mp_cursor_opt),
                Ghost(mp_share_ghost),
                Tracked(mp_held_in),
                Tracked(&mut *view),
                Ghost(iter_slots),
                Ghost(false),
            )
        } };
        match state {
            FULL => {
                proof_decl! {
                    let ghost after_obs = view@;
                    let tracked obs = _obs.get();
                    let tracked mut spsc_held_take: Option<SpscHeldFront<T, S>> = None;
                    let tracked mut inst_take: Option<SpscTicketInstance> = None;
                    let tracked mut mp_held_take: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
                    let tracked mut bmp_held_take: Option<UnifiedBmpHeld<T, S, Chunk<T, S>>> = None;
                    let ghost mut mp_cursor_before_take: Option<MpConsumerCursor<T, S>> = None;
                    let ghost mut mp_held_before_take: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
                    match mode {
                        ConsumerMode::Spsc => {
                            let tracked hf = obs.spsc.tracked_unwrap().full.tracked_unwrap();
                            let tracked reg = spsc_reg_opt.tracked_unwrap();
                            S::spsc_parked_front_facts(
                                iter_slots, reg.id(), reader.unwrap()@.claim.unwrap(), after_obs, hf.front,
                            );
                            ThreadView::contains_trans(after_obs, hf.front.message.message, hf.front.claim.record().message.message);
                            S::spsc_parked_front_claim_facts(
                                iter_slots, reg.id(), reader.unwrap()@.claim.unwrap(), after_obs, hf.front,
                            );
                            if core.configuration().bounded_mode() {
                                ThreadView::contains_trans(after_obs, iter_view, core.initial_allocation_view().unwrap());
                                assert(hf.word_loan_matches(spsc_shared_opt.unwrap(), reader.unwrap()));
                            } else {
                                inst_take = Some(spsc_cursor_rest.tracked_borrow().4.clone());
                            }
                            spsc_held_take = Some(hf);
                        }
                        ConsumerMode::LiveMp => {
                            let tracked h = obs.mp_held.tracked_unwrap();
                            mp_cursor_before_take = mp_cursor_opt;
                            mp_held_before_take = Some(h);
                            mp_held_take = Some(h);
                        }
                        ConsumerMode::BoundedMp => {
                            let tracked bh = obs.bmp_held.tracked_unwrap();
                            bmp_held_take = Some(bh);
                        }
                    }
                }
                // SAFETY: The sole consumer owns the claimed front slot on the same `slot` reference.
                let (item, _take_out) = verus_exec_expr! { unsafe {
                    slot.take_poll_unified::<Chunk<T, S>>(
                        Ghost(mode),
                        Tracked(spsc_inv),
                        Tracked(mp_inv),
                        Tracked(bmp_inv),
                        Tracked(spsc_shared_opt),
                        Tracked(spsc_reg_opt),
                        Tracked(bmp_access_opt),
                        Tracked(&mut *reader),
                        Tracked(&mut rmeta_opt),
                        Tracked(inst_take),
                        Tracked(spsc_held_take),
                        Tracked(&mut mp_cursor_opt),
                        Tracked(mp_held_take),
                        Tracked(bmp_held_take),
                        Tracked(&mut *view),
                        Ghost(iter_slots),
                    )
                } };
                proof_decl! {
                    ThreadView::contains_trans(view@, after_obs, iter_view);
                    let tracked take_out = _take_out.get();
                    let tracked mut out_claim_val: Option<SpscClaimed<S>> = None;
                    let tracked mut out_mp_val: Option<PubReceipt<T>> = None;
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
                                next_c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                                Some(next_c)
                            } else {
                                ThreadView::contains_trans(view@, after_obs, core.initial_allocation_view().unwrap());
                                None
                            };
                            active.spsc = Some(SpscActiveFront {
                                cursor: cursor_out,
                                held: None,
                            });
                            ThreadView::contains_trans(view@, after_obs, take_out.spsc.unwrap().record().message.message);
                            out_claim_val = take_out.spsc;
                        }
                        ConsumerMode::LiveMp => {
                            let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                            let tracked sh = mp_share_holder.tracked_unwrap();
                            cur.share = Some(sh);
                            mp_cursor_restore_active_after_consume(
                                core, mp_cursor_before_take.unwrap(), mp_held_before_take, cur, sh, after_obs, view@,
                            );
                            active.mp = Some(MpActiveFront {
                                cursor: cur,
                                held: None,
                            });
                            out_mp_val = take_out.mp;
                        }
                        ConsumerMode::BoundedMp => {
                            active.bmp_held = None;
                        }
                    }
                }
                (
                    1u8,
                    Some(item),
                    verus_exec_expr! { Tracked(out_claim_val) },
                    verus_exec_expr! { Tracked(None) },
                    verus_exec_expr! { Tracked(out_mp_val) },
                )
            }
            LINK => {
                proof_decl! {
                    let tracked obs = _obs.get();
                    assert(!(mode is BoundedMp));
                    assert(!core.configuration().bounded_mode());
                    let ghost is_mp = mode is LiveMp;
                    let tracked mut rebuilt_spsc_cursor: Option<ConsumerCursor<T, S>> = None;
                    let tracked mut spsc_proto_opt = None;
                    let tracked mut spsc_obs_opt = None;
                    let tracked mut mp_ring_opt = None;
                    let tracked mut mp_ret_opt = None;
                    let tracked mut mp_cur_adv = mp_cursor_opt;
                    if !is_mp {
                        assert(!crossed);
                        let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                            spsc_cursor_rest.tracked_unwrap();
                        let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                        let tracked c = ConsumerCursor {
                            head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                        };
                        let tracked proto = core.borrow_growing_protocol();
                        let tracked link_obs = obs.spsc.tracked_unwrap().link.tracked_unwrap();
                        ThreadView::contains_trans(view@, iter_view, c.seen);
                        spsc_obs_opt = Some(link_obs);
                        rebuilt_spsc_cursor = Some(c);
                        spsc_proto_opt = Some(proto);
                    } else {
                        assert(!crossed);
                        let tracked proto = core.borrow_mp_protocol();
                        let ghost key = proto.shared@.constant();
                        core.expose_growing_recycler();
                        mp_ring_opt = Some(proto.ring.tracked_borrow().borrow());
                        let tracked ret = obs.mp_link.tracked_unwrap();
                        let tracked cur_ref = mp_cur_adv.tracked_borrow();
                        ThreadView::contains_trans(view@, iter_view, key.base);
                        ThreadView::contains_trans(view@, iter_view, cur_ref.head_tok@.head_view);
                        ThreadView::contains_trans(view@, iter_view, cur_ref.give.unwrap()@.view);
                        ThreadView::contains_trans(view@, iter_view, ret.old_meta.owner.1@.initialized_at());
                        ret.old_meta.key.index_is_mod(orig_pub);
                        assert(ret.link_slot as int == slot_idx);
                        mp_ret_opt = Some(ret);
                    }
                    let ghost before_adv = view@;
                    let tracked out_spsc_cursor;
                    let tracked out_mp_cursor;
                    let tracked _out_head_read;
                }
                // SAFETY: The growing consumer acquired LINK at `head` on its owned current chunk.
                unsafe {
                    proof_with! {
                        Ghost(is_mp),
                        Tracked(spsc_inv),
                        Tracked(mp_inv),
                        Tracked(bmp_inv),
                        Tracked(inactive_marker),
                        Tracked(spsc_proto_opt),
                        Tracked(&mut *reader),
                        Tracked(rebuilt_spsc_cursor),
                        Tracked(spsc_obs_opt),
                        Tracked(mp_ring_opt),
                        Tracked(mp_cur_adv),
                        Tracked(mp_share_holder),
                        Tracked(mp_ret_opt),
                        Tracked(&mut *view)
                        => (Tracked(out_spsc_cursor), Tracked(out_mp_cursor), Tracked(_out_head_read))
                    }
                    core.sc_advance_chunk_unified(chunk_ptr, head);
                }
                proof_decl! {
                    ThreadView::contains_trans(view@, before_adv, iter_view);
                    if !is_mp {
                        let tracked nc = out_spsc_cursor.tracked_unwrap();
                        active.spsc = Some(SpscActiveFront {
                            cursor: Some(nc),
                            held: None,
                        });
                    } else {
                        let tracked fcur = out_mp_cursor.tracked_unwrap();
                        if fcur.expected.is_some() && iter_view.contains(fcur.expected.unwrap().1@.4) {
                            ThreadView::contains_trans(view@, iter_view, fcur.expected.unwrap().1@.4);
                        }
                        active.mp = Some(MpActiveFront {
                            cursor: fcur,
                            held: None,
                        });
                    }
                }
                (
                    0u8,
                    None,
                    verus_exec_expr! { Tracked(None) },
                    verus_exec_expr! { Tracked(None) },
                    verus_exec_expr! { Tracked(None) },
                )
            }
            _ => {
                proof_decl! {
                    let tracked obs = _obs.get();
                    let tracked mut out_empty_val: Option<EmptyObservation> = None;
                    match mode {
                        ConsumerMode::Spsc => {
                            let tracked empty_obs = obs.spsc.tracked_unwrap().empty.tracked_unwrap();
                            let tracked cursor_out = if !core.configuration().bounded_mode() {
                                let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                                    spsc_cursor_rest.tracked_unwrap();
                                let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                                let tracked c = ConsumerCursor {
                                    head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                                };
                                let tracked proto = core.borrow_growing_protocol();
                                c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                                Some(c)
                            } else {
                                ThreadView::contains_trans(view@, iter_view, core.initial_allocation_view().unwrap());
                                None
                            };
                            active.spsc = Some(SpscActiveFront {
                                cursor: cursor_out,
                                held: None,
                            });
                            out_empty_val = Some(empty_obs);
                        }
                        ConsumerMode::LiveMp => {
                            let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                            cur.share = mp_share_holder;
                            active.mp = Some(MpActiveFront {
                                cursor: cur,
                                held: None,
                            });
                        }
                        ConsumerMode::BoundedMp => {
                            active.bmp_held = None;
                        }
                    }
                }
                (
                    2u8,
                    None,
                    verus_exec_expr! { Tracked(None) },
                    verus_exec_expr! { Tracked(out_empty_val) },
                    verus_exec_expr! { Tracked(None) },
                )
            }
        }
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ScPeekWithAttempt<T, S> for Core<T, S> {
    #[inline]
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn sc_peek_with_attempt<R, F: FnOnce(&T) -> R>(
        core: &Core<T, S>,
        head: i64,
        look: F,
        _active: Tracked<&mut UnifiedActiveFront<T, S>>,
        _reader: Tracked<&mut Option<PhysicalReader>>,
        _view: Tracked<&mut ViewSeen>,
        _orig_pub: Ghost<int>,
        _crossed: Ghost<bool>,
    ) -> PeekWithAttemptResult<T, R, F> {
        proof_decl! {
            let tracked active = _active.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let ghost orig_pub = _orig_pub@;
            let ghost crossed = _crossed@;
            let ghost orig_look = look;
            core.expose_consumer_mode();
            let ghost mode = core.consumer_mode();
            let tracked (spsc_inv, mp_inv, bmp_inv, inactive_marker, spsc_shared_opt, spsc_reg_opt) =
                core.borrow_unified_invs();
            let tracked mut bmp_access_opt = None;
            let ghost iter_view = view@;
            let ghost iter_slots = unified_active_slots(core, *active);
            let ghost slot_idx = core.slot_index(head);

            let tracked mut spsc_cursor_rest: Option<(
                crate::queues::core::storage::PointsTo<*mut Chunk<T, S>>,
                Frac<ChunkLease<T, S>>,
                vstd::shared::Shared<crate::queues::verus::entry_markers::MarkerInvariant>,
                crate::queues::verus::entry_markers::EntrySeen,
                SpscTicketInstance,
                crate::queues::verus::chunk_window::SideRight,
                Ghost<ThreadView>,
            )> = None;
            let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
            let tracked mut inst_opt: Option<SpscTicketInstance> = None;
            let tracked mut spsc_held_in: Option<SpscHeldFront<T, S>> = None;
            let tracked mut mp_cursor_opt: Option<MpConsumerCursor<T, S>> = None;
            let tracked mut mp_share_holder: Option<ConsumerShare<T, S>> = None;
            let tracked mut mp_held_in: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
            let tracked mut bounded_pair: Option<(&ChunkLease<T, S>, &crate::queues::core::storage::PointsTo<*mut Chunk<T, S>>)> = None;

            match mode {
                ConsumerMode::Spsc => {
                    let tracked mut sa = active.spsc.tracked_take();
                    spsc_held_in = sa.held;
                    if core.configuration().bounded_mode() {
                        let ghost meta = core.bounded_meta_opt().unwrap();
                        let tracked initial = core.bounded_chunk.borrow().tracked_borrow();
                        let tracked pair = initial.head_loan(
                            core.head_chunk_id(), core.tail_chunk_loc(),
                            meta.binding.pointer(), meta.binding.slot_values(),
                        );
                        ThreadView::contains_trans(view@, initial.seen(), pair.0.initialized_at());
                        bounded_pair = Some(pair);
                    } else {
                        let tracked ConsumerCursor {
                            head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                        } = sa.cursor.tracked_take();
                        ThreadView::contains_trans(iter_view, c_seen, share.resource().initialized_at());
                        inst_opt = Some(instance.clone());
                        rmeta_opt = Some(rmeta);
                        spsc_cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
                    }
                }
                ConsumerMode::LiveMp => {
                    let tracked MpActiveFront { mut cursor, held } = active.mp.tracked_take();
                    let tracked sh = cursor.share.tracked_take();
                    let ghost meta = cursor.gen_receipt.1@.1;
                    meta.key.index_is_mod(orig_pub);
                    assert(meta.key.index(orig_pub) as int == slot_idx);
                    if core.configuration().bounded_mode() {
                        let ghost key = core.mp_live_shared().constant();
                        let tracked initial = core.bounded_chunk.borrow().tracked_borrow();
                        let tracked pair = initial.head_loan(
                            core.head_chunk_id(), core.tail_chunk_loc(),
                            key.first_pointer, key.first_slots,
                        );
                        bounded_pair = Some(pair);
                    }
                    mp_share_holder = Some(sh);
                    mp_cursor_opt = Some(cursor);
                    mp_held_in = held;
                }
                ConsumerMode::BoundedMp => {
                    let tracked bmp = core.borrow_bounded_mp_protocol();
                    bmp.expose_key();
                    bmp_access_opt = Some(bmp);
                    bmp.key().life_key.index_is_mod(orig_pub);
                    assert(bmp.key().life_key.index(orig_pub) as int == slot_idx);
                    let tracked initial = core.bounded_chunk.borrow().tracked_borrow();
                    let tracked pair = initial.head_loan(
                        core.head_chunk_id(), core.tail_chunk_loc(),
                        bmp.binding().pointer(), bmp.binding().slot_values(),
                    );
                    ThreadView::contains_trans(view@, initial.seen(), pair.0.initialized_at());
                    bounded_pair = Some(pair);
                }
            }
        }
        let chunk_ptr = {
            proof_decl! {
                let tracked head_chunk_ref: &crate::queues::core::storage::PointsTo<*mut Chunk<T, S>> =
                    if core.configuration().bounded_mode() {
                        bounded_pair.tracked_borrow().1
                    } else if mode is Spsc {
                        &spsc_cursor_rest.tracked_borrow().0
                    } else {
                        mp_cursor_opt.tracked_borrow().head_chunk.tracked_borrow()
                    };
            }
            // SAFETY: The sole consumer owns its head cursor and the matched chunk allocation stays live.
            unsafe {
                proof_with! { Tracked(head_chunk_ref) }
                padded_get(&core.consumer).read_chunk()
            }
        };
        proof_decl! {
            let tracked lease_ref: &ChunkLease<T, S> = if core.configuration().bounded_mode() {
                bounded_pair.tracked_borrow().0
            } else if mode is Spsc {
                spsc_cursor_rest.tracked_borrow().1.borrow()
            } else {
                mp_share_holder.tracked_borrow().borrow().0.tracked_borrow()
            };
            let ghost mp_share_ghost: Option<ConsumerShare<T, S>> = match &mp_share_holder {
                Some(sh) => Some(*sh),
                None => None,
            };
        }
        let chunk = verus_exec_expr! { unsafe {
            borrow_raw(chunk_ptr, Tracked(lease_ref), Tracked(&*view))
        } };
        // SAFETY: `head` indexes within the current chunk's power-of-two ring.
        let slot = unsafe { core.slot_at(chunk, head) };
        proof_decl! {
            assert(*slot == iter_slots[slot_idx]);
            if mode is Spsc && core.configuration().bounded_mode() {
                if let Some(hf) = &spsc_held_in {
                    assert(hf.word_loan_matches(spsc_shared_opt.unwrap(), reader.unwrap()));
                    assert(hf.valid_for(spsc_shared_opt.unwrap(), spsc_reg_opt.unwrap().id(), iter_slots, reader.unwrap(), view@, false));
                }
            }
        }
        // SAFETY: The sole consumer borrows the current head slot.
        let (state, _obs) = verus_exec_expr! { unsafe {
            slot.observe_unified::<Chunk<T, S>>(
                Ghost(mode),
                Tracked(spsc_inv),
                Tracked(mp_inv),
                Tracked(bmp_inv),
                Tracked(spsc_shared_opt),
                Tracked(spsc_reg_opt),
                Tracked(bmp_access_opt),
                Tracked(&mut *reader),
                Tracked(&mut rmeta_opt),
                Tracked(inst_opt),
                Tracked(spsc_held_in),
                Tracked(&mut mp_cursor_opt),
                Ghost(mp_share_ghost),
                Tracked(mp_held_in),
                Tracked(&mut *view),
                Ghost(iter_slots),
                Ghost(true),
            )
        } };
        match state {
            FULL => {
                proof_decl! {
                    let ghost after_obs = view@;
                    let tracked obs = _obs.get();
                    let tracked mut spsc_hf: Option<SpscHeldFront<T, S>> = None;
                    let tracked mut mp_h: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
                    let tracked mut bmp_h: Option<UnifiedBmpHeld<T, S, Chunk<T, S>>> = None;
                    match mode {
                        ConsumerMode::Spsc => {
                            let tracked hf = obs.spsc.tracked_unwrap().full.tracked_unwrap();
                            if core.configuration().bounded_mode() {
                                ThreadView::contains_trans(after_obs, iter_view, core.initial_allocation_view().unwrap());
                                assert(hf.word_loan_matches(spsc_shared_opt.unwrap(), reader.unwrap()));
                            }
                            spsc_hf = Some(hf);
                        }
                        ConsumerMode::LiveMp => {
                            mp_h = Some(obs.mp_held.tracked_unwrap());
                        }
                        ConsumerMode::BoundedMp => {
                            bmp_h = Some(obs.bmp_held.tracked_unwrap());
                        }
                    }
                    let ghost peeked_item: T;
                    let ghost look_witness: &T;
                }
                let r = {
                    proof_decl! {
                        let tracked view_ref = &*view;
                        let tracked (readable_ref, word_loan_ref): (
                            &S::FrontReadable,
                            Option<&AtomicPointsTo<S::MarkerWord>>,
                        ) = match mode {
                            ConsumerMode::Spsc => {
                                let tracked reg = spsc_reg_opt.tracked_unwrap();
                                let tracked hf = spsc_hf.tracked_borrow();
                                S::spsc_parked_front_facts(
                                    iter_slots, reg.id(), reader.unwrap()@.claim.unwrap(), view_ref@, hf.front,
                                );
                                ThreadView::contains_trans(view_ref@, hf.front.message.message, hf.front.claim.record().message.message);
                                S::spsc_parked_front_claim_facts(
                                    iter_slots, reg.id(), reader.unwrap()@.claim.unwrap(), view_ref@, hf.front,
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
                                let tracked h = mp_h.tracked_borrow();
                                h.meta.point.get_timestamp_monotonic(view_ref@, h.meta.seen);
                                h.meta.point.covers_later(h.meta.msg.stamp, h.meta.seen, view_ref@);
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
                                let tracked bh = bmp_h.tracked_borrow();
                                S::front_readable_matches_implies_valid(
                                    slot, bh.readable, bh.meta.point, bh.meta.msg, bh.meta.occ.value,
                                    None, view_ref@,
                                );
                                (&bh.readable, None)
                            }
                        };
                    }
                    // SAFETY: The consumer carries prior clears and acquired this
                    // publication. The lease and word loan stay live through `look`.
                    let item_ref = verus_exec_expr! { unsafe {
                        slot.peek_front_readable(
                            Tracked(readable_ref), Tracked(word_loan_ref), Tracked(view_ref),
                        )
                    } };
                    proof! {
                        peeked_item = *item_ref;
                        look_witness = item_ref;
                    }
                    look(item_ref)
                };
                proof! {
                    match mode {
                        ConsumerMode::Spsc => {
                            let tracked cursor_out = if !core.configuration().bounded_mode() {
                                let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                                    spsc_cursor_rest.tracked_unwrap();
                                let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                                let tracked c = ConsumerCursor {
                                    head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                                };
                                let tracked proto = core.borrow_growing_protocol();
                                c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                                Some(c)
                            } else {
                                None
                            };
                            active.spsc = Some(SpscActiveFront {
                                cursor: cursor_out,
                                held: spsc_hf,
                            });
                        }
                        ConsumerMode::LiveMp => {
                            let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                            cur.share = mp_share_holder;
                            active.mp = Some(MpActiveFront {
                                cursor: cur,
                                held: mp_h,
                            });
                        }
                        ConsumerMode::BoundedMp => {
                            active.bmp_held = bmp_h;
                        }
                    }
                    let tracked rel_credit = create_open_invariant_credit();
                    core.release_unified_peek_loan(&mut *active, &mut *reader, &mut *view, rel_credit, true);
                    if mode is Spsc {
                        ThreadView::contains_trans(
                            view@, after_obs, active.spsc.unwrap().held.unwrap().front.claim.record().message.message,
                        );
                    }
                    ThreadView::contains_trans(view@, after_obs, iter_view);
                    assert(*look_witness == peeked_item && call_ensures(orig_look, (look_witness,), r));
                }
                proof_decl! { let ghost r_val = r; }
                let out: PeekWithAttemptResult<T, R, F> = (
                    Some(Ok(r)),
                    None,
                    verus_exec_expr! { Ghost(Some(peeked_item)) },
                    verus_exec_expr! { Tracked(None) },
                );
                proof! {
                    let ghost done_r = out.0->Some_0->Ok_0;
                    let ghost obs_item = out.2@->Some_0;
                    assert(done_r == r_val && obs_item == peeked_item);
                    assert(*look_witness == obs_item && call_ensures(orig_look, (look_witness,), done_r));
                    assert(exists |v: &T| *v == obs_item && #[trigger] call_ensures(orig_look, (v,), done_r));
                }
                out
            }
            LINK => {
                proof_decl! {
                    let tracked obs = _obs.get();
                    assert(!(mode is BoundedMp));
                    assert(!core.configuration().bounded_mode());
                    let ghost is_mp = mode is LiveMp;
                    let tracked mut rebuilt_spsc_cursor: Option<ConsumerCursor<T, S>> = None;
                    let tracked mut spsc_proto_opt = None;
                    let tracked mut spsc_obs_opt = None;
                    let tracked mut mp_ring_opt = None;
                    let tracked mut mp_ret_opt = None;
                    let tracked mut mp_cur_adv = mp_cursor_opt;
                    if !is_mp {
                        assert(!crossed);
                        let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                            spsc_cursor_rest.tracked_unwrap();
                        let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                        let tracked c = ConsumerCursor {
                            head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                        };
                        let tracked proto = core.borrow_growing_protocol();
                        let tracked link_obs = obs.spsc.tracked_unwrap().link.tracked_unwrap();
                        ThreadView::contains_trans(view@, iter_view, c.seen);
                        spsc_obs_opt = Some(link_obs);
                        rebuilt_spsc_cursor = Some(c);
                        spsc_proto_opt = Some(proto);
                    } else {
                        assert(!crossed);
                        let tracked proto = core.borrow_mp_protocol();
                        let ghost key = proto.shared@.constant();
                        core.expose_growing_recycler();
                        mp_ring_opt = Some(proto.ring.tracked_borrow().borrow());
                        let tracked ret = obs.mp_link.tracked_unwrap();
                        let tracked cur_ref = mp_cur_adv.tracked_borrow();
                        ThreadView::contains_trans(view@, iter_view, key.base);
                        ThreadView::contains_trans(view@, iter_view, cur_ref.head_tok@.head_view);
                        ThreadView::contains_trans(view@, iter_view, cur_ref.give.unwrap()@.view);
                        ThreadView::contains_trans(view@, iter_view, ret.old_meta.owner.1@.initialized_at());
                        ret.old_meta.key.index_is_mod(orig_pub);
                        assert(ret.link_slot as int == slot_idx);
                        mp_ret_opt = Some(ret);
                    }
                    let ghost before_adv = view@;
                    let tracked out_spsc_cursor;
                    let tracked out_mp_cursor;
                    let tracked _out_head_read;
                }
                // SAFETY: The growing consumer acquired LINK at `head` on its owned current chunk.
                unsafe {
                    proof_with! {
                        Ghost(is_mp),
                        Tracked(spsc_inv),
                        Tracked(mp_inv),
                        Tracked(bmp_inv),
                        Tracked(inactive_marker),
                        Tracked(spsc_proto_opt),
                        Tracked(&mut *reader),
                        Tracked(rebuilt_spsc_cursor),
                        Tracked(spsc_obs_opt),
                        Tracked(mp_ring_opt),
                        Tracked(mp_cur_adv),
                        Tracked(mp_share_holder),
                        Tracked(mp_ret_opt),
                        Tracked(&mut *view)
                        => (Tracked(out_spsc_cursor), Tracked(out_mp_cursor), Tracked(_out_head_read))
                    }
                    core.sc_advance_chunk_unified(chunk_ptr, head);
                }
                proof_decl! {
                    ThreadView::contains_trans(view@, before_adv, iter_view);
                    if !is_mp {
                        let tracked nc = out_spsc_cursor.tracked_unwrap();
                        active.spsc = Some(SpscActiveFront {
                            cursor: Some(nc),
                            held: None,
                        });
                    } else {
                        let tracked fcur = out_mp_cursor.tracked_unwrap();
                        if fcur.expected.is_some() && iter_view.contains(fcur.expected.unwrap().1@.4) {
                            ThreadView::contains_trans(view@, iter_view, fcur.expected.unwrap().1@.4);
                        }
                        active.mp = Some(MpActiveFront {
                            cursor: fcur,
                            held: None,
                        });
                    }
                }
                (
                    None,
                    Some(look),
                    verus_exec_expr! { Ghost(None) },
                    verus_exec_expr! { Tracked(None) },
                )
            }
            _ => {
                proof_decl! {
                    let tracked _obs_val = _obs.get();
                    let tracked mut out_empty: Option<EmptyObservation> = None;
                    match mode {
                        ConsumerMode::Spsc => {
                            out_empty = _obs_val.spsc.tracked_unwrap().empty;
                            let tracked cursor_out = if !core.configuration().bounded_mode() {
                                let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                                    spsc_cursor_rest.tracked_unwrap();
                                let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                                let tracked c = ConsumerCursor {
                                    head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                                };
                                let tracked proto = core.borrow_growing_protocol();
                                c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                                Some(c)
                            } else {
                                ThreadView::contains_trans(view@, iter_view, core.initial_allocation_view().unwrap());
                                None
                            };
                            active.spsc = Some(SpscActiveFront {
                                cursor: cursor_out,
                                held: None,
                            });
                        }
                        ConsumerMode::LiveMp => {
                            let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                            cur.share = mp_share_holder;
                            active.mp = Some(MpActiveFront {
                                cursor: cur,
                                held: None,
                            });
                        }
                        ConsumerMode::BoundedMp => {
                            active.bmp_held = None;
                        }
                    }
                }
                (
                    Some(Err(look)),
                    None,
                    verus_exec_expr! { Ghost(None) },
                    verus_exec_expr! { Tracked(out_empty) },
                )
            }
        }
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ScDrainSlotAttempt<T, S> for Core<T, S> {
    #[inline]
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn sc_drain_slot_attempt<F: FnMut(T), G: FnMut(&T) -> bool, D: DrainGuard>(
        core: &Core<T, S>,
        guard: &D,
        _payment: Tracked<&mut Payment>,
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
        _crossed: Ghost<bool>,
    ) -> DrainAttemptResult<T, F, G> {
        proof_decl! {
            let tracked payment = _payment.get();
            let tracked head_cursor = _head_cursor.get();
            let tracked active = _active.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked claims = _claims.get();
            let tracked mp_receipts = _mp_receipts.get();
            let ghost orig_pub = _orig_published@;
            let ghost crossed = _crossed@;
            let ghost cur_total = *total;
            let ghost orig_ticket = orig_pub + cur_total as int;
            core.expose_consumer_mode();
            let ghost mode = core.consumer_mode();
            let tracked (spsc_inv, mp_inv, bmp_inv, inactive_marker, spsc_shared_opt, spsc_reg_opt) =
                core.borrow_unified_invs();
            let tracked mut bmp_access_opt = None;
            let ghost iter_view = view@;
            let ghost iter_slots = unified_active_slots(core, *active);
            let ghost slot_idx = core.slot_index(*head);

            let tracked mut spsc_cursor_rest: Option<(
                crate::queues::core::storage::PointsTo<*mut Chunk<T, S>>,
                Frac<ChunkLease<T, S>>,
                vstd::shared::Shared<crate::queues::verus::entry_markers::MarkerInvariant>,
                crate::queues::verus::entry_markers::EntrySeen,
                SpscTicketInstance,
                crate::queues::verus::chunk_window::SideRight,
                Ghost<ThreadView>,
            )> = None;
            let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
            let tracked mut inst_opt: Option<SpscTicketInstance> = None;
            let tracked mut spsc_held_in: Option<SpscHeldFront<T, S>> = None;
            let tracked mut mp_cursor_opt: Option<MpConsumerCursor<T, S>> = None;
            let tracked mut mp_share_holder: Option<ConsumerShare<T, S>> = None;
            let tracked mut mp_held_in: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
            let tracked mut bounded_pair: Option<(&ChunkLease<T, S>, &crate::queues::core::storage::PointsTo<*mut Chunk<T, S>>)> = None;

            match mode {
                ConsumerMode::Spsc => {
                    let tracked mut sa = active.spsc.tracked_take();
                    spsc_held_in = sa.held;
                    if core.configuration().bounded_mode() {
                        let ghost meta = core.bounded_meta_opt().unwrap();
                        let tracked initial = core.bounded_chunk.borrow().tracked_borrow();
                        let tracked pair = initial.head_loan(
                            core.head_chunk_id(), core.tail_chunk_loc(),
                            meta.binding.pointer(), meta.binding.slot_values(),
                        );
                        ThreadView::contains_trans(view@, initial.seen(), pair.0.initialized_at());
                        bounded_pair = Some(pair);
                    } else {
                        let tracked ConsumerCursor {
                            head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                        } = sa.cursor.tracked_take();
                        ThreadView::contains_trans(iter_view, c_seen, share.resource().initialized_at());
                        inst_opt = Some(instance.clone());
                        rmeta_opt = Some(rmeta);
                        spsc_cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
                    }
                }
                ConsumerMode::LiveMp => {
                    let tracked MpActiveFront { mut cursor, held } = active.mp.tracked_take();
                    let tracked sh = cursor.share.tracked_take();
                    let ghost meta = cursor.gen_receipt.1@.1;
                    meta.key.index_is_mod(orig_ticket);
                    assert(meta.key.index(orig_ticket) as int == slot_idx);
                    if core.configuration().bounded_mode() {
                        let ghost key = core.mp_live_shared().constant();
                        let tracked initial = core.bounded_chunk.borrow().tracked_borrow();
                        let tracked pair = initial.head_loan(
                            core.head_chunk_id(), core.tail_chunk_loc(),
                            key.first_pointer, key.first_slots,
                        );
                        bounded_pair = Some(pair);
                    }
                    mp_share_holder = Some(sh);
                    mp_cursor_opt = Some(cursor);
                    mp_held_in = held;
                }
                ConsumerMode::BoundedMp => {
                    let tracked bmp = core.borrow_bounded_mp_protocol();
                    bmp.expose_key();
                    bmp_access_opt = Some(bmp);
                    bmp.key().life_key.index_is_mod(orig_ticket);
                    assert(bmp.key().life_key.index(orig_ticket) as int == slot_idx);
                    let tracked initial = core.bounded_chunk.borrow().tracked_borrow();
                    let tracked pair = initial.head_loan(
                        core.head_chunk_id(), core.tail_chunk_loc(),
                        bmp.binding().pointer(), bmp.binding().slot_values(),
                    );
                    ThreadView::contains_trans(view@, initial.seen(), pair.0.initialized_at());
                    bounded_pair = Some(pair);
                }
            }
        }
        let chunk_ptr = {
            proof_decl! {
                let tracked head_chunk_ref: &crate::queues::core::storage::PointsTo<*mut Chunk<T, S>> =
                    if core.configuration().bounded_mode() {
                        bounded_pair.tracked_borrow().1
                    } else if mode is Spsc {
                        &spsc_cursor_rest.tracked_borrow().0
                    } else {
                        mp_cursor_opt.tracked_borrow().head_chunk.tracked_borrow()
                    };
            }
            // SAFETY: The sole consumer owns its head cursor and the matched chunk allocation stays live.
            unsafe {
                proof_with! { Tracked(head_chunk_ref) }
                padded_get(&core.consumer).read_chunk()
            }
        };
        proof_decl! {
            let tracked lease_ref: &ChunkLease<T, S> = if core.configuration().bounded_mode() {
                bounded_pair.tracked_borrow().0
            } else if mode is Spsc {
                spsc_cursor_rest.tracked_borrow().1.borrow()
            } else {
                mp_share_holder.tracked_borrow().borrow().0.tracked_borrow()
            };
            let ghost mp_share_ghost: Option<ConsumerShare<T, S>> = match &mp_share_holder {
                Some(sh) => Some(*sh),
                None => None,
            };
        }
        let chunk = verus_exec_expr! { unsafe {
            borrow_raw(chunk_ptr, Tracked(lease_ref), Tracked(&*view))
        } };
        // SAFETY: `*head` indexes within the current chunk's power-of-two ring.
        let slot = unsafe { core.slot_at(chunk, *head) };
        proof_decl! {
            assert(*slot == iter_slots[slot_idx]);
            if mode is Spsc && core.configuration().bounded_mode() {
                if let Some(hf) = &spsc_held_in {
                    assert(hf.word_loan_matches(spsc_shared_opt.unwrap(), reader.unwrap()));
                    assert(hf.valid_for(spsc_shared_opt.unwrap(), spsc_reg_opt.unwrap().id(), iter_slots, reader.unwrap(), view@, false));
                }
            }
        }
        // SAFETY: The sole consumer borrows the current head slot.
        let (state, _obs) = verus_exec_expr! { unsafe {
            slot.observe_unified::<Chunk<T, S>>(
                Ghost(mode),
                Tracked(spsc_inv),
                Tracked(mp_inv),
                Tracked(bmp_inv),
                Tracked(spsc_shared_opt),
                Tracked(spsc_reg_opt),
                Tracked(bmp_access_opt),
                Tracked(&mut *reader),
                Tracked(&mut rmeta_opt),
                Tracked(inst_opt),
                Tracked(spsc_held_in),
                Tracked(&mut mp_cursor_opt),
                Ghost(mp_share_ghost),
                Tracked(mp_held_in),
                Tracked(&mut *view),
                Ghost(iter_slots),
                Ghost(true),
            )
        } };
        match state {
            FULL => {
                proof_decl! {
                    let ghost after_obs = view@;
                    let tracked obs = _obs.get();
                    let tracked mut spsc_hf: Option<SpscHeldFront<T, S>> = None;
                    let tracked mut mp_h: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
                    let tracked mut bmp_h: Option<UnifiedBmpHeld<T, S, Chunk<T, S>>> = None;
                    match mode {
                        ConsumerMode::Spsc => {
                            let tracked hf = obs.spsc.tracked_unwrap().full.tracked_unwrap();
                            if core.configuration().bounded_mode() {
                                ThreadView::contains_trans(after_obs, iter_view, core.initial_allocation_view().unwrap());
                                assert(hf.word_loan_matches(spsc_shared_opt.unwrap(), reader.unwrap()));
                            }
                            spsc_hf = Some(hf);
                        }
                        ConsumerMode::LiveMp => {
                            mp_h = Some(obs.mp_held.tracked_unwrap());
                        }
                        ConsumerMode::BoundedMp => {
                            bmp_h = Some(obs.bmp_held.tracked_unwrap());
                        }
                    }
                    let ghost stop_before = *stop;
                    let ghost peeked_item: T;
                    let ghost stop_witness: &T;
                }
                let should_stop = {
                    proof_decl! {
                        let tracked view_ref = &*view;
                        let tracked (readable_ref, word_loan_ref): (
                            &S::FrontReadable,
                            Option<&AtomicPointsTo<S::MarkerWord>>,
                        ) = match mode {
                            ConsumerMode::Spsc => {
                                let tracked reg = spsc_reg_opt.tracked_unwrap();
                                let tracked hf = spsc_hf.tracked_borrow();
                                S::spsc_parked_front_claim_facts(
                                    iter_slots, reg.id(), reader.unwrap()@.claim.unwrap(), view_ref@, hf.front,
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
                                let tracked h = mp_h.tracked_borrow();
                                h.meta.point.get_timestamp_monotonic(view_ref@, h.meta.seen);
                                h.meta.point.covers_later(h.meta.msg.stamp, h.meta.seen, view_ref@);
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
                                let tracked bh = bmp_h.tracked_borrow();
                                S::front_readable_matches_implies_valid(
                                    slot, bh.readable, bh.meta.point, bh.meta.msg, bh.meta.occ.value,
                                    None, view_ref@,
                                );
                                (&bh.readable, None)
                            }
                        };
                    }
                    // SAFETY: The consumer carries prior clears and acquired this
                    // publication. The lease and word loan stay live through `stop`.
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
                        match mode {
                            ConsumerMode::Spsc => {
                                let tracked cursor_out = if !core.configuration().bounded_mode() {
                                    let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                                        spsc_cursor_rest.tracked_unwrap();
                                    let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                                    let tracked c = ConsumerCursor {
                                        head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                                    };
                                    let tracked proto = core.borrow_growing_protocol();
                                    c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                                    Some(c)
                                } else {
                                    None
                                };
                                active.spsc = Some(SpscActiveFront {
                                    cursor: cursor_out,
                                    held: spsc_hf,
                                });
                            }
                            ConsumerMode::LiveMp => {
                                let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                                cur.share = mp_share_holder;
                                active.mp = Some(MpActiveFront {
                                    cursor: cur,
                                    held: mp_h,
                                });
                            }
                            ConsumerMode::BoundedMp => {
                                active.bmp_held = bmp_h;
                            }
                        }
                        let tracked restore_credit = create_open_invariant_credit();
                        core.release_unified_peek_loan(&mut *active, &mut *reader, &mut *view, restore_credit, true);
                        ThreadView::contains_trans(view@, after_obs, iter_view);
                        if mode is Spsc {
                            let tracked reg = spsc_reg_opt.tracked_unwrap();
                            let ghost cur_slots = unified_active_slots(core, *active);
                            S::spsc_parked_front_claim_facts(
                                cur_slots, reg.id(), reader.unwrap()@.claim.unwrap(), view@,
                                active.spsc.unwrap().held.unwrap().front,
                            );
                        }
                        assert(*stop_witness == peeked_item && call_ensures(stop_before, (stop_witness,), true));
                    }
                    return (
                        2u8,
                        verus_exec_expr! { Ghost(DrainStep::Stopped { stop_s0: stop_before, stop_item: peeked_item, stop_s1: stop_after }) },
                        verus_exec_expr! { Tracked(None) },
                    );
                }
                proof_decl! {
                    let tracked mut inst_take: Option<SpscTicketInstance> = None;
                    let ghost mut mp_cursor_before_take: Option<MpConsumerCursor<T, S>> = None;
                    let ghost mut mp_held_before_take: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
                    match mode {
                        ConsumerMode::Spsc => {
                            let tracked mut hf = spsc_hf.tracked_take();
                            let tracked shared = spsc_shared_opt.tracked_unwrap();
                            let tracked reg = spsc_reg_opt.tracked_unwrap();
                            S::spsc_parked_front_claim_facts(
                                iter_slots, reg.id(), reader.unwrap()@.claim.unwrap(), after_obs, hf.front,
                            );
                            S::spsc_parked_front_facts(
                                iter_slots, reg.id(), reader.unwrap()@.claim.unwrap(), after_obs, hf.front,
                            );
                            ThreadView::contains_trans(
                                after_obs, hf.front.message.message, hf.front.claim.record().message.message,
                            );
                            let tracked restore_credit = create_open_invariant_credit();
                            if core.configuration().bounded_mode() {
                                S::restore_held_word_spsc(
                                    shared, reader.tracked_borrow_mut(), None, None, &mut hf, restore_credit,
                                );
                            } else {
                                let tracked inst_restore = spsc_cursor_rest.tracked_borrow().4.clone();
                                inst_take = Some(spsc_cursor_rest.tracked_borrow().4.clone());
                                S::restore_held_word_spsc(
                                    shared, reader.tracked_borrow_mut(),
                                    Some(rmeta_opt.tracked_borrow()), Some(inst_restore), &mut hf, restore_credit,
                                );
                            }
                            spsc_hf = Some(hf);
                        }
                        ConsumerMode::LiveMp => {
                            let tracked mut h = mp_h.tracked_take();
                            if h.word_loan.is_some() {
                                let tracked proto = core.borrow_mp_protocol();
                                let tracked restore_credit = create_open_invariant_credit();
                                restore_mp_word_loan(
                                    proto.shared.borrow(),
                                    mp_cursor_opt.tracked_borrow_mut(),
                                    &mut h,
                                    restore_credit,
                                    slot,
                                    iter_slots,
                                    after_obs,
                                );
                            }
                            mp_cursor_before_take = mp_cursor_opt;
                            mp_held_before_take = Some(h);
                            mp_h = Some(h);
                        }
                        ConsumerMode::BoundedMp => {}
                    }
                }
                // SAFETY: The sole consumer owns the claimed front slot on the same `slot` reference.
                let (item, _take_out) = verus_exec_expr! { unsafe {
                    slot.take_poll_unified::<Chunk<T, S>>(
                        Ghost(mode),
                        Tracked(spsc_inv),
                        Tracked(mp_inv),
                        Tracked(bmp_inv),
                        Tracked(spsc_shared_opt),
                        Tracked(spsc_reg_opt),
                        Tracked(bmp_access_opt),
                        Tracked(&mut *reader),
                        Tracked(&mut rmeta_opt),
                        Tracked(inst_take),
                        Tracked(spsc_hf),
                        Tracked(&mut mp_cursor_opt),
                        Tracked(mp_h),
                        Tracked(bmp_h),
                        Tracked(&mut *view),
                        Ghost(iter_slots),
                    )
                } };
                proof! {
                    ThreadView::contains_trans(view@, after_obs, iter_view);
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
                                next_c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                                Some(next_c)
                            } else {
                                ThreadView::contains_trans(view@, after_obs, core.initial_allocation_view().unwrap());
                                None
                            };
                            active.spsc = Some(SpscActiveFront {
                                cursor: cursor_out,
                                held: None,
                            });
                            let tracked cl = take_out.spsc.tracked_unwrap();
                            assert(cl.registry() == core.spsc_registry_id());
                            assert(cl.record().ticket == orig_ticket);
                            ThreadView::contains_trans(view@, after_obs, cl.record().message.message);
                            claims.tracked_insert(cur_total as int, cl);
                        }
                        ConsumerMode::LiveMp => {
                            let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                            let tracked sh = mp_share_holder.tracked_unwrap();
                            cur.share = Some(sh);
                            mp_cursor_restore_active_after_consume(
                                core, mp_cursor_before_take.unwrap(), mp_held_before_take, cur, sh, after_obs, view@,
                            );
                            active.mp = Some(MpActiveFront {
                                cursor: cur,
                                held: None,
                            });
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
                    let tracked paid = if payment.value.is_some() {
                        Some(mp_receipts.tracked_borrow(cur_total as int))
                    } else { None };
                }
                verus_exec_expr! {
                    drain_guard::accept(core, guard, Tracked(&mut *payment), Tracked(&*active), Tracked(paid), Ghost(orig_ticket))
                };
                consume(item);
                proof! {
                    assert(item_val == peeked_item);
                    assert(*stop_witness == item_val && call_ensures(stop_before, (stop_witness,), false));
                    assert(call_ensures(cons_before, (item_val,), ()));
                }
                (
                    1u8,
                    verus_exec_expr! { Ghost(DrainStep::Consumed { cons_s0: stop_before, cons_item: item_val, cons_s1: stop_after, cons_c0: cons_before, cons_c1: *consume }) },
                    verus_exec_expr! { Tracked(None) },
                )
            }
            LINK => {
                proof_decl! {
                    let tracked obs = _obs.get();
                    assert(!(mode is BoundedMp));
                    assert(!core.configuration().bounded_mode());
                    let ghost is_mp = mode is LiveMp;
                    let tracked mut rebuilt_spsc_cursor: Option<ConsumerCursor<T, S>> = None;
                    let tracked mut spsc_proto_opt = None;
                    let tracked mut spsc_obs_opt = None;
                    let tracked mut mp_ring_opt = None;
                    let tracked mut mp_ret_opt = None;
                    let tracked mut mp_cur_adv = mp_cursor_opt;
                    if !is_mp {
                        assert(!crossed);
                        let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                            spsc_cursor_rest.tracked_unwrap();
                        let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                        let tracked c = ConsumerCursor {
                            head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                        };
                        let tracked proto = core.borrow_growing_protocol();
                        let tracked link_obs = obs.spsc.tracked_unwrap().link.tracked_unwrap();
                        ThreadView::contains_trans(view@, iter_view, c.seen);
                        spsc_obs_opt = Some(link_obs);
                        rebuilt_spsc_cursor = Some(c);
                        spsc_proto_opt = Some(proto);
                    } else {
                        assert(!crossed);
                        let tracked proto = core.borrow_mp_protocol();
                        let ghost key = proto.shared@.constant();
                        core.expose_growing_recycler();
                        mp_ring_opt = Some(proto.ring.tracked_borrow().borrow());
                        let tracked ret = obs.mp_link.tracked_unwrap();
                        let tracked cur_ref = mp_cur_adv.tracked_borrow();
                        ThreadView::contains_trans(view@, iter_view, key.base);
                        ThreadView::contains_trans(view@, iter_view, cur_ref.head_tok@.head_view);
                        ThreadView::contains_trans(view@, iter_view, cur_ref.give.unwrap()@.view);
                        ThreadView::contains_trans(view@, iter_view, ret.old_meta.owner.1@.initialized_at());
                        ret.old_meta.key.index_is_mod(orig_ticket);
                        assert(ret.link_slot as int == slot_idx);
                        mp_ret_opt = Some(ret);
                    }
                    let ghost before_adv = view@;
                    let tracked out_spsc_cursor;
                    let tracked out_mp_cursor;
                    let tracked _out_head_read;
                }
                // SAFETY: The growing consumer acquired LINK at `*head` on its owned current chunk.
                unsafe {
                    proof_with! {
                        Ghost(is_mp),
                        Tracked(spsc_inv),
                        Tracked(mp_inv),
                        Tracked(bmp_inv),
                        Tracked(inactive_marker),
                        Tracked(spsc_proto_opt),
                        Tracked(&mut *reader),
                        Tracked(rebuilt_spsc_cursor),
                        Tracked(spsc_obs_opt),
                        Tracked(mp_ring_opt),
                        Tracked(mp_cur_adv),
                        Tracked(mp_share_holder),
                        Tracked(mp_ret_opt),
                        Tracked(&mut *view)
                        => (Tracked(out_spsc_cursor), Tracked(out_mp_cursor), Tracked(_out_head_read))
                    }
                    core.sc_advance_chunk_unified(chunk_ptr, *head);
                }
                proof_decl! {
                    ThreadView::contains_trans(view@, before_adv, iter_view);
                    if !is_mp {
                        let tracked nc = out_spsc_cursor.tracked_unwrap();
                        active.spsc = Some(SpscActiveFront {
                            cursor: Some(nc),
                            held: None,
                        });
                    } else {
                        let tracked fcur = out_mp_cursor.tracked_unwrap();
                        if fcur.expected.is_some() && iter_view.contains(fcur.expected.unwrap().1@.4) {
                            ThreadView::contains_trans(view@, iter_view, fcur.expected.unwrap().1@.4);
                        }
                        active.mp = Some(MpActiveFront {
                            cursor: fcur,
                            held: None,
                        });
                    }
                }
                (
                    0u8,
                    verus_exec_expr! { Ghost(DrainStep::Empty) },
                    verus_exec_expr! { Tracked(None) },
                )
            }
            _ => {
                proof_decl! {
                    let tracked obs = _obs.get();
                    let tracked mut out_empty: Option<EmptyObservation> = None;
                    match mode {
                        ConsumerMode::Spsc => {
                            let tracked empty_obs = obs.spsc.tracked_unwrap().empty.tracked_unwrap();
                            let tracked cursor_out = if !core.configuration().bounded_mode() {
                                let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                                    spsc_cursor_rest.tracked_unwrap();
                                let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                                let tracked c = ConsumerCursor {
                                    head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                                };
                                let tracked proto = core.borrow_growing_protocol();
                                c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                                Some(c)
                            } else {
                                ThreadView::contains_trans(view@, iter_view, core.initial_allocation_view().unwrap());
                                None
                            };
                            active.spsc = Some(SpscActiveFront {
                                cursor: cursor_out,
                                held: None,
                            });
                            out_empty = Some(empty_obs);
                        }
                        ConsumerMode::LiveMp => {
                            let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                            cur.share = mp_share_holder;
                            active.mp = Some(MpActiveFront {
                                cursor: cur,
                                held: None,
                            });
                        }
                        ConsumerMode::BoundedMp => {
                            active.bmp_held = None;
                        }
                    }
                }
                (
                    3u8,
                    verus_exec_expr! { Ghost(DrainStep::Empty) },
                    verus_exec_expr! { Tracked(out_empty) },
                )
            }
        }
    }
}

#[verus_verify]
impl<T, S: SlotStorage<T>> ScTransferSlotAttempt<T, S> for Core<T, S> {
    #[inline]
    #[allow(
        clippy::too_many_arguments,
        clippy::unnecessary_unwrap,
        reason = "ghost witnesses erase and unwrap_err avoids guarded enum-move resolution assume in VIR"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn sc_transfer_slot_attempt<K: Sink<T>, I: FnMut(&T)>(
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
        _bound: Tracked<Option<&TransferBound<T, S>>>,
        _rollback: Tracked<&mut Map<(), ErasedPubReceipt<T>>>,
        _spsc_rollback: Tracked<&mut Map<(), SpscRollback<T, S>>>,
        _orig_published: Ghost<int>,
        _crossed: Ghost<bool>,
    ) -> TransferAttemptResult<T, I> {
        proof_decl! {
            let tracked head_cursor = _head_cursor.get();
            let tracked active = _active.get();
            let tracked reader = _reader.get();
            let tracked view = _view.get();
            let tracked claims = _claims.get();
            let tracked mp_receipts = _mp_receipts.get();
            let tracked bound = _bound.get();
            let tracked rollback = _rollback.get();
            let tracked spsc_rollback = _spsc_rollback.get();
            let ghost orig_pub = _orig_published@;
            let ghost crossed = _crossed@;
            let ghost cur_total = *total;
            let ghost orig_ticket = orig_pub + cur_total as int;
            let ghost orig_sink = *sink;
            core.expose_consumer_mode();
            let ghost mode = core.consumer_mode();
            let tracked (spsc_inv, mp_inv, bmp_inv, inactive_marker, spsc_shared_opt, spsc_reg_opt) =
                core.borrow_unified_invs();
            let tracked bmp_access_opt: Option<&BoundedMpAccess<T, S>> = None;
            let ghost iter_view = view@;
            let ghost iter_slots = unified_active_slots(core, *active);
            let ghost slot_idx = core.slot_index(*head);

            let tracked mut spsc_cursor_rest: Option<(
                crate::queues::core::storage::PointsTo<*mut Chunk<T, S>>,
                Frac<ChunkLease<T, S>>,
                vstd::shared::Shared<crate::queues::verus::entry_markers::MarkerInvariant>,
                crate::queues::verus::entry_markers::EntrySeen,
                SpscTicketInstance,
                crate::queues::verus::chunk_window::SideRight,
                Ghost<ThreadView>,
            )> = None;
            let tracked mut rmeta_opt: Option<SpscReaderToken<S>> = None;
            let tracked mut inst_opt: Option<SpscTicketInstance> = None;
            let tracked mut spsc_held_in: Option<SpscHeldFront<T, S>> = None;
            let tracked mut mp_cursor_opt: Option<MpConsumerCursor<T, S>> = None;
            let tracked mut mp_share_holder: Option<ConsumerShare<T, S>> = None;
            let tracked mut mp_held_in: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
            let tracked mut bounded_pair: Option<(&ChunkLease<T, S>, &crate::queues::core::storage::PointsTo<*mut Chunk<T, S>>)> = None;

            match mode {
                ConsumerMode::Spsc => {
                    let tracked mut sa = active.spsc.tracked_take();
                    spsc_held_in = sa.held;
                    if core.configuration().bounded_mode() {
                        let ghost meta = core.bounded_meta_opt().unwrap();
                        let tracked initial = core.bounded_chunk.borrow().tracked_borrow();
                        let tracked pair = initial.head_loan(
                            core.head_chunk_id(), core.tail_chunk_loc(),
                            meta.binding.pointer(), meta.binding.slot_values(),
                        );
                        ThreadView::contains_trans(view@, initial.seen(), pair.0.initialized_at());
                        bounded_pair = Some(pair);
                    } else {
                        let tracked ConsumerCursor {
                            head_chunk, share, marker, entry_seen, rmeta, instance, give, seen: c_seen,
                        } = sa.cursor.tracked_take();
                        ThreadView::contains_trans(iter_view, c_seen, share.resource().initialized_at());
                        inst_opt = Some(instance.clone());
                        rmeta_opt = Some(rmeta);
                        spsc_cursor_rest = Some((head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)));
                    }
                }
                ConsumerMode::LiveMp => {
                    let tracked MpActiveFront { mut cursor, held } = active.mp.tracked_take();
                    let tracked sh = cursor.share.tracked_take();
                    let ghost meta = cursor.gen_receipt.1@.1;
                    meta.key.index_is_mod(orig_ticket);
                    assert(meta.key.index(orig_ticket) as int == slot_idx);
                    if core.configuration().bounded_mode() {
                        let ghost key = core.mp_live_shared().constant();
                        let tracked initial = core.bounded_chunk.borrow().tracked_borrow();
                        let tracked pair = initial.head_loan(
                            core.head_chunk_id(), core.tail_chunk_loc(),
                            key.first_pointer, key.first_slots,
                        );
                        bounded_pair = Some(pair);
                    }
                    mp_share_holder = Some(sh);
                    mp_cursor_opt = Some(cursor);
                    mp_held_in = held;
                }
                ConsumerMode::BoundedMp => {
                    assert(false);
                }
            }
        }
        let chunk_ptr = {
            proof_decl! {
                let tracked head_chunk_ref: &crate::queues::core::storage::PointsTo<*mut Chunk<T, S>> =
                    if core.configuration().bounded_mode() {
                        bounded_pair.tracked_borrow().1
                    } else if mode is Spsc {
                        &spsc_cursor_rest.tracked_borrow().0
                    } else {
                        mp_cursor_opt.tracked_borrow().head_chunk.tracked_borrow()
                    };
            }
            // SAFETY: The sole consumer owns its head cursor and the matched chunk allocation stays live.
            unsafe {
                proof_with! { Tracked(head_chunk_ref) }
                padded_get(&core.consumer).read_chunk()
            }
        };
        proof_decl! {
            let tracked lease_ref: &ChunkLease<T, S> = if core.configuration().bounded_mode() {
                bounded_pair.tracked_borrow().0
            } else if mode is Spsc {
                spsc_cursor_rest.tracked_borrow().1.borrow()
            } else {
                mp_share_holder.tracked_borrow().borrow().0.tracked_borrow()
            };
            let ghost mp_share_ghost: Option<ConsumerShare<T, S>> = match &mp_share_holder {
                Some(sh) => Some(*sh),
                None => None,
            };
        }
        let chunk = verus_exec_expr! { unsafe {
            borrow_raw(chunk_ptr, Tracked(lease_ref), Tracked(&*view))
        } };
        // SAFETY: `*head` indexes within the current chunk's power-of-two ring.
        let slot = unsafe { core.slot_at(chunk, *head) };
        proof_decl! {
            assert(*slot == iter_slots[slot_idx]);
            if mode is Spsc && core.configuration().bounded_mode() {
                if let Some(hf) = &spsc_held_in {
                    assert(hf.word_loan_matches(spsc_shared_opt.unwrap(), reader.unwrap()));
                    assert(hf.valid_for(spsc_shared_opt.unwrap(), spsc_reg_opt.unwrap().id(), iter_slots, reader.unwrap(), view@, false));
                }
            }
        }
        // SAFETY: The sole consumer borrows the current head slot.
        let (state, _obs) = verus_exec_expr! { unsafe {
            slot.observe_unified::<Chunk<T, S>>(
                Ghost(mode),
                Tracked(spsc_inv),
                Tracked(mp_inv),
                Tracked(bmp_inv),
                Tracked(spsc_shared_opt),
                Tracked(spsc_reg_opt),
                Tracked(bmp_access_opt),
                Tracked(&mut *reader),
                Tracked(&mut rmeta_opt),
                Tracked(inst_opt),
                Tracked(spsc_held_in),
                Tracked(&mut mp_cursor_opt),
                Ghost(mp_share_ghost),
                Tracked(mp_held_in),
                Tracked(&mut *view),
                Ghost(iter_slots),
                Ghost(true),
            )
        } };
        match state {
            FULL => {
                proof_decl! {
                    let ghost after_obs = view@;
                    let tracked obs = _obs.get();
                    let tracked mut spsc_hf: Option<SpscHeldFront<T, S>> = None;
                    let tracked mut mp_h: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
                    match mode {
                        ConsumerMode::Spsc => {
                            let tracked hf = obs.spsc.tracked_unwrap().full.tracked_unwrap();
                            if core.configuration().bounded_mode() {
                                ThreadView::contains_trans(after_obs, iter_view, core.initial_allocation_view().unwrap());
                                assert(hf.word_loan_matches(spsc_shared_opt.unwrap(), reader.unwrap()));
                            }
                            spsc_hf = Some(hf);
                        }
                        ConsumerMode::LiveMp => {
                            mp_h = Some(obs.mp_held.tracked_unwrap());
                        }
                        ConsumerMode::BoundedMp => {
                            assert(false);
                        }
                    }
                    if bound.is_some() {
                        let tracked b = bound.tracked_unwrap();
                        let tracked credit = create_open_invariant_credit();
                        match mode {
                            ConsumerMode::Spsc => {
                                let tracked r = reader.tracked_borrow();
                                assert(r@.ticket == orig_pub + *total as int + 1);
                                core.claimed_before_writer(*b.writer.tracked_borrow(), r, credit);
                            },
                            ConsumerMode::LiveMp => {
                                let tracked (floor, budget) = b.cycle.tracked_borrow();
                                let tracked proto = core.borrow_mp_protocol();
                                let tracked pub_read = &mp_h.tracked_borrow().meta.receipt;
                                publication_budget_bound(proto.shared.borrow(), credit, *floor, *budget, pub_read);
                                assert(pub_read.1@.0 == orig_pub + *total as int);
                            },
                            ConsumerMode::BoundedMp => { assert(false); },
                        }
                        b.permits_push(_limit, *total);
                    }
                    assert(*total < TransferBound::steps(bound, _limit));
                    let ghost ins_before = *inspect;
                    let ghost peeked_item: T;
                    let ghost ins_witness: &T;
                }
                {
                    proof_decl! {
                        let tracked view_ref = &*view;
                        let tracked (readable_ref, word_loan_ref): (
                            &S::FrontReadable,
                            Option<&AtomicPointsTo<S::MarkerWord>>,
                        ) = match mode {
                            ConsumerMode::Spsc => {
                                let tracked reg = spsc_reg_opt.tracked_unwrap();
                                let tracked hf = spsc_hf.tracked_borrow();
                                S::spsc_parked_front_claim_facts(
                                    iter_slots, reg.id(), reader.unwrap()@.claim.unwrap(), view_ref@, hf.front,
                                );
                                if bound.is_some() {
                                    bound.tracked_unwrap().check_recorded_item(&hf.front.claim, *total as int);
                                }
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
                                let tracked h = mp_h.tracked_borrow();
                                h.meta.point.get_timestamp_monotonic(view_ref@, h.meta.seen);
                                h.meta.point.covers_later(h.meta.msg.stamp, h.meta.seen, view_ref@);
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
                    // SAFETY: The consumer carries prior clears and acquired this
                    // publication. The lease and word loan stay live through `inspect`.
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
                    let tracked mut inst_take: Option<SpscTicketInstance> = None;
                    let tracked mut inst_finish: Option<SpscTicketInstance> = None;
                    let ghost mut mp_cursor_before_take: Option<MpConsumerCursor<T, S>> = None;
                    let ghost mut mp_held_before_take: Option<UnifiedMpHeld<T, S, Chunk<T, S>>> = None;
                    match mode {
                        ConsumerMode::Spsc => {
                            let tracked mut hf = spsc_hf.tracked_take();
                            let tracked shared = spsc_shared_opt.tracked_unwrap();
                            let tracked reg = spsc_reg_opt.tracked_unwrap();
                            S::spsc_parked_front_claim_facts(
                                iter_slots, reg.id(), reader.unwrap()@.claim.unwrap(), after_obs, hf.front,
                            );
                            let tracked restore_credit = create_open_invariant_credit();
                            if core.configuration().bounded_mode() {
                                S::restore_held_word_spsc(
                                    shared, reader.tracked_borrow_mut(), None, None, &mut hf, restore_credit,
                                );
                            } else {
                                let tracked inst_restore = spsc_cursor_rest.tracked_borrow().4.clone();
                                inst_take = Some(spsc_cursor_rest.tracked_borrow().4.clone());
                                inst_finish = Some(spsc_cursor_rest.tracked_borrow().4.clone());
                                S::restore_held_word_spsc(
                                    shared, reader.tracked_borrow_mut(),
                                    Some(rmeta_opt.tracked_borrow()), Some(inst_restore), &mut hf, restore_credit,
                                );
                            }
                            spsc_hf = Some(hf);
                        }
                        ConsumerMode::LiveMp => {
                            let tracked mut h = mp_h.tracked_take();
                            if h.word_loan.is_some() {
                                let tracked proto = core.borrow_mp_protocol();
                                let tracked restore_credit = create_open_invariant_credit();
                                restore_mp_word_loan(
                                    proto.shared.borrow(),
                                    mp_cursor_opt.tracked_borrow_mut(),
                                    &mut h,
                                    restore_credit,
                                    slot,
                                    iter_slots,
                                    after_obs,
                                );
                            }
                            mp_cursor_before_take = mp_cursor_opt;
                            mp_held_before_take = Some(h);
                            mp_h = Some(h);
                        }
                        ConsumerMode::BoundedMp => {
                            assert(false);
                        }
                    }
                }
                // SAFETY: The sole consumer owns the claimed front slot on the same `slot` reference.
                let (item, _taken_out) = verus_exec_expr! { unsafe {
                    slot.take_transfer_unified::<Chunk<T, S>>(
                        Ghost(mode),
                        Tracked(spsc_inv),
                        Tracked(mp_inv),
                        Tracked(spsc_shared_opt),
                        Tracked(spsc_reg_opt),
                        Tracked(&mut *reader),
                        Tracked(&mut rmeta_opt),
                        Tracked(inst_take),
                        Tracked(spsc_hf),
                        Tracked(&mut mp_cursor_opt),
                        Tracked(mp_h),
                        Tracked(&mut *view),
                        Ghost(iter_slots),
                    )
                } };
                proof! {
                    assert(item == peeked_item);
                    let ghost after_take = view@;
                    ThreadView::contains_trans(after_take, after_obs, iter_view);
                    sink.sink_ready_later(iter_view, after_take);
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
                if pushed.is_ok() {
                    proof_decl! { let ghost after_push = view@; }
                    proof! {
                        assert(after_push.contains(before_push));
                        assert(K::sink_accepted(&orig_sink, sink, peeked_item, before_push, after_push));
                        ThreadView::contains_trans(view@, before_push, after_obs);
                        ThreadView::contains_trans(view@, after_obs, iter_view);
                        let tracked taken_out = _taken_out.get();
                        match mode {
                            ConsumerMode::Spsc => {
                                let tracked spsc_tk = taken_out.spsc.tracked_unwrap();
                                spsc_tk.claim.ready_later(before_push, view@);
                                ThreadView::contains_trans(before_push, spsc_tk.seen, spsc_tk.claim.record().message.message);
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
                                    iter_slots,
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
                                    next_c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                                    Some(next_c)
                                } else {
                                    ThreadView::contains_trans(view@, after_obs, core.initial_allocation_view().unwrap());
                                    None
                                };
                                active.spsc = Some(SpscActiveFront {
                                    cursor: cursor_out,
                                    held: None,
                                });
                                claims.tracked_insert(cur_total as int, claim);
                                assert(S::item(claims[cur_total as int].record().payload) == peeked_item);
                            }
                            ConsumerMode::LiveMp => {
                                let tracked mp_tk = taken_out.mp.tracked_unwrap();
                                let ghost tk_idx = mp_tk.meta.index;
                                let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                                ThreadView::contains_trans(before_push, mp_tk.meta.seen, mp_tk.meta.receipt.1@.4);
                                ThreadView::contains_trans(view@, before_push, mp_tk.meta.seen);
                                ThreadView::contains_trans(view@, before_push, cur.reader@.floor);
                                let tracked proto = core.borrow_mp_protocol();
                                let tracked retire_credit = create_open_invariant_credit();
                                let tracked rcpt = retire_mp_transfer(
                                    proto.shared.borrow(),
                                    &mut cur,
                                    mp_tk,
                                    retire_credit,
                                    &iter_slots[tk_idx as int],
                                    iter_slots,
                                    view@,
                                );
                                let tracked sh = mp_share_holder.tracked_unwrap();
                                cur.share = Some(sh);
                                mp_cursor_restore_active_after_consume(
                                    core, mp_cursor_before_take.unwrap(), mp_held_before_take, cur, sh, after_obs, view@,
                                );
                                active.mp = Some(MpActiveFront {
                                    cursor: cur,
                                    held: None,
                                });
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
                        1u8,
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
                        ThreadView::contains_trans(after_push, before_push, after_obs);
                        let tracked taken_out = _taken_out.get();
                        let tracked mut spsc_tk_opt = taken_out.spsc;
                        let tracked mp_tk_opt = taken_out.mp;
                        if mode is Spsc {
                            let tracked mut tk = spsc_tk_opt.tracked_take();
                            ThreadView::contains_trans(before_push, tk.seen, tk.claim.record().message.message);
                            tk.claim.ready_later(before_push, after_push);
                            let tracked (claim, retained) = tk.claim.retain(spsc_reg_opt.tracked_unwrap(), &mut *view);
                            tk.claim = claim;
                            spsc_rollback.tracked_insert((), SpscRollback::wrap(retained));
                            ThreadView::contains_trans(view@, after_push, before_push);
                            ThreadView::contains_trans(view@, before_push, tk.seen);
                            ThreadView::contains_trans(view@, before_push, reader.unwrap()@.seen);
                            spsc_tk_opt = Some(tk);
                        } else {
                            let tracked tk = mp_tk_opt.tracked_borrow();
                            ThreadView::contains_trans(before_push, tk.meta.seen, tk.meta.receipt.1@.4);
                            let tracked proto = core.borrow_mp_protocol();
                            rollback.tracked_insert((), clone_publication(
                                proto.shared.borrow(), create_open_invariant_credit(), &tk.meta.receipt,
                            ));
                            ThreadView::contains_trans(after_push, before_push, mp_tk_opt.unwrap().meta.seen);
                            ThreadView::contains_trans(after_push, before_push, mp_cursor_opt.unwrap().reader@.floor);
                        }
                    }
                    proof_decl! { let ghost before_restore = view@; }
                    // Nothing else touches this slot while the head stays put: return the element to it.
                    // SAFETY: The sole consumer owns the taken front slot on the same `slot` reference.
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
                            Ghost(iter_slots),
                        );
                    } }
                    proof! {
                        ThreadView::contains_trans(view@, before_restore, after_push);
                        ThreadView::contains_trans(view@, after_push, before_push);
                        ThreadView::contains_trans(view@, before_push, after_obs);
                        ThreadView::contains_trans(view@, after_obs, iter_view);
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
                                    next_c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                                    Some(next_c)
                                } else {
                                    ThreadView::contains_trans(view@, after_obs, core.initial_allocation_view().unwrap());
                                    None
                                };
                                active.spsc = Some(SpscActiveFront {
                                    cursor: cursor_out,
                                    held: None,
                                });
                            }
                            ConsumerMode::LiveMp => {
                                let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                                let tracked sh = mp_share_holder.tracked_unwrap();
                                cur.share = Some(sh);
                                mp_cursor_restore_active_after_republish(
                                    core, mp_cursor_before_take.unwrap(), mp_held_before_take, cur, sh, after_obs, view@,
                                );
                                active.mp = Some(MpActiveFront {
                                    cursor: cur,
                                    held: None,
                                });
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
                        2u8,
                        verus_exec_expr! { Ghost(TransferStep::Refused { refused_item, refused_before: before_push, refused_after: after_push }) },
                        verus_exec_expr! { Ghost(Some(ins_entry)) },
                        verus_exec_expr! { Tracked(None) },
                    )
                }
            }
            LINK => {
                proof_decl! {
                    let tracked obs = _obs.get();
                    assert(!(mode is BoundedMp));
                    assert(!core.configuration().bounded_mode());
                    let ghost is_mp = mode is LiveMp;
                    let tracked mut rebuilt_spsc_cursor: Option<ConsumerCursor<T, S>> = None;
                    let tracked mut spsc_proto_opt = None;
                    let tracked mut spsc_obs_opt = None;
                    let tracked mut mp_ring_opt = None;
                    let tracked mut mp_ret_opt = None;
                    let tracked mut mp_cur_adv = mp_cursor_opt;
                    if !is_mp {
                        assert(!crossed);
                        let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                            spsc_cursor_rest.tracked_unwrap();
                        let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                        let tracked c = ConsumerCursor {
                            head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                        };
                        let tracked proto = core.borrow_growing_protocol();
                        let tracked link_obs = obs.spsc.tracked_unwrap().link.tracked_unwrap();
                        ThreadView::contains_trans(view@, iter_view, c.seen);
                        spsc_obs_opt = Some(link_obs);
                        rebuilt_spsc_cursor = Some(c);
                        spsc_proto_opt = Some(proto);
                    } else {
                        assert(!crossed);
                        let tracked proto = core.borrow_mp_protocol();
                        let ghost key = proto.shared@.constant();
                        core.expose_growing_recycler();
                        mp_ring_opt = Some(proto.ring.tracked_borrow().borrow());
                        let tracked ret = obs.mp_link.tracked_unwrap();
                        let tracked cur_ref = mp_cur_adv.tracked_borrow();
                        ThreadView::contains_trans(view@, iter_view, key.base);
                        ThreadView::contains_trans(view@, iter_view, cur_ref.head_tok@.head_view);
                        ThreadView::contains_trans(view@, iter_view, cur_ref.give.unwrap()@.view);
                        ThreadView::contains_trans(view@, iter_view, ret.old_meta.owner.1@.initialized_at());
                        ret.old_meta.key.index_is_mod(orig_ticket);
                        assert(ret.link_slot as int == slot_idx);
                        mp_ret_opt = Some(ret);
                    }
                    let ghost before_adv = view@;
                    let tracked out_spsc_cursor;
                    let tracked out_mp_cursor;
                    let tracked _out_head_read;
                }
                // SAFETY: The growing consumer acquired LINK at `*head` on its owned current chunk.
                unsafe {
                    proof_with! {
                        Ghost(is_mp),
                        Tracked(spsc_inv),
                        Tracked(mp_inv),
                        Tracked(bmp_inv),
                        Tracked(inactive_marker),
                        Tracked(spsc_proto_opt),
                        Tracked(&mut *reader),
                        Tracked(rebuilt_spsc_cursor),
                        Tracked(spsc_obs_opt),
                        Tracked(mp_ring_opt),
                        Tracked(mp_cur_adv),
                        Tracked(mp_share_holder),
                        Tracked(mp_ret_opt),
                        Tracked(&mut *view)
                        => (Tracked(out_spsc_cursor), Tracked(out_mp_cursor), Tracked(_out_head_read))
                    }
                    core.sc_advance_chunk_unified(chunk_ptr, *head);
                }
                proof_decl! {
                    ThreadView::contains_trans(view@, before_adv, iter_view);
                    if !is_mp {
                        let tracked nc = out_spsc_cursor.tracked_unwrap();
                        active.spsc = Some(SpscActiveFront {
                            cursor: Some(nc),
                            held: None,
                        });
                    } else {
                        let tracked fcur = out_mp_cursor.tracked_unwrap();
                        if fcur.expected.is_some() && iter_view.contains(fcur.expected.unwrap().1@.4) {
                            ThreadView::contains_trans(view@, iter_view, fcur.expected.unwrap().1@.4);
                        }
                        active.mp = Some(MpActiveFront {
                            cursor: fcur,
                            held: None,
                        });
                    }
                    sink.sink_ready_later(iter_view, view@);
                }
                (
                    0u8,
                    verus_exec_expr! { Ghost(TransferStep::Empty) },
                    verus_exec_expr! { Ghost(None) },
                    verus_exec_expr! { Tracked(None) },
                )
            }
            _ => {
                proof_decl! {
                    let tracked obs = _obs.get();
                    let tracked mut out_empty: Option<EmptyObservation> = None;
                    match mode {
                        ConsumerMode::Spsc => {
                            let tracked empty_obs = obs.spsc.tracked_unwrap().empty.tracked_unwrap();
                            let tracked cursor_out = if !core.configuration().bounded_mode() {
                                let tracked (head_chunk, share, marker, entry_seen, instance, give, Ghost(c_seen)) =
                                    spsc_cursor_rest.tracked_unwrap();
                                let tracked rmeta_out = rmeta_opt.tracked_unwrap();
                                let tracked c = ConsumerCursor {
                                    head_chunk, share, marker, entry_seen, rmeta: rmeta_out, instance, give, seen: c_seen,
                                };
                                let tracked proto = core.borrow_growing_protocol();
                                c.valid_later(proto.consumer_park.constant(), iter_view, view@);
                                Some(c)
                            } else {
                                ThreadView::contains_trans(view@, iter_view, core.initial_allocation_view().unwrap());
                                None
                            };
                            active.spsc = Some(SpscActiveFront {
                                cursor: cursor_out,
                                held: None,
                            });
                            out_empty = Some(empty_obs);
                        }
                        ConsumerMode::LiveMp => {
                            let tracked mut cur = mp_cursor_opt.tracked_unwrap();
                            cur.share = mp_share_holder;
                            active.mp = Some(MpActiveFront {
                                cursor: cur,
                                held: None,
                            });
                        }
                        ConsumerMode::BoundedMp => {
                            assert(false);
                        }
                    }
                    sink.sink_ready_later(iter_view, view@);
                }
                (
                    3u8,
                    verus_exec_expr! { Ghost(TransferStep::Empty) },
                    verus_exec_expr! { Ghost(None) },
                    verus_exec_expr! { Tracked(out_empty) },
                )
            }
        }
    }
}
