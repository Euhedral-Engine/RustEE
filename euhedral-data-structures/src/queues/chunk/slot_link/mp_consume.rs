// verus: proven
//! Sole-consumer slot consumption and frozen-`LINK` generation crossing under `LiveShared<T, S>`.

use super::super::boxed_storage::live_window_types::{
    ConsumerCursor, ConsumerShare, LiveShared, NextSucc, PubReceipt, TailRead,
};
use super::super::{
    CompactPointer, EMPTY, LINK, LINK_ADDRESS, PointerSlot, SlotStorage, TaggedSlot,
};
use std::ptr;
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::compact_payload::CompactPublication;
#[cfg(verus_keep_ghost)]
use super::super::compact_payload::physical::PublicationParts as CompactParts;
#[cfg(verus_keep_ghost)]
use super::super::link_clear::{expose_compact_link_words, expose_tagged_link_words};
#[cfg(verus_keep_ghost)]
use super::super::tagged_allocation::match_tagged_vacancy;
#[cfg(verus_keep_ghost)]
use super::super::tagged_payload::PublishedValue;
#[cfg(verus_keep_ghost)]
use super::super::tagged_payload::physical::PublicationParts as TaggedParts;
#[cfg(verus_keep_ghost)]
use super::returned::{
    Payload, expose_compact_accepts, expose_compact_item, expose_tagged_accepts, expose_tagged_item,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::FULL;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::RESIZING;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::{
    FrozenLinkHandoff, GenEntry, LiveKey, LiveSlots, LiveState, all_gen_fixed_map, gen_entry_valid,
    gen_entry_valid_fields, gen_frozen, gen_intervals_valid, live_inv, live_mp_inv_iff,
    mp_entry_right_monotonic, mp_entry_right_valid, open_live_words, preserve_repacked_gen,
    pub_valid, tail_views_monotone_at,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live_transitions::{
    commit_cross_link, commit_lend_slot, commit_retire_slot, frozen_tail_past_reopen,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::observations;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::{FrontMessage, classify_acquire};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::life::{Hold, Life, seen_at};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::loan::Released;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::shares::{guarded_key, lends, remaining};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::represents;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, load_acquire, store_relaxed,
};
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt};

verus! {

broadcast use {
    euhedral_weak_memory::atomic_weak::AtomicHistory::insert_def,
    euhedral_weak_memory::atomic_weak::AtomicHistory::remove_def,
    euhedral_weak_memory::atomic_weak::history_get_contains_timestamp,
    euhedral_weak_memory::atomic_weak::history_insert_contains_inserted_timestamp,
    euhedral_weak_memory::atomic_weak::history_insert_contains_timestamp_cases,
    euhedral_weak_memory::atomic_weak::history_singleton_dom_singleton,
    ThreadView::contains_refl,
    ThreadView::contains_anti_sym,
    ThreadView::contains_strict_contains,
    ThreadView::join_assoc,
    ThreadView::join_comm,
    ThreadView::join_identity,
    ThreadView::join_contains,
    live_mp_inv_iff,
};

/// Result of one multi-producer consumer slot step on the current chunk:
/// `(Some(v), false)` took an item, `(None, true)` crossed a frozen `LINK`, and `(None, false)` was empty.
pub(crate) struct MpConsumeStep<T> {
    #[allow(dead_code, reason = "read by Verus multi-producer consumer proofs")]
    pub(crate) item: Option<T>,
    pub(crate) crossed: bool,
}

#[verifier::spinoff_prover]
proof fn consumer_gen_in_generations_from_tail<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    state: LiveState<T, S>,
    g: nat,
    consumed: int,
    pos_ticket: i64,
    loaded_val: i64,
    loaded_ts: nat,
)
    requires
        live_inv(key, state),
        g == state.consumer_auth@.gen_stamp,
        consumed == state.consumer_auth@.gen_consumed,
        represents(pos_ticket, 2 * consumed),
        pos_ticket & RESIZING == 0,
        state.tails@.positions().contains_key(loaded_ts),
        state.tail.hist().get_value(loaded_ts) == Some(loaded_val),
        state.consumer_auth@.gen_cover_stamp <= loaded_ts,
        loaded_val != pos_ticket,
        loaded_val != (pos_ticket | RESIZING),
    ensures
        state.generations.contains_key(g),
{
    reveal(live_inv);
    if !state.generations.contains_key(g) {
        assert(RESIZING == 1) by (compute);
        let ghost tip = state.tails@.tip();
        let ghost cover_s = state.consumer_auth@.gen_cover_stamp;
        state.tails@.positions_cover(state.tail);
        crate::queues::sp_access::verus::multi_producer::head_cover::view_covers_tail_seen(
            state.tails@, state.tail, state.epochs@, state.epoch,
            key.words.window() as int, state.consumer_auth@.gen_cover_view, cover_s,
        );
        if cover_s < loaded_ts {
            assert(state.tails@.positions()[cover_s] < state.tails@.positions()[loaded_ts]);
        }
        assert(2 * consumed <= state.tails@.positions()[loaded_ts]);
        assert(pos_ticket <= i64::MAX - 1 && (pos_ticket | 1i64) == pos_ticket + 1) by (bit_vector)
            requires pos_ticket & 1i64 == 0;
        assert(represents(pos_ticket | RESIZING, 2 * consumed + 1)) by {
            crate::queues::verus::sp_credit::exact_wrapping_credit(
                pos_ticket, pos_ticket, 1i64, 2 * consumed, 2 * consumed,
            );
        };
        assert(state.tails@.positions()[loaded_ts] != 2 * consumed) by {
            if state.tails@.positions()[loaded_ts] == 2 * consumed {
                crate::queues::verus::sp_credit::one_ticket_per_position(loaded_val, pos_ticket, 2 * consumed);
            }
        };
        assert(state.tails@.positions()[loaded_ts] != 2 * consumed + 1) by {
            if state.tails@.positions()[loaded_ts] == 2 * consumed + 1 {
                crate::queues::verus::sp_credit::one_ticket_per_position(
                    loaded_val, pos_ticket | RESIZING, 2 * consumed + 1,
                );
            }
        };
        assert(2 * consumed + 2 <= state.tails@.positions()[loaded_ts]);
        let ghost sn = crate::queues::sp_access::verus::multi_producer::live::StagedNext::from_parts(
            state.staged_next.unwrap(),
        );
        let ghost l = state.phase_auth@.frozen_at.unwrap();
        assert(l % 2 == 0);
        assert(consumed == l / 2);
        assert(state.tails@.positions()[tip] == l + 1 == 2 * consumed + 1);
        assert(loaded_ts <= tip);
        if loaded_ts < tip {
            assert(state.tails@.positions()[loaded_ts] < state.tails@.positions()[tip]);
        }
        assert(false);
    }
}

#[verifier::spinoff_prover]
proof fn open_consumer_entry_facts<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &LiveState<T, S>,
    tracked cursor: &ConsumerCursor<T, S>,
    old_share: ConsumerShare<T, S>,
    tracked tail_read: &TailRead,
    pos_ticket: i64,
    before: ThreadView,
)
    requires
        live_inv(key, *state),
        key.observer.is_none() || key.cursor_only,
        key.consumer_cursor_borrowed(*cursor, old_share, before),
        observations::issued(*tail_read, key.tail_reads),
        tail_read.1@.0.observation().word == key.words.tail(),
        tail_read.1@.0.observation().ticket != pos_ticket,
        tail_read.1@.0.observation().ticket != (pos_ticket | RESIZING),
        before.contains(tail_read.1@.0.observation().seen),
        before.contains(tail_read.1@.0.observation().message),
        cursor.head_tok@.gen_cover_stamp <= tail_read.1@.0.observation().stamp,
        represents(pos_ticket, 2 * cursor.head_tok@.gen_consumed),
        pos_ticket & RESIZING == 0,
    ensures
        ({
            let g = cursor.head_tok@.gen_stamp;
            let consumed = cursor.head_tok@.gen_consumed;
            let loaded_ts = tail_read.1@.0.observation().stamp;
            let loaded_val = tail_read.1@.0.observation().ticket;
            let eg = GenEntry::from_parts(state.generations[g]);
            let f = eg.fixed@;
            &&& eg.life.is_some()
            &&& ({
                let life = Life::from_parts(eg.life.unwrap());
                &&& state.consumer_auth@ == cursor.head_tok@
                &&& state.generations.contains_key(g)
                &&& gen_entry_valid(key, *state, g)
                &&& eg.instance == f.instance && life.instance == f.instance
                &&& life.key == guarded_key(f.key, f.owner, f.share_id)
                &&& life.valid_with_link(eg.link_point@)
                &&& life.loaned_word.is_none()
                &&& S::accepts(f.key, f.owner.1@.chunk_value().slot_values())
                &&& f.key.slots() == key.slots
                &&& (forall |i: int| 0 <= i < key.slots ==>
                    #[trigger] f.key.cells[i] == S::physical_cell(f.owner.1@.chunk_value().slot_values()[i]))
                &&& f.key.empty == S::link_vacancy()
                &&& S::is_link(f.key.link)
                &&& f == cursor.gen_receipt.1@.1
                &&& state.tails@.positions().contains_key(loaded_ts)
                &&& state.tail.hist().get_value(loaded_ts) == Some(loaded_val)
                &&& state.tail.hist().thread_view(loaded_ts) == tail_read.1@.0.observation().message
                &&& before.contains(state.tail.hist().thread_view(loaded_ts))
                &&& life.frozen == Some(consumed) ==> {
                    &&& !key.words.bounded()
                    &&& g < state.ledger@.generation_at(state.tails@.tip())
                    &&& eg.link_handoff.is_some()
                    &&& eg.link_word.is_some()
                    &&& ({
                        let lh = FrozenLinkHandoff::from_parts(eg.link_handoff.unwrap());
                        let g_next = lh.next_gen;
                        let eg_next = GenEntry::from_parts(state.generations[g_next]);
                        let lw = eg.link_word.unwrap();
                        &&& state.generations.contains_key(g_next)
                        &&& g < g_next <= state.ledger@.generation_at(state.tails@.tip())
                        &&& eg_next.fixed@.key.first == consumed
                        &&& eg_next.consumer_start.is_some()
                        &&& eg_next.fixed@.born_tail_stamp <= loaded_ts
                        &&& lw.loc() == f.key.cells[f.key.index(consumed) as int]
                        &&& lh.publication@.recorded_by(lw)
                        &&& S::is_link(lh.publication@.marker())
                        &&& lw.hist().is_max_timestamp(lh.publication@.receipt().timestamp)
                        &&& lw.get_timestamp(before) matches Some(lf)
                            && lh.publication@.receipt().timestamp <= lf
                    })
                }
            })
        }),
{
    reveal(live_inv);
    state.consumer_auth.agree(&cursor.head_tok);
    observations::authenticate_gen(
        &state.gen_log, &state.gen_log_inst, &cursor.gen_receipt,
        all_gen_fixed_map(state.generations, state.staged_next),
    );
    observations::authenticate_word(&state.tail_reads, &state.tail_reads_inst, tail_read, state.tail, state.tails@.positions(), before);
    let ghost g = cursor.head_tok@.gen_stamp;
    let ghost consumed = cursor.head_tok@.gen_consumed;
    let ghost loaded_ts = tail_read.1@.0.observation().stamp;
    let ghost loaded_val = tail_read.1@.0.observation().ticket;
    consumer_gen_in_generations_from_tail(key, *state, g, consumed, pos_ticket, loaded_val, loaded_ts);
    reveal(gen_entry_valid_fields);
    assert(gen_entry_valid(key, *state, g));
    let ghost eg = GenEntry::from_parts(state.generations[g]);
    let ghost life = Life::from_parts(eg.life.unwrap());
    if life.frozen == Some(consumed) {
        frozen_tail_past_reopen(key, *state, g, consumed, pos_ticket, loaded_val, loaded_ts);
        let ghost lh = FrozenLinkHandoff::from_parts(eg.link_handoff.unwrap());
        let ghost g_next = lh.next_gen;
        assert(gen_entry_valid(key, *state, g_next));
        let ghost eg_next = GenEntry::from_parts(state.generations[g_next]);
        let ghost lw = eg.link_word.unwrap();
        let ghost born_ts = eg_next.fixed@.born_tail_stamp;
        state.tails@.positions_cover(state.tail);
        tail_views_monotone_at(state.tails@, state.tail, born_ts, loaded_ts);
        assert(state.tail.hist().thread_view(loaded_ts).contains(state.tail.hist().thread_view(born_ts)));
        ThreadView::contains_trans(before, state.tail.hist().thread_view(loaded_ts), state.tail.hist().thread_view(born_ts));
        lw.get_timestamp_monotonic(before, state.tail.hist().thread_view(born_ts));
        if key.words.bounded() {
            assert(state.ledger@.generation_at(state.tails@.tip()) == key.first_gen);
            assert(g < key.first_gen);
            assert(state.tails@.positions().contains_key(eg.fixed@.born_tail_stamp));
            assert(false);
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn open_pub_hint_facts<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &LiveState<T, S>,
    tracked cursor: &ConsumerCursor<T, S>,
    tracked pr: &PubReceipt<T>,
    before: ThreadView,
)
    requires
        live_inv(key, *state),
        cursor.head_tok.id() == key.consumer_id,
        state.consumer_auth@ == cursor.head_tok@,
        state.generations.contains_key(cursor.head_tok@.gen_stamp) ==>
            cursor.reader.id() == GenEntry::from_parts(state.generations[cursor.head_tok@.gen_stamp]).fixed@.key.reader,
        cursor.reader@.hold == Hold::Free,
        before.contains(cursor.reader@.floor),
        observations::pub_issued(*pr, key.pub_log),
        pr.1@.0 == cursor.head_tok@.gen_consumed,
        before.contains(pr.1@.4),
    ensures
        state.generations.contains_key(cursor.head_tok@.gen_stamp),
        ({
            let g = cursor.head_tok@.gen_stamp;
            let consumed = cursor.head_tok@.gen_consumed;
            let eg = GenEntry::from_parts(state.generations[g]);
            let slot = eg.fixed@.key.index(consumed);
            &&& eg.life.is_some()
            &&& ({
                let life = Life::from_parts(eg.life.unwrap());
                &&& (life.frozen == Some(consumed) ==> {
                    &&& eg.link_handoff matches Some(parts)
                    &&& eg.link_word matches Some(lw)
                    &&& ({
                        let handoff = FrozenLinkHandoff::from_parts(parts);
                        &&& handoff.next_gen == pr.1@.1
                        &&& lw.get_timestamp(before) matches Some(f)
                            && handoff.publication@.receipt().timestamp <= f
                    })
                })
                &&& (life.frozen != Some(consumed) ==> {
                    let full = life.with_link_word(eg.link_point@);
                    &&& g == pr.1@.1
                    &&& life.state(consumed) is Published
                    &&& life.records.contains_key(consumed)
                    &&& S::item(life.records[consumed].0) == pr.1@.3
                    &&& full.messages[slot] matches Some(msg)
                    &&& full.all_points()[slot].get_timestamp(before) matches Some(f) && msg.stamp <= f
                })
            })
        }),
{
    reveal(live_inv);
    reveal(pub_valid);
    reveal(gen_intervals_valid);
    reveal(gen_entry_valid_fields);
    let ghost g = cursor.head_tok@.gen_stamp;
    let ghost consumed = cursor.head_tok@.gen_consumed;
    observations::authenticate_pub(&state.pub_log, &state.pub_log_inst, pr, state.pub_table@);
    // A staged successor starts after every existing publication.
    if !state.generations.contains_key(g) {
        let active = state.ledger@.generation_at(state.tails@.tip());
        let gp = pr.1@.1;
        assert(state.generations.contains_key(gp));
        assert(gen_entry_valid(key, *state, gp));
        assert(gp <= active < g);
        let published = GenEntry::from_parts(state.generations[gp]);
        assert(published.retired.is_some());
        assert(consumed < gen_frozen(published).unwrap());
        assert(gen_frozen(GenEntry::from_parts(state.generations[active])) == Some(consumed));
        if gp < active {
            assert(gen_frozen(published).unwrap() <= GenEntry::from_parts(state.generations[active]).fixed@.key.first);
        }
        assert(false);
    }
    let ghost eg = GenEntry::from_parts(state.generations[g]);
    assert(gen_entry_valid(key, *state, g));
    let ghost life = Life::from_parts(eg.life.unwrap());
    let ghost slot = eg.fixed@.key.index(consumed);
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()));
    let ghost (g_pr, _, it, pv) = state.pub_table@[consumed];
    assert(g_pr == pr.1@.1 && it == pr.1@.3 && pv == pr.1@.4);
    assert(state.generations.contains_key(g_pr));
    let ghost eg_pr = GenEntry::from_parts(state.generations[g_pr]);
    assert(gen_entry_valid(key, *state, g_pr));
    assert(gen_intervals_valid(state.generations));
    let ghost full = life.with_link_word(eg.link_point@);
    assert(full.valid());
    assert(eg.fixed@.key.first <= consumed <= life.end);
    if g_pr < g {
        assert(gen_frozen(eg_pr) matches Some(fr_pr) && fr_pr <= eg.fixed@.key.first);
        let ghost fr_pr = gen_frozen(eg_pr).unwrap();
        assert(consumed < fr_pr);
        assert(false);
    }
    assert(g <= g_pr);
    assert(eg_pr.life.is_some());
    if life.frozen == Some(consumed) {
        if g_pr == g {
            assert(consumed < consumed);
            assert(false);
        }
        assert(g < g_pr);
        assert(g < state.ledger@.generation_at(state.tails@.tip()));
        assert(eg.link_handoff.is_some());
        if let Some(lh_p) = eg.link_handoff {
            let ghost g_next = FrozenLinkHandoff::from_parts(lh_p).next_gen;
            assert(g < state.ledger@.generation_at(state.tails@.tip()));
            assert(state.generations.contains_key(g_next));
            assert(g_next <= g_pr);
            let ghost eg_next = GenEntry::from_parts(state.generations[g_next]);
            assert(eg_next.fixed@.key.first == consumed);
            if g_next < g_pr {
                assert(gen_frozen(eg_next) matches Some(fr_next) && eg_next.fixed@.key.first < fr_next <= eg_pr.fixed@.key.first);
                assert(consumed < consumed);
                assert(false);
            }
            assert(g_next == g_pr);
            let grant = Life::from_parts(eg_next.life.unwrap()).marks[consumed]@.granted;
            let msg = FrozenLinkHandoff::from_parts(lh_p).publication@.receipt().message_view;
            ThreadView::contains_trans(before, pv, grant);
            ThreadView::contains_trans(before, grant, msg);
            eg.link_word.unwrap().get_timestamp_monotonic(before, msg);
        }
    } else {
        if g < g_pr {
            assert(life.frozen matches Some(fr_g) && fr_g <= eg_pr.fixed@.key.first);
            let ghost fr_g = life.frozen.unwrap();
            assert(life.end == fr_g + 1);
            assert(consumed <= fr_g) by {
                if consumed == life.end {
                    assert(full.marks.contains_key(fr_g));
                    assert(full.state(fr_g) is Linked);
                    assert(false);
                }
            };
            assert(consumed == fr_g);
            assert(false);
        }
        assert(g == g_pr);
        assert(consumed < life.end);
        assert(full.marks.contains_key(consumed));
        let tracked g_parts = state.generations.tracked_borrow(g);
        let ghost eg_b = GenEntry::from_parts(*g_parts);
        let ghost full_b = Life::from_parts(eg_b.life.unwrap()).with_link_word(eg_b.link_point@);
        assert(full_b == full);
        assert(full.rights_valid());
        Life::borrow_reader_parts(g_parts.1.0.0.0.tracked_borrow()).agree(&cursor.reader);
        assert(full.hold() == Hold::Free);
        assert(!(life.state(consumed) is Claimed));
        assert(life.state(consumed) is Published);
        assert(full.records.contains_key(consumed));
        assert(life.records.contains_key(consumed));
        assert(S::item(life.records[consumed].0) == it);
        assert(full.messages[slot] matches Some(msg));
        let ghost msg = full.messages[slot].unwrap();
        if full.all_points()[slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f {
            full.all_points()[slot].get_timestamp_monotonic(before, pv);
        } else {
            assert(full.all_points()[slot].get_timestamp(life.floor) matches Some(f) && msg.stamp <= f);
            full.all_points()[slot].get_timestamp_monotonic(before, life.floor);
        }
    }
}

#[verifier::spinoff_prover]
proof fn open_loaned_entry_facts<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &LiveState<T, S>,
    tracked cursor: &ConsumerCursor<T, S>,
)
    requires
        live_inv(key, *state),
        cursor.head_tok.id() == key.consumer_id,
        observations::gen_issued(cursor.gen_receipt, key.gen_log),
        cursor.gen_receipt.1@.0 == cursor.head_tok@.gen_stamp,
        cursor.reader.id() == cursor.gen_receipt.1@.1.key.reader,
        cursor.reader@.hold == Hold::Loaned,
        !cursor.head_tok@.word_loaned,
        cursor.head_tok@.word_loan_hist.is_none(),
    ensures
        state.consumer_auth@ == cursor.head_tok@,
        state.generations.contains_key(cursor.head_tok@.gen_stamp),
        gen_entry_valid(key, *state, cursor.head_tok@.gen_stamp),
        ({
            let eg = GenEntry::from_parts(state.generations[cursor.head_tok@.gen_stamp]);
            let f = eg.fixed@;
            &&& eg.life.is_some()
            &&& ({
                let life = Life::from_parts(eg.life.unwrap());
                &&& f == cursor.gen_receipt.1@.1
                &&& eg.instance == f.instance && life.instance == f.instance
                &&& life.key == guarded_key(f.key, f.owner, f.share_id)
                &&& life.valid_with_link(eg.link_point@)
                &&& life.loaned_word.is_none()
                &&& S::accepts(f.key, f.owner.1@.chunk_value().slot_values())
                &&& f.key.slots() == key.slots
                &&& (forall |i: int| 0 <= i < key.slots ==>
                    #[trigger] f.key.cells[i] == S::physical_cell(f.owner.1@.chunk_value().slot_values()[i]))
                &&& f.key.empty == S::link_vacancy()
                &&& S::is_link(f.key.link)
            })
        }),
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    state.consumer_auth.agree(&cursor.head_tok);
    observations::authenticate_gen(
        &state.gen_log, &state.gen_log_inst, &cursor.gen_receipt,
        all_gen_fixed_map(state.generations, state.staged_next),
    );
    if !state.generations.contains_key(cursor.head_tok@.gen_stamp) {
        let tracked sn_parts = state.staged_next.tracked_borrow();
        let tracked r_auth = Life::borrow_reader_parts(&sn_parts.1.0);
        r_auth.agree(&cursor.reader);
        let ghost sn = crate::queues::sp_access::verus::multi_producer::live::StagedNext::from_parts(*sn_parts);
        let ghost sn_life = Life::from_parts(sn.life);
        assert(sn_life.valid());
        assert(sn_life.consumed == sn_life.end);
        assert(sn_life.reader@.hold == Hold::Free);
        assert(false);
    }
}

pub(in crate::queues) open spec fn consume_slot_ready<T, S: SlotStorage<T>>(
    slot: &S,
    pos_ticket: i64,
    shared: &LiveShared<T, S>,
    cursor: ConsumerCursor<T, S>,
    old_share: ConsumerShare<T, S>,
    tail_read: TailRead,
    pub_hint: Option<&PubReceipt<T>>,
    view: ThreadView,
) -> bool {
    let key = shared.constant();
    let meta = cursor.gen_receipt.1@.1;
    let idx = meta.key.index(cursor.head_tok@.gen_consumed);
    &&& key.observer.is_none() || key.cursor_only
    &&& key.consumer_cursor_borrowed(cursor, old_share, view)
    &&& represents(pos_ticket, 2 * cursor.head_tok@.gen_consumed)
    &&& pos_ticket & RESIZING == 0
    &&& observations::issued(tail_read, key.tail_reads)
    &&& tail_read.1@.0.observation().word == key.words.tail()
    &&& tail_read.1@.0.observation().ticket != pos_ticket
    &&& tail_read.1@.0.observation().ticket != (pos_ticket | RESIZING)
    &&& view.contains(tail_read.1@.0.observation().seen)
    &&& view.contains(tail_read.1@.0.observation().message)
    &&& cursor.head_tok@.gen_cover_stamp <= tail_read.1@.0.observation().stamp
    &&& (pub_hint matches Some(pr) ==> {
        &&& observations::pub_issued(*pr, key.pub_log)
        &&& pr.1@.0 == cursor.head_tok@.gen_consumed
        &&& view.contains(pr.1@.4)
    })
    &&& idx < meta.owner.1@.chunk_value().slot_values().len()
    &&& *slot == meta.owner.1@.chunk_value().slot_values()[idx as int]
}

pub(in crate::queues) open spec fn consume_slot_done<T, S: SlotStorage<T>>(
    shared: &LiveShared<T, S>,
    before_cursor: ConsumerCursor<T, S>,
    after_cursor: ConsumerCursor<T, S>,
    old_share: ConsumerShare<T, S>,
    pub_hint: Option<&PubReceipt<T>>,
    before_view: ThreadView,
    after_view: ThreadView,
    step: MpConsumeStep<T>,
    next_succ: Option<NextSucc<T, S>>,
) -> bool {
    let key = shared.constant();
    &&& after_view.contains(before_view)
    &&& after_cursor.head_tok.id() == key.consumer_id
    &&& after_cursor.head_chunk == before_cursor.head_chunk
    &&& after_cursor.head_tok@.head_tip == before_cursor.head_tok@.head_tip
    &&& after_cursor.head_tok@.head_pos == before_cursor.head_tok@.head_pos
    &&& after_cursor.head_tok@.head_view == before_cursor.head_tok@.head_view
    &&& after_cursor.give == before_cursor.give
    &&& !(step.item.is_some() && step.crossed)
    &&& (pub_hint matches Some(pr) ==> {
        &&& (step.item.is_some() || step.crossed)
        &&& (before_cursor.head_tok@.gen_stamp == pr.1@.1 ==> !step.crossed)
        &&& (step.item matches Some(v) ==> v == pr.1@.3)
        &&& (step.crossed ==> after_cursor.head_tok@.gen_stamp == pr.1@.1)
    })
    &&& if step.crossed {
        &&& !key.words.bounded()
        &&& before_cursor.head_tok@.gen_stamp < after_cursor.head_tok@.gen_stamp
        &&& after_cursor.head_tok@.gen_consumed == before_cursor.head_tok@.gen_consumed
        &&& observations::gen_issued(after_cursor.gen_receipt, key.gen_log)
        &&& after_cursor.gen_receipt.1@.0 == after_cursor.head_tok@.gen_stamp
        &&& after_cursor.gen_receipt.1@.1.owner.0 == Some(after_cursor.gen_receipt.1@.1.owner.1@)
        &&& after_cursor.gen_receipt.1@.1.owner.1@.binds(after_cursor.gen_receipt.1@.1.pointer)
        &&& after_cursor.gen_receipt.1@.1.owner.1@.chunk_value().slot_values().len() == key.slots
        &&& after_cursor.gen_receipt.1@.1.key.slots() == key.slots
        &&& after_cursor.share matches Some(sh)
            && sh.valid(after_cursor.gen_receipt.1@.1.share_id, remaining(key.slots))
            && sh.resource() == after_cursor.gen_receipt.1@.1.owner
        &&& after_cursor.entry matches Some(er)
            && mp_entry_right_valid(er, after_cursor.gen_receipt.1@.1, key.words.head(), after_view)
        &&& after_cursor.reader.id() == after_cursor.gen_receipt.1@.1.key.reader
        &&& after_cursor.reader@.consumed == after_cursor.head_tok@.gen_consumed
        &&& after_cursor.reader@.hold == Hold::Free
        &&& !after_cursor.head_tok@.word_loaned
        &&& after_cursor.head_tok@.word_loan_hist.is_none()
        &&& after_view.contains(after_cursor.reader@.floor)
        &&& after_view.contains(after_cursor.head_tok@.gen_cover_view)
        &&& after_view.contains(after_cursor.gen_receipt.1@.1.owner.1@.initialized_at())
        &&& forall |i: usize| i < key.slots
            && #[trigger] after_cursor.head_tok@.gen_vacated.contains_key(i)
            ==> after_view.contains(after_cursor.head_tok@.gen_vacated[i].seen)
        &&& next_succ matches Some((succ, succ_stamp))
            && succ.loc() == before_cursor.gen_receipt.1@.1.owner.1@.chunk_value().successor_location()
            && succ.hist().is_max_timestamp(succ_stamp@)
            && succ.hist().get_value(succ_stamp@) == Some(after_cursor.gen_receipt.1@.1.pointer)
            && (succ.get_timestamp(after_view) matches Some(sf) && succ_stamp@ <= sf)
    } else if step.item.is_some() {
        &&& next_succ.is_none()
        &&& key.consumer_cursor_borrowed(after_cursor, old_share, after_view)
        &&& after_cursor.head_tok@.gen_stamp == before_cursor.head_tok@.gen_stamp
        &&& after_cursor.head_tok@.gen_consumed == before_cursor.head_tok@.gen_consumed + 1
        &&& after_cursor.gen_receipt == before_cursor.gen_receipt
    } else {
        &&& next_succ.is_none()
        &&& key.consumer_cursor_borrowed(after_cursor, old_share, after_view)
        &&& after_cursor.head_tok@ == before_cursor.head_tok@
        &&& after_cursor.gen_receipt == before_cursor.gen_receipt
    }
}

#[verifier::spinoff_prover]
proof fn finish_frozen_cross_link<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked cursor: &mut ConsumerCursor<T, S>,
    old_share: ConsumerShare<T, S>,
    tracked entry: GenEntry<T, S>,
    tracked tail_read: &TailRead,
    pub_hint: Option<&PubReceipt<T>>,
    before_acq: ThreadView,
    tracked after_view: ViewSeen,
    val: S::MarkerWord,
    load: LoadData,
) -> (tracked next_succ: NextSucc<T, S>)
    requires
        live_inv(key, prior_state),
        key.observer.is_none() || key.cursor_only,
        key.consumer_cursor_borrowed(*old(cursor), old_share, before_acq),
        prior_state.consumer_auth@ == old(cursor).head_tok@,
        prior_state.generations.contains_key(old(cursor).head_tok@.gen_stamp),
        *old(state) == (LiveState {
            generations: prior_state.generations.remove(old(cursor).head_tok@.gen_stamp),
            ..prior_state
        }),
        entry == (GenEntry {
            life: entry.life,
            ..GenEntry::from_parts(prior_state.generations[old(cursor).head_tok@.gen_stamp])
        }),
        entry.life.is_some(),
        GenEntry::from_parts(prior_state.generations[old(cursor).head_tok@.gen_stamp]).life.is_some(),
        Life::from_parts(entry.life.unwrap()) == Life::from_parts(
            GenEntry::from_parts(prior_state.generations[old(cursor).head_tok@.gen_stamp]).life.unwrap(),
        ),
        Life::from_parts(entry.life.unwrap()).frozen == Some(old(cursor).head_tok@.gen_consumed),
        Life::from_parts(entry.life.unwrap()).loaned_word.is_none(),
        !key.words.bounded(),
        entry.link_handoff.is_some(),
        entry.link_word.is_some(),
        observations::issued(*tail_read, key.tail_reads),
        prior_state.tails@.positions().contains_key(tail_read.1@.0.observation().stamp),
        before_acq.contains(prior_state.tail.hist().thread_view(tail_read.1@.0.observation().stamp)),
        ({
            let g = old(cursor).head_tok@.gen_stamp;
            let consumed = old(cursor).head_tok@.gen_consumed;
            let lh = FrozenLinkHandoff::from_parts(entry.link_handoff.unwrap());
            let g_next = lh.next_gen;
            let eg_next = GenEntry::from_parts(prior_state.generations[g_next]);
            let lw = entry.link_word.unwrap();
            let loaded_ts = tail_read.1@.0.observation().stamp;
            &&& prior_state.generations.contains_key(g_next)
            &&& g < g_next <= prior_state.ledger@.generation_at(prior_state.tails@.tip())
            &&& eg_next.fixed@.key.first == consumed
            &&& eg_next.consumer_start.is_some()
            &&& eg_next.fixed@.born_tail_stamp <= loaded_ts
            &&& lh.publication@.recorded_by(lw)
            &&& S::is_link(lh.publication@.marker())
            &&& lw.hist().is_max_timestamp(lh.publication@.receipt().timestamp)
            &&& lw.get_timestamp(before_acq) matches Some(lf)
                && lh.publication@.receipt().timestamp <= lf
            &&& (pub_hint matches Some(pr) ==> lh.next_gen == pr.1@.1)
            &&& load.order == Ordering::Acquire
            &&& load_acquire(lw, before_acq, after_view@, val, load.timestamp, load.message_view)
        }),
        after_view@.contains(before_acq),
    ensures
        live_inv(key, *final(state)),
        S::is_link(val),
        val == FrozenLinkHandoff::from_parts(entry.link_handoff.unwrap()).publication@.marker(),
        final(cursor).head_tok.id() == key.consumer_id,
        final(cursor).head_chunk == old(cursor).head_chunk,
        final(cursor).give == old(cursor).give,
        final(cursor).entry matches Some(er)
            && mp_entry_right_valid(er, final(cursor).gen_receipt.1@.1, key.words.head(), after_view@),
        final(cursor).head_tok@.head_tip == old(cursor).head_tok@.head_tip,
        final(cursor).head_tok@.head_pos == old(cursor).head_tok@.head_pos,
        final(cursor).head_tok@.head_view == old(cursor).head_tok@.head_view,
        old(cursor).head_tok@.gen_stamp < final(cursor).head_tok@.gen_stamp,
        final(cursor).head_tok@.gen_consumed == old(cursor).head_tok@.gen_consumed,
        pub_hint matches Some(pr) ==> final(cursor).head_tok@.gen_stamp == pr.1@.1,
        observations::gen_issued(final(cursor).gen_receipt, key.gen_log),
        final(cursor).gen_receipt.1@.0 == final(cursor).head_tok@.gen_stamp,
        final(cursor).gen_receipt.1@.1.owner.0 == Some(final(cursor).gen_receipt.1@.1.owner.1@),
        final(cursor).gen_receipt.1@.1.owner.1@.binds(final(cursor).gen_receipt.1@.1.pointer),
        final(cursor).gen_receipt.1@.1.owner.1@.chunk_value().slot_values().len() == key.slots,
        final(cursor).gen_receipt.1@.1.key.slots() == key.slots,
        final(cursor).share matches Some(sh)
            && sh.valid(final(cursor).gen_receipt.1@.1.share_id, remaining(key.slots))
            && sh.resource() == final(cursor).gen_receipt.1@.1.owner,
        final(cursor).reader.id() == final(cursor).gen_receipt.1@.1.key.reader,
        final(cursor).reader@.consumed == final(cursor).head_tok@.gen_consumed,
        final(cursor).reader@.hold == Hold::Free,
        !final(cursor).head_tok@.word_loaned,
        final(cursor).head_tok@.word_loan_hist.is_none(),
        after_view@.contains(final(cursor).reader@.floor),
        after_view@.contains(final(cursor).head_tok@.gen_cover_view),
        after_view@.contains(final(cursor).gen_receipt.1@.1.owner.1@.initialized_at()),
        forall |i: usize| i < key.slots
            && #[trigger] final(cursor).head_tok@.gen_vacated.contains_key(i)
            ==> after_view@.contains(final(cursor).head_tok@.gen_vacated[i].seen),
        next_succ.0.loc() == old(cursor).gen_receipt.1@.1.owner.1@.chunk_value().successor_location(),
        next_succ.0.hist().is_max_timestamp(next_succ.1@),
        next_succ.0.hist().get_value(next_succ.1@) == Some(final(cursor).gen_receipt.1@.1.pointer),
        next_succ.0.get_timestamp(after_view@) matches Some(sf) && next_succ.1@ <= sf,
{
    let ghost g = cursor.head_tok@.gen_stamp;
    let ghost meta = cursor.gen_receipt.1@.1;
    let ghost lh = FrozenLinkHandoff::from_parts(entry.link_handoff.unwrap());
    let ghost g_next = lh.next_gen;
    let ghost loaded_ts = tail_read.1@.0.observation().stamp;
    let ghost lw = entry.link_word.unwrap();
    lh.publication@.expose_record(lw);
    assert(load.timestamp == lh.publication@.receipt().timestamp);
    assert(val == lh.publication@.marker());
    assert(S::is_link(val));
    state.generations.tracked_insert(g, entry.pack());
    preserve_repacked_gen(key, prior_state, *state, g);
    ThreadView::contains_trans(after_view@, before_acq, state.tail.hist().thread_view(loaded_ts));
    ThreadView::contains_trans(after_view@, before_acq, key.base);
    ThreadView::contains_trans(after_view@, before_acq, cursor.head_tok@.head_view);
    ThreadView::contains_trans(after_view@, before_acq, cursor.head_tok@.gen_cover_view);
    ThreadView::contains_trans(after_view@, before_acq, cursor.reader@.floor);
    ThreadView::contains_trans(after_view@, before_acq, meta.owner.1@.initialized_at());
    mp_entry_right_monotonic(cursor.entry.unwrap(), meta, key.words.head(), before_acq, after_view@);
    ThreadView::contains_trans(after_view@, before_acq, cursor.give.unwrap()@.view);
    assert forall |i: usize| i < key.slots && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
        after_view@.contains(cursor.head_tok@.gen_vacated[i].seen) by {
        ThreadView::contains_trans(after_view@, before_acq, cursor.head_tok@.gen_vacated[i].seen);
    };
    commit_cross_link(key, state, cursor, old_share, g, g_next, loaded_ts, after_view)
}

#[verifier::spinoff_prover]
proof fn finish_non_frozen_acquire<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked cursor: &mut ConsumerCursor<T, S>,
    tracked mut entry: GenEntry<T, S>,
    before_life: LiveSlots<T, S>,
    pt_snap: AtomicPointsTo<S::MarkerWord>,
    pub_hint: Option<&PubReceipt<T>>,
    before_acq: ThreadView,
    after_view: ThreadView,
    val: S::MarkerWord,
    load: LoadData,
) -> (tracked lent_out: Option<(
    S::Record,
    Released<ConsumerShare<T, S>>,
    Ghost<AtomicPointsTo<S::MarkerWord>>,
    Ghost<FrontMessage<S::MarkerWord>>,
)>)
    requires
        live_inv(key, prior_state),
        key.observer.is_none() || key.cursor_only,
        prior_state.consumer_auth@ == old(cursor).head_tok@,
        old(cursor).head_tok.id() == key.consumer_id,
        prior_state.generations.contains_key(old(cursor).head_tok@.gen_stamp),
        gen_entry_valid(key, prior_state, old(cursor).head_tok@.gen_stamp),
        *old(state) == (LiveState {
            generations: prior_state.generations.remove(old(cursor).head_tok@.gen_stamp),
            ..prior_state
        }),
        ({
            let g = old(cursor).head_tok@.gen_stamp;
            let consumed = old(cursor).head_tok@.gen_consumed;
            let meta = old(cursor).gen_receipt.1@.1;
            let slot_idx = meta.key.index(consumed);
            let prior_entry = GenEntry::from_parts(prior_state.generations[g]);
            &&& entry.fixed@ == meta && entry.instance == meta.instance && before_life.instance == meta.instance
            &&& prior_entry.life.is_some() && entry.life.is_some()
            &&& before_life == Life::from_parts(prior_entry.life.unwrap())
            &&& before_life == Life::from_parts(entry.life.unwrap())
            &&& entry == (GenEntry { life: entry.life, ..prior_entry })
            &&& before_life.frozen != Some(consumed)
            &&& before_life.key == guarded_key(meta.key, meta.owner, meta.share_id)
            &&& before_life.valid_with_link(entry.link_point@)
            &&& before_life.loaned_word.is_none()
            &&& meta.key.slots() == key.slots
            &&& meta.key.empty == S::link_vacancy()
            &&& S::is_link(meta.key.link)
            &&& before_life.reader@ == old(cursor).reader@
            &&& old(cursor).reader.id() == meta.key.reader
            &&& old(cursor).reader@.consumed == consumed
            &&& old(cursor).reader@.hold == Hold::Free
            &&& before_acq.contains(before_life.floor)
            &&& entry.link_point@.is_some() ==> consumed < before_life.frozen.unwrap()
            &&& before_life.points.contains_key(slot_idx)
            &&& pt_snap == before_life.points[slot_idx]
            &&& (pub_hint matches Some(pr) ==> {
                let full = before_life.with_link_word(entry.link_point@);
                &&& g == pr.1@.1
                &&& before_life.state(consumed) is Published
                &&& before_life.records.contains_key(consumed)
                &&& S::item(before_life.records[consumed].0) == pr.1@.3
                &&& full.messages[slot_idx] matches Some(msg)
                &&& full.all_points()[slot_idx].get_timestamp(before_acq) matches Some(f) && msg.stamp <= f
            })
        }),
        load.order == Ordering::Acquire,
        load_acquire(pt_snap, before_acq, after_view, val, load.timestamp, load.message_view),
        after_view.contains(before_acq),
    ensures
        live_inv(key, *final(state)),
        lent_out.is_none() <==> val == S::link_vacancy(),
        pub_hint.is_some() ==> lent_out.is_some(),
        lent_out.is_none() ==> *final(cursor) == *old(cursor),
        lent_out matches Some((rec_parts, share_guard, pt_out, msg)) ==> {
            let meta = old(cursor).gen_receipt.1@.1;
            let consumed = old(cursor).head_tok@.gen_consumed;
            let slot_idx = meta.key.index(consumed);
            &&& (meta.key.full)(val)
            &&& final(cursor).head_tok == old(cursor).head_tok
            &&& final(cursor).share == old(cursor).share
            &&& final(cursor).entry == old(cursor).entry
            &&& final(cursor).give == old(cursor).give
            &&& final(cursor).head_chunk == old(cursor).head_chunk
            &&& final(cursor).gen_receipt == old(cursor).gen_receipt
            &&& final(cursor).reader.id() == meta.key.reader
            &&& final(cursor).reader@.consumed == consumed
            &&& final(cursor).reader@.hold == Hold::Loaned
            &&& final(cursor).reader@.lent == Some((rec_parts, share_guard))
            &&& after_view.contains(final(cursor).reader@.floor)
            &&& (meta.key.records)(slot_idx, rec_parts, pt_out@, msg@)
            &&& lends(meta.owner, meta.share_id, slot_idx, share_guard, msg@.message)
            &&& msg@.word == val
            &&& after_view.contains(msg@.message)
            &&& (pub_hint matches Some(pr) ==> S::item(rec_parts) == pr.1@.3)
        },
{
    let ghost g = cursor.head_tok@.gen_stamp;
    let ghost consumed = cursor.head_tok@.gen_consumed;
    let ghost meta = cursor.gen_receipt.1@.1;
    let ghost slot_idx = meta.key.index(consumed);
    let tracked mut life = Life::unpack(entry.life.tracked_take(), entry.instance.clone());
    assert(life == before_life);
    let ghost full_life = life.with_link_word(entry.link_point@);
    assert(full_life.valid());
    full_life.slot_words(slot_idx);
    full_life.points[slot_idx].get_timestamp_monotonic(before_acq, life.floor);
    assert(seen_at(full_life.points[slot_idx], before_acq, life.empties[slot_idx]));
    classify_acquire(
        full_life.points[slot_idx], before_acq, after_view, life.empties[slot_idx],
        S::link_vacancy(), life.messages[slot_idx], val, load,
    );
    if val == S::link_vacancy() {
        if let Some(_pr) = pub_hint {
            let ghost msg_h = full_life.messages[slot_idx].unwrap();
            assert(full_life.points[slot_idx].get_timestamp(before_acq) matches Some(f) && msg_h.stamp <= f);
            assert(load.timestamp >= msg_h.stamp);
            assert(full_life.empties[slot_idx] < msg_h.stamp);
            assert(full_life.marks.contains_key(consumed) && full_life.live(consumed));
            assert(full_life.state(consumed).has_message());
            assert(full_life.message(consumed) == Some(msg_h));
            assert(load.timestamp == msg_h.stamp);
            assert(val == msg_h.word);
            assert((full_life.key.full)(val));
            assert(false);
        }
        entry.life = Some(life.pack());
        state.generations.tracked_insert(g, entry.pack());
        preserve_repacked_gen(key, prior_state, *state, g);
        None
    } else {
        assert(life.messages[slot_idx] is Some);
        if consumed == life.end {
            assert(!full_life.occupied(slot_idx)) by {
                if full_life.occupied(slot_idx) {
                    let q = choose |q: int| full_life.live(q) && #[trigger] full_life.key.index(q) == slot_idx;
                    assert(false);
                }
            };
            assert(full_life.vacant.contains_key(slot_idx));
            assert(false);
        }
        assert(full_life.marks.contains_key(consumed) && full_life.live(consumed));
        assert(full_life.state(consumed).has_message());
        assert(!(full_life.state(consumed) is Linked));
        assert(full_life.records.contains_key(consumed));
        assert(before_life.records.contains_key(consumed));
        assert((full_life.key.full)(val));
        assert((meta.key.full)(val));
        ThreadView::contains_trans(after_view, before_acq, life.floor);
        let tracked (rec_parts, share_guard) = life.lend_with_link(
            &mut cursor.reader, entry.link_point@, load, before_acq, after_view, val,
        );
        let ghost msg = before_life.message(consumed).unwrap();
        let ghost after_life = life;
        assert(entry.retired.is_none()) by {
            reveal(gen_entry_valid_fields);
            assert(gen_entry_valid(key, prior_state, g));
        };
        entry.life = Some(life.pack());
        state.generations.tracked_insert(g, entry.pack());
        let _cov = commit_lend_slot(key, prior_state, state, g, before_life, after_life, after_view);
        Some((rec_parts, share_guard, Ghost(pt_snap), Ghost(msg)))
    }
}

#[verifier::spinoff_prover]
proof fn finish_retire_slot<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked cursor: &mut ConsumerCursor<T, S>,
    tracked mut entry: GenEntry<T, S>,
    before_life: LiveSlots<T, S>,
    item: T,
    tracked vac_payload: S::Vacancy,
    tracked share_guard: Released<ConsumerShare<T, S>>,
    tracked word_val: AtomicPointsTo<S::MarkerWord>,
    clear: StoreData,
    before_clear: ThreadView,
    after_clear: ThreadView,
    after_acq: ThreadView,
)
    requires
        live_inv(key, prior_state),
        key.observer.is_none() || key.cursor_only,
        prior_state.consumer_auth@ == old(cursor).head_tok@,
        old(cursor).head_tok.id() == key.consumer_id,
        prior_state.generations.contains_key(old(cursor).head_tok@.gen_stamp),
        gen_entry_valid(key, prior_state, old(cursor).head_tok@.gen_stamp),
        *old(state) == (LiveState {
            generations: prior_state.generations.remove(old(cursor).head_tok@.gen_stamp),
            ..prior_state
        }),
        ({
            let g = old(cursor).head_tok@.gen_stamp;
            let consumed = old(cursor).head_tok@.gen_consumed;
            let meta = old(cursor).gen_receipt.1@.1;
            let slot_idx = meta.key.index(consumed);
            let prior_entry = GenEntry::from_parts(prior_state.generations[g]);
            &&& entry.fixed@ == meta && entry.instance == meta.instance && before_life.instance == meta.instance
            &&& prior_entry.life.is_some() && entry.life.is_some()
            &&& before_life == Life::from_parts(prior_entry.life.unwrap())
            &&& entry == (GenEntry { life: entry.life, ..prior_entry })
            &&& before_life.key == guarded_key(meta.key, meta.owner, meta.share_id)
            &&& before_life.valid_with_link(entry.link_point@)
            &&& before_life.loaned_word.is_none()
            &&& meta.key.slots() == key.slots
            &&& before_life.reader@ == old(cursor).reader@
            &&& old(cursor).reader.id() == meta.key.reader
            &&& old(cursor).reader@.consumed == consumed
            &&& old(cursor).reader@.hold == Hold::Loaned
            &&& old(cursor).reader@.lent matches Some(record) && S::item(record.0) == item
            &&& entry.link_point@.is_some() ==> consumed < before_life.frozen.unwrap()
            &&& before_life.points.contains_key(slot_idx)
            &&& Life::from_parts(entry.life.unwrap()) == (Life { points: before_life.points.remove(slot_idx), ..before_life })
            &&& clear.order == Ordering::Relaxed
            &&& store_relaxed(
                before_life.points[slot_idx], word_val, before_clear, after_clear,
                meta.key.empty, clear.timestamp, clear.message_view,
            )
            &&& after_clear.contains(before_clear)
            &&& before_clear.contains(after_acq)
            &&& after_acq.contains(before_life.floor)
            &&& (meta.key.vacant)(slot_idx, vac_payload, after_clear)
            &&& lends(meta.owner, meta.share_id, slot_idx, share_guard, after_clear)
        }),
    ensures
        live_inv(key, *final(state)),
        crate::queues::sp_access::verus::multi_producer::fifo::removals(
            final(state).pub_table@, final(state).consumer_auth@.gen_consumed,
        ).last().3 == item,
        final(cursor).head_tok.id() == key.consumer_id,
        final(cursor).head_tok@.head_tip == old(cursor).head_tok@.head_tip,
        final(cursor).head_tok@.head_pos == old(cursor).head_tok@.head_pos,
        final(cursor).head_tok@.head_view == old(cursor).head_tok@.head_view,
        final(cursor).head_tok@.gen_stamp == old(cursor).head_tok@.gen_stamp,
        final(cursor).head_tok@.gen_consumed == old(cursor).head_tok@.gen_consumed + 1,
        final(cursor).head_tok@.gen_cover_view == after_clear,
        final(cursor).share == old(cursor).share,
        final(cursor).entry == old(cursor).entry,
        final(cursor).give == old(cursor).give,
        final(cursor).head_chunk == old(cursor).head_chunk,
        final(cursor).gen_receipt == old(cursor).gen_receipt,
        final(cursor).reader.id() == old(cursor).gen_receipt.1@.1.key.reader,
        final(cursor).reader@.consumed == old(cursor).head_tok@.gen_consumed + 1,
        final(cursor).reader@.hold == Hold::Free,
        !final(cursor).head_tok@.word_loaned,
        final(cursor).head_tok@.word_loan_hist.is_none(),
        after_clear.contains(final(cursor).reader@.floor),
        forall |i: usize| i < key.slots
            && #[trigger] final(cursor).head_tok@.gen_vacated.contains_key(i)
            ==> after_clear.contains(final(cursor).head_tok@.gen_vacated[i].seen),
{
    let ghost g = cursor.head_tok@.gen_stamp;
    let ghost consumed = cursor.head_tok@.gen_consumed;
    let tracked mut life = Life::unpack(entry.life.tracked_take(), entry.instance.clone());
    ThreadView::contains_trans(before_clear, after_acq, before_life.floor);
    ThreadView::contains_trans(after_clear, before_clear, after_acq);
    let tracked held = life.take_with_link(
        before_life, entry.link_point@, &mut cursor.reader,
        (vac_payload, share_guard), word_val, clear, before_clear, after_clear, after_clear,
    );
    life.retire_with_link(entry.link_point@, &mut cursor.reader, held);
    let ghost after_life = life;
    let ghost full_before = before_life.with_link_word(entry.link_point@);
    assert(full_before.valid());
    assert(full_before.marks.contains_key(consumed) && full_before.state(consumed) is Loaned);
    assert(full_before.floor.contains(full_before.marks[consumed]@.granted));
    ThreadView::contains_trans(after_acq, before_life.floor, before_life.marks[consumed]@.granted);
    ThreadView::contains_trans(after_clear, after_acq, before_life.marks[consumed]@.granted);
    assert(entry.retired.is_none()) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior_state, g));
    };
    entry.life = Some(life.pack());
    state.generations.tracked_insert(g, entry.pack());
    commit_retire_slot(
        key, prior_state, state, &mut cursor.head_tok, g,
        before_life, after_life, after_clear,
    );
    let ghost full_after = after_life.with_link_word(entry.link_point@);
    assert(full_after.valid());
    assert forall |i: usize| i < key.slots && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
        after_clear.contains(cursor.head_tok@.gen_vacated[i].seen) by {
        full_after.slot_words(i);
    };
}

/// Sealed slot-level consumer step under `LiveShared<T, S>`.
#[allow(
    private_bounds,
    private_interfaces,
    reason = "internal consumer step stays inside the queues module"
)]
pub(in crate::queues) trait LiveConsume<T>: SlotStorage<T> {
    /// # Safety
    /// The caller owns the sole consumer cursor and borrows `self` from the consumer's current
    /// chunk at `pos_ticket`.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost receipts erase from native Rust"
    )]
    unsafe fn mp_consume_slot_at(
        &self,
        pos_ticket: i64,
        Tracked(shared): Tracked<&LiveShared<T, Self>>,
        Tracked(cursor): Tracked<&mut ConsumerCursor<T, Self>>,
        Ghost(old_share): Ghost<ConsumerShare<T, Self>>,
        Tracked(tail_read): Tracked<TailRead>,
        Tracked(pub_hint): Tracked<Option<&PubReceipt<T>>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: (MpConsumeStep<T>, Tracked<Option<NextSucc<T, Self>>>))
        requires consume_slot_ready(self, pos_ticket, shared, *old(cursor), old_share, tail_read, pub_hint, old(view)@),
        ensures consume_slot_done(
            shared, *old(cursor), *final(cursor), old_share, pub_hint, old(view)@, final(view)@, out.0, out.1@,
        ),
        opens_invariants any
        no_unwind;
}

} // verus!

#[verus_verify]
impl<T> LiveConsume<T> for TaggedSlot<T> {
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[allow(
        clippy::type_complexity,
        unused_variables,
        reason = "ghost receipts and pos_ticket erase from native Rust"
    )]
    unsafe fn mp_consume_slot_at(
        &self,
        pos_ticket: i64,
        _shared: Tracked<&LiveShared<T, Self>>,
        _cursor: Tracked<&mut ConsumerCursor<T, Self>>,
        _old_share: Ghost<ConsumerShare<T, Self>>,
        _tail_read: Tracked<TailRead>,
        _pub_hint: Tracked<Option<&PubReceipt<T>>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> (MpConsumeStep<T>, Tracked<Option<NextSucc<T, Self>>>) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked cursor = _cursor.get();
            let ghost old_share = _old_share@;
            let tracked tail_read = _tail_read.get();
            let tracked pub_hint = _pub_hint.get();
            let tracked view = _view.get();
            let ghost key = shared.constant();
            let ghost g = cursor.head_tok@.gen_stamp;
            let ghost consumed = cursor.head_tok@.gen_consumed;
            let ghost meta = cursor.gen_receipt.1@.1;
            let ghost slot_idx = meta.key.index(consumed);
            let ghost before_acq = view@;
            let tracked mut lent_out: Option<(
                TaggedParts<T>,
                Released<ConsumerShare<T, Self>>,
                Ghost<AtomicPointsTo<u8>>,
                Ghost<FrontMessage<u8>>,
            )> = None;
            let tracked mut next_succ_out: Option<NextSucc<T, Self>> = None;
            assert(EMPTY != LINK && FULL != LINK && FULL != EMPTY) by (compute);
        }
        let observed: u8;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let tracked mut state = LiveState::unpack(parts);
                let ghost prior_state = state;
                proof {
                    open_live_words(key, state);
                    open_consumer_entry_facts(key, &state, cursor, old_share, &tail_read, pos_ticket, before_acq);
                    if let Some(pr) = pub_hint {
                        open_pub_hint_facts(key, &state, cursor, pr, before_acq);
                    }
                    expose_tagged_accepts(meta.key, meta.owner.1@.chunk_value().slot_values());
                    meta.key.index_is_mod(consumed);
                    expose_tagged_link_words(self, LINK);
                    expose_tagged_link_words(self, EMPTY);
                }
                let tracked entry_parts = state.generations.tracked_remove(g);
                let tracked mut entry = GenEntry::unpack(entry_parts);
                let tracked mut life = Life::unpack(entry.life.tracked_take(), entry.instance.clone());
                let ghost before_life = life;
                let ghost is_frozen = life.frozen == Some(consumed);
                let tracked word_val = if is_frozen {
                    entry.link_word.tracked_take()
                } else {
                    let ghost full = life.with_link_word(entry.link_point@);
                    assert(full.valid());
                    assert(full.rights_valid());
                    life.reader.agree(&cursor.reader);
                    if entry.link_point@.is_some() {
                        assert(consumed < life.frozen.unwrap());
                        let ghost fr = life.frozen.unwrap();
                        if life.key.index(fr) == slot_idx {
                            life.key.same_slot_same_position(consumed, fr);
                            assert(false);
                        }
                    }
                    full.slot_words(slot_idx);
                    assert(before_life.points.contains_key(slot_idx));
                    life.extract_consumer_word(&cursor.reader, entry.link_point@)
                };
                let (val, Ghost(load)) = self.state.atomic.load(Ordering::Acquire, Tracked(view), Tracked(&word_val));
                observed = val;
                proof {
                    expose_tagged_link_words(self, val);
                    if is_frozen {
                        entry.link_word = Some(word_val);
                        entry.life = Some(life.pack());
                        let tracked next_succ = finish_frozen_cross_link(
                            key, prior_state, &mut state, cursor, old_share, entry,
                            &tail_read, pub_hint, before_acq, *view, val, load,
                        );
                        next_succ_out = Some(next_succ);
                    } else {
                        let ghost pt_snap = word_val;
                        life.points.tracked_insert(slot_idx, word_val);
                        assert(life.points =~= before_life.points);
                        assert(life == before_life);
                        entry.life = Some(life.pack());
                        lent_out = finish_non_frozen_acquire(
                            key, prior_state, &mut state, cursor, entry, before_life, pt_snap,
                            pub_hint, before_acq, view@, val, load,
                        );
                    }
                    parts = state.pack();
                }
            });
        }};
        if observed == EMPTY {
            proof! {
                ThreadView::contains_trans(view@, before_acq, key.base);
                ThreadView::contains_trans(view@, before_acq, cursor.head_tok@.head_view);
                ThreadView::contains_trans(view@, before_acq, cursor.head_tok@.gen_cover_view);
                ThreadView::contains_trans(view@, before_acq, cursor.reader@.floor);
                ThreadView::contains_trans(view@, before_acq, meta.owner.1@.initialized_at());
                if !key.words.bounded() {
                    mp_entry_right_monotonic(cursor.entry.unwrap(), meta, key.words.head(), before_acq, view@);
                    ThreadView::contains_trans(view@, before_acq, cursor.give.unwrap()@.view);
                }
                assert forall |i: usize| i < key.slots && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
                    view@.contains(cursor.head_tok@.gen_vacated[i].seen) by {
                    ThreadView::contains_trans(view@, before_acq, cursor.head_tok@.gen_vacated[i].seen);
                };
            }
            return verus_exec_expr! { (MpConsumeStep { item: None, crossed: false }, Tracked(None)) };
        }
        if observed == LINK {
            return verus_exec_expr! { (MpConsumeStep { item: None, crossed: true }, Tracked(next_succ_out)) };
        }
        proof_decl! {
            let ghost after_acq = view@;
            let tracked (rec_parts, share_guard, Ghost(pt_snap), Ghost(msg)) = lent_out.tracked_unwrap();
            let ghost slots = meta.owner.1@.chunk_value().slot_values();
            expose_tagged_item(rec_parts);
            let tracked published = PublishedValue::unpack_recorded(slots, slot_idx, rec_parts, pt_snap, msg);
            let tracked readable = published.access(self, pt_snap, *view);
            let tracked cell_perm;
        }
        let item = {
            proof_with! { Tracked(readable), Ghost(pt_snap) => Tracked(cell_perm) }
            self.take_readable()
        };
        proof_decl! {
            let tracked (vac_cell, next_seen) = ViewAt::new_incl(cell_perm, *view);
            *view = next_seen;
            let ghost before_clear = view@;
            ThreadView::contains_trans(before_clear, after_acq, before_acq);
            ThreadView::contains_trans(before_clear, after_acq, msg.message);
            ThreadView::contains_trans(before_clear, msg.message, share_guard.0.thread_view());
        }
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let tracked mut state = LiveState::unpack(parts);
                let ghost prior_state = state;
                proof {
                    open_live_words(key, state);
                    open_loaned_entry_facts(key, &state, cursor);
                }
                let tracked entry_parts = state.generations.tracked_remove(g);
                let tracked mut entry = GenEntry::unpack(entry_parts);
                let tracked mut life = Life::unpack(entry.life.tracked_take(), entry.instance.clone());
                let ghost before_life = life;
                proof {
                    let full = life.with_link_word(entry.link_point@);
                    assert(full.valid());
                    assert(full.rights_valid());
                    life.reader.agree(&cursor.reader);
                    if entry.link_point@.is_some() {
                        assert(consumed < life.frozen.unwrap());
                        let ghost fr = life.frozen.unwrap();
                        if life.key.index(fr) == slot_idx {
                            life.key.same_slot_same_position(consumed, fr);
                            assert(false);
                        }
                    }
                    full.slot_words(slot_idx);
                    assert(before_life.points.contains_key(slot_idx));
                }
                let tracked mut word_val = life.extract_consumer_word(&cursor.reader, entry.link_point@);
                let Ghost(clear) = self.state.atomic.store(EMPTY, Ordering::Relaxed, Tracked(view), Tracked(&mut word_val));
                proof {
                    let ghost after_clear = view@;
                    ThreadView::contains_trans(after_clear, before_clear, vac_cell.thread_view());
                    ThreadView::contains_trans(after_clear, before_clear, share_guard.0.thread_view());
                    match_tagged_vacancy(slots, slot_idx, vac_cell, after_clear);
                    entry.life = Some(life.pack());
                    finish_retire_slot(
                        key, prior_state, &mut state, cursor, entry, before_life, item,
                        vac_cell, share_guard, word_val, clear, before_clear, after_clear, after_acq,
                    );
                    parts = state.pack();
                }
            });
        }};
        proof! {
            ThreadView::contains_trans(view@, before_clear, before_acq);
            ThreadView::contains_trans(view@, before_acq, key.base);
            ThreadView::contains_trans(view@, before_acq, cursor.head_tok@.head_view);
            ThreadView::contains_trans(view@, before_acq, meta.owner.1@.initialized_at());
            if !key.words.bounded() {
                mp_entry_right_monotonic(cursor.entry.unwrap(), meta, key.words.head(), before_acq, view@);
                ThreadView::contains_trans(view@, before_acq, cursor.give.unwrap()@.view);
            }
        }
        verus_exec_expr! { (MpConsumeStep { item: Some(item), crossed: false }, Tracked(None)) }
    }
}

#[verus_verify]
impl<T: CompactPointer> LiveConsume<T> for PointerSlot<T> {
    #[inline(always)]
    #[verus_verify(spinoff_prover)]
    #[allow(
        clippy::type_complexity,
        unused_variables,
        reason = "ghost receipts and pos_ticket erase from native Rust"
    )]
    unsafe fn mp_consume_slot_at(
        &self,
        pos_ticket: i64,
        _shared: Tracked<&LiveShared<T, Self>>,
        _cursor: Tracked<&mut ConsumerCursor<T, Self>>,
        _old_share: Ghost<ConsumerShare<T, Self>>,
        _tail_read: Tracked<TailRead>,
        _pub_hint: Tracked<Option<&PubReceipt<T>>>,
        _view: Tracked<&mut ViewSeen>,
    ) -> (MpConsumeStep<T>, Tracked<Option<NextSucc<T, Self>>>) {
        proof_decl! {
            let tracked shared = _shared.get();
            let tracked cursor = _cursor.get();
            let ghost old_share = _old_share@;
            let tracked tail_read = _tail_read.get();
            let tracked pub_hint = _pub_hint.get();
            let tracked view = _view.get();
            let ghost key = shared.constant();
            let ghost g = cursor.head_tok@.gen_stamp;
            let ghost consumed = cursor.head_tok@.gen_consumed;
            let ghost meta = cursor.gen_receipt.1@.1;
            let ghost slot_idx = meta.key.index(consumed);
            let ghost before_acq = view@;
            let tracked mut lent_out: Option<(
                CompactParts<T>,
                Released<ConsumerShare<T, Self>>,
                Ghost<AtomicPointsTo<*mut u8>>,
                Ghost<FrontMessage<*mut u8>>,
            )> = None;
            let tracked mut next_succ_out: Option<NextSucc<T, Self>> = None;
            assert(LINK_ADDRESS != 0) by (compute);
        }
        let observed: *mut u8;
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let tracked mut state = LiveState::unpack(parts);
                let ghost prior_state = state;
                proof {
                    open_live_words(key, state);
                    open_consumer_entry_facts(key, &state, cursor, old_share, &tail_read, pos_ticket, before_acq);
                    if let Some(pr) = pub_hint {
                        open_pub_hint_facts(key, &state, cursor, pr, before_acq);
                    }
                    expose_compact_accepts(meta.key, meta.owner.1@.chunk_value().slot_values());
                    meta.key.index_is_mod(consumed);
                    expose_compact_link_words(self, ptr::null_mut::<u8>());
                }
                let tracked entry_parts = state.generations.tracked_remove(g);
                let tracked mut entry = GenEntry::unpack(entry_parts);
                let tracked mut life = Life::unpack(entry.life.tracked_take(), entry.instance.clone());
                let ghost before_life = life;
                let ghost is_frozen = life.frozen == Some(consumed);
                let tracked word_val = if is_frozen {
                    entry.link_word.tracked_take()
                } else {
                    let ghost full = life.with_link_word(entry.link_point@);
                    assert(full.valid());
                    assert(full.rights_valid());
                    life.reader.agree(&cursor.reader);
                    if entry.link_point@.is_some() {
                        assert(consumed < life.frozen.unwrap());
                        let ghost fr = life.frozen.unwrap();
                        if life.key.index(fr) == slot_idx {
                            life.key.same_slot_same_position(consumed, fr);
                            assert(false);
                        }
                    }
                    full.slot_words(slot_idx);
                    assert(before_life.points.contains_key(slot_idx));
                    life.extract_consumer_word(&cursor.reader, entry.link_point@)
                };
                let (val, Ghost(load)) = self.ptr.atomic.load(Ordering::Acquire, Tracked(view), Tracked(&word_val));
                observed = val;
                proof {
                    expose_compact_link_words(self, val);
                    if is_frozen {
                        entry.link_word = Some(word_val);
                        entry.life = Some(life.pack());
                        let tracked next_succ = finish_frozen_cross_link(
                            key, prior_state, &mut state, cursor, old_share, entry,
                            &tail_read, pub_hint, before_acq, *view, val, load,
                        );
                        next_succ_out = Some(next_succ);
                    } else {
                        let ghost pt_snap = word_val;
                        life.points.tracked_insert(slot_idx, word_val);
                        assert(life.points =~= before_life.points);
                        assert(life == before_life);
                        entry.life = Some(life.pack());
                        lent_out = finish_non_frozen_acquire(
                            key, prior_state, &mut state, cursor, entry, before_life, pt_snap,
                            pub_hint, before_acq, view@, val, load,
                        );
                    }
                    parts = state.pack();
                }
            });
        }};
        if observed.addr() == 0 {
            proof! {
                ThreadView::contains_trans(view@, before_acq, key.base);
                ThreadView::contains_trans(view@, before_acq, cursor.head_tok@.head_view);
                ThreadView::contains_trans(view@, before_acq, cursor.head_tok@.gen_cover_view);
                ThreadView::contains_trans(view@, before_acq, cursor.reader@.floor);
                ThreadView::contains_trans(view@, before_acq, meta.owner.1@.initialized_at());
                if !key.words.bounded() {
                    mp_entry_right_monotonic(cursor.entry.unwrap(), meta, key.words.head(), before_acq, view@);
                    ThreadView::contains_trans(view@, before_acq, cursor.give.unwrap()@.view);
                }
                assert forall |i: usize| i < key.slots && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
                    view@.contains(cursor.head_tok@.gen_vacated[i].seen) by {
                    ThreadView::contains_trans(view@, before_acq, cursor.head_tok@.gen_vacated[i].seen);
                };
            }
            return verus_exec_expr! { (MpConsumeStep { item: None, crossed: false }, Tracked(None)) };
        }
        if observed.addr() == LINK_ADDRESS {
            return verus_exec_expr! { (MpConsumeStep { item: None, crossed: true }, Tracked(next_succ_out)) };
        }
        proof_decl! {
            let ghost after_acq = view@;
            let tracked (rec_parts, share_guard, Ghost(pt_snap), Ghost(msg)) = lent_out.tracked_unwrap();
            let ghost slots = meta.owner.1@.chunk_value().slot_values();
            expose_compact_item(rec_parts);
            let ghost publication = PointerSlot::<T>::item(rec_parts);
            let tracked published = CompactPublication::unpack_recorded(slots, slot_idx, rec_parts, pt_snap, msg);
            let tracked readable = published.access(self, pt_snap, *view);
            ThreadView::contains_trans(after_acq, msg.message, share_guard.0.thread_view());
            assert(observed == readable.raw());
        }
        let null_ptr = ptr::null_mut();
        verus_exec_expr! {{
            open_atomic_invariant!(shared.objective().inner() => parts => {
                let tracked mut state = LiveState::unpack(parts);
                let ghost prior_state = state;
                proof {
                    open_live_words(key, state);
                    open_loaned_entry_facts(key, &state, cursor);
                }
                let tracked entry_parts = state.generations.tracked_remove(g);
                let tracked mut entry = GenEntry::unpack(entry_parts);
                let tracked mut life = Life::unpack(entry.life.tracked_take(), entry.instance.clone());
                let ghost before_life = life;
                proof {
                    let full = life.with_link_word(entry.link_point@);
                    assert(full.valid());
                    assert(full.rights_valid());
                    life.reader.agree(&cursor.reader);
                    if entry.link_point@.is_some() {
                        assert(consumed < life.frozen.unwrap());
                        let ghost fr = life.frozen.unwrap();
                        if life.key.index(fr) == slot_idx {
                            life.key.same_slot_same_position(consumed, fr);
                            assert(false);
                        }
                    }
                    full.slot_words(slot_idx);
                    assert(before_life.points.contains_key(slot_idx));
                }
                let tracked mut word_val = life.extract_consumer_word(&cursor.reader, entry.link_point@);
                let Ghost(clear) = self.ptr.atomic.store(null_ptr, Ordering::Relaxed, Tracked(view), Tracked(&mut word_val));
                proof {
                    let ghost after_clear = view@;
                    ThreadView::contains_trans(after_clear, after_acq, share_guard.0.thread_view());
                    entry.life = Some(life.pack());
                    finish_retire_slot(
                        key, prior_state, &mut state, cursor, entry, before_life, publication,
                        (), share_guard, word_val, clear, after_acq, after_clear, after_acq,
                    );
                    parts = state.pack();
                }
            });
        }};
        proof! {
            ThreadView::contains_trans(view@, after_acq, readable.required_view());
            ThreadView::contains_trans(view@, after_acq, before_acq);
            ThreadView::contains_trans(view@, before_acq, key.base);
            ThreadView::contains_trans(view@, before_acq, cursor.head_tok@.head_view);
            ThreadView::contains_trans(view@, before_acq, meta.owner.1@.initialized_at());
            if !key.words.bounded() {
                mp_entry_right_monotonic(cursor.entry.unwrap(), meta, key.words.head(), before_acq, view@);
                ThreadView::contains_trans(view@, before_acq, cursor.give.unwrap()@.view);
            }
        }
        // SAFETY: The slot word was cleared and `readable` carries exclusive ownership of `observed`.
        let item = unsafe {
            proof_with! { Tracked(readable), Tracked(&*view), Ghost(pt_snap) }
            self.recover_read(observed)
        };
        proof! { assert(item == publication); }
        verus_exec_expr! { (MpConsumeStep { item: Some(item), crossed: false }, Tracked(None)) }
    }
}
