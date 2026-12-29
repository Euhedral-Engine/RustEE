// verus: proven
//! Protocol window adapter connecting `UnifiedConsumerOps<T>` to `LiveShared<T, S>` and
//! `BoundedMpAccess<T, S>`, plus zero-instruction proof helpers for compact word-loan restoration,
//! MP transfer retirement, and stationary bounded-MP front give-back.

#[cfg(verus_keep_ghost)]
use super::super::unified_consumer::{
    UnifiedBmpHeld, UnifiedConsumerWindow, UnifiedMpHeld, UnifiedMpTaken,
};
#[cfg(verus_keep_ghost)]
use super::super::{Chunk, SlotStorage};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::boxed_storage::live_window_types::ConsumerShare;
#[cfg(verus_keep_ghost)]
use super::super::unified_consumer::MpObserveStep;
#[cfg(verus_keep_ghost)]
use super::super::{EMPTY, FULL, LINK};
#[cfg(verus_keep_ghost)]
use super::mp_consume::open_pub_hint_facts;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::RESIZING;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::fifo;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::{
    ConsumerCursor, ConsumerHeadState, ConsumerHeadTok, FrozenLinkHandoff, GenEntry, LiveKey,
    LiveMpOpt, LiveShared, LiveSlots, LiveState, LiveStateParts, StagedNext, StagedNextParts,
    all_gen_fixed_map, gen_entry_valid, gen_entry_valid_fields, live_inv, live_mp_inv_iff,
    mp_entry_right_monotonic, mp_entry_right_valid, preserve_repacked_gen,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live_consumer_transitions::{
    MpCrossLinkRetirement, commit_cross_link_and_retire, commit_lend_slot_with_pub,
    commit_republish_slot, commit_retire_taken_slot, commit_take_slot, commit_word_loan_toggle,
    open_mp_consumer_gen,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live_transitions::commit_retire_slot;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::observations::{self, PubReceipt};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_mp::consumer::ConsumerRest;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_mp::logs::window_snap_valid;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_mp::state::{MpLife, MpLifeParts};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_mp::{
    BoundedMpAccess, BoundedMpKey, BoundedMpOptPred, BoundedMpPred, BoundedMpState, WindowSnap,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::{FrontMessage, classify_acquire, visible_front};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::life::{Hold, Life, seen_at};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::loan::Released;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::shares::{guarded_key, lends, remaining};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::ownership::Occurrence;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, store_relaxed,
    store_release,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use std::sync::atomic::Ordering;
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant_in_proof;

verus! {

broadcast use {
    group_view_history,
    group_thread_view_axioms,
    live_mp_inv_iff,
};

/// Metadata carried alongside a live-MP loaned front slot.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct MpHeldMeta<T, S: SlotStorage<T>> {
    pub ghost gen_stamp: nat,
    pub ghost pos: int,
    pub ghost index: usize,
    pub ghost point: AtomicPointsTo<S::MarkerWord>,
    pub ghost msg: FrontMessage<S::MarkerWord>,
    pub ghost seen: ThreadView,
    pub ghost item: T,
    pub ghost rec: S::Record,
    pub tracked share_guard: Released<ConsumerShare<T, S>>,
    pub tracked receipt: PubReceipt<T>,
}

/// Metadata carried alongside a live-MP taken front slot during `sc_transfer`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct MpTakenMeta<T, S: SlotStorage<T>> {
    pub ghost gen_stamp: nat,
    pub ghost pos: int,
    pub ghost index: usize,
    pub ghost seen: ThreadView,
    pub ghost item: T,
    pub tracked share_guard: Released<ConsumerShare<T, S>>,
    pub tracked receipt: PubReceipt<T>,
}

/// An Acquire read of the vacant marker, issued at the physical front.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct MpVacancy<T, S: SlotStorage<T>> {
    ghost head: ConsumerHeadTok,
    ghost position: int,
    ghost generation_receipt: crate::queues::sp_access::verus::multi_producer::live::LiveGenReceipt<T, S>,
    ghost slot: S,
    ghost point: AtomicPointsTo<S::MarkerWord>,
    ghost load: LoadData,
    ghost before: ThreadView,
    ghost after: ThreadView,
    ghost phantom: core::marker::PhantomData<T>,
}

impl<T, S: SlotStorage<T>> MpVacancy<T, S> {
    pub closed spec fn position(&self) -> int { self.position }

    pub closed spec fn generation(&self) -> nat { self.generation_receipt.1@.0 }

    pub closed spec fn observed_from(&self) -> ThreadView { self.before }

    pub closed spec fn observed_at(&self) -> ThreadView { self.after }

    pub(in crate::queues) closed spec fn observed(&self, key: LiveKey<T, S>) -> bool {
        let meta = self.generation_receipt.1@.1;
        let slots = meta.owner.1@.chunk_value().slot_values();
        let index = meta.key.index(self.position);
        &&& self.head.id() == key.consumer_id
        &&& self.head@.gen_stamp == self.generation()
        &&& self.head@.gen_consumed == self.position
        &&& observations::gen_issued(self.generation_receipt, key.gen_log)
        &&& meta.key.slots() == key.slots == slots.len()
        &&& index < slots.len()
        &&& self.slot == slots[index as int]
        &&& self.point.loc() == self.slot.link_location()
        &&& self.load.order == Ordering::Acquire
        &&& load_acquire(
            self.point, self.before, self.after, S::link_vacancy(), self.load.timestamp, self.load.message_view,
        )
        &&& self.after.contains(self.before)
    }
}

proof fn record_vacancy<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, tracked cursor: &mut ConsumerCursor<T, S>,
    slot: S, point: AtomicPointsTo<S::MarkerWord>, load: LoadData, before: ThreadView, after: ThreadView,
)
    requires
        old(cursor).head_tok.id() == key.consumer_id,
        observations::gen_issued(old(cursor).gen_receipt, key.gen_log),
        old(cursor).gen_receipt.1@.0 == old(cursor).head_tok@.gen_stamp,
        {
            let meta = old(cursor).gen_receipt.1@.1;
            let slots = meta.owner.1@.chunk_value().slot_values();
            let index = meta.key.index(old(cursor).head_tok@.gen_consumed);
            &&& meta.key.slots() == key.slots == slots.len()
            &&& index < slots.len()
            &&& slot == slots[index as int]
        },
        point.loc() == slot.link_location(),
        load.order == Ordering::Acquire,
        load_acquire(point, before, after, S::link_vacancy(), load.timestamp, load.message_view),
        after.contains(before),
    ensures
        *final(cursor) == (ConsumerCursor { vacancy: final(cursor).vacancy, ..*old(cursor) }),
        final(cursor).vacancy matches Some(read) && {
            &&& read.observed(key)
            &&& read.position() == old(cursor).head_tok@.gen_consumed
            &&& read.generation() == old(cursor).head_tok@.gen_stamp
            &&& read.observed_from() == before
            &&& read.observed_at() == after
        },
{
    cursor.vacancy = Some(MpVacancy {
        head: cursor.head_tok,
        position: cursor.head_tok@.gen_consumed,
        generation_receipt: cursor.gen_receipt,
        slot, point, load, before, after,
        phantom: core::marker::PhantomData,
    });
}

/// Metadata carried alongside a stationary bounded-MP loaned front slot.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct BmpLoanMeta<T, S: SlotStorage<T>> {
    pub ghost position: int,
    pub ghost index: usize,
    pub ghost point: AtomicPointsTo<S::MarkerWord>,
    pub ghost msg: FrontMessage<S::MarkerWord>,
    pub ghost occ: Occurrence<T>,
    pub tracked loan_snap: WindowSnap<T>,
}

/// Open invariant context for a live-MP Acquire/Relaxed slot load.
///
/// Stored as a tracked struct (with `kind`: 0 = Frozen, 1 = Active, 2 = Staged) rather than an
/// enum so Verus neither generates external `arrow_*` getters nor emits enum-move assumptions.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct MpObsCtx<T, S: SlotStorage<T>> {
    pub ghost kind: u8,
    pub tracked state: LiveState<T, S>,
    pub tracked entry: Option<GenEntry<T, S>>,
    pub tracked life: Option<LiveSlots<T, S>>,
    pub tracked sn_parts: Option<StagedNextParts<T, S>>,
    pub ghost prior_state: LiveState<T, S>,
    pub ghost before_life: Option<LiveSlots<T, S>>,
    pub ghost g: nat,
    pub ghost slot_idx: usize,
}

/// Open invariant context for a live-MP Relaxed clear or Release republish store.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct MpWriteCtx<T, S: SlotStorage<T>> {
    pub tracked state: LiveState<T, S>,
    pub tracked entry: GenEntry<T, S>,
    pub tracked life: LiveSlots<T, S>,
    pub ghost prior_state: LiveState<T, S>,
    pub ghost before_life: LiveSlots<T, S>,
    pub ghost g: nat,
    pub ghost slot_idx: usize,
}

/// Open invariant context for a stationary bounded-MP Acquire slot load.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct BmpObsCtx<T, S: SlotStorage<T>> {
    pub tracked life: MpLife<T, S>,
    pub ghost before_parts: MpLifeParts<T, S>,
    pub tracked rest: ConsumerRest<T, S>,
    pub ghost slot_idx: usize,
}

/// Open invariant context for a stationary bounded-MP Relaxed clear store.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct BmpWriteCtx<T, S: SlotStorage<T>> {
    pub tracked life: MpLife<T, S>,
    pub ghost before: MpLife<T, S>,
    pub ghost before_parts: MpLifeParts<T, S>,
    pub tracked rest: ConsumerRest<T, S>,
    pub ghost slot_idx: usize,
}

/// Live-MP cursor readiness allowing either `Hold::Free` (`held.is_none()`) or `Hold::Loaned`
/// (`held.is_some()`), with `share` borrowed out of `cursor.share`.
pub(in crate::queues) open spec fn mp_cursor_borrowed_any<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    cursor: ConsumerCursor<T, S>,
    share: ConsumerShare<T, S>,
    held: Option<UnifiedMpHeld<T, S, Chunk<T, S>>>,
    view: ThreadView,
) -> bool {
    let c = cursor.head_tok@;
    let g = cursor.gen_receipt.1@.0;
    let meta = cursor.gen_receipt.1@.1;
    &&& key.observer.is_none()
    &&& cursor.head_tok.id() == key.consumer_id
    &&& observations::gen_issued(cursor.gen_receipt, key.gen_log)
    &&& g == c.gen_stamp
    &&& c.head_pos <= 2 * c.gen_consumed
    &&& cursor.share.is_none()
    &&& share.valid(meta.share_id, remaining(key.slots))
    &&& share.resource() == meta.owner
    &&& meta.owner.1@.binds(meta.pointer)
    &&& meta.owner.1@.chunk_value().slot_values().len() == key.slots
    &&& meta.key.slots() == key.slots
    &&& (key.words.bounded() ==> cursor.head_chunk.is_none() && cursor.entry.is_none() && cursor.give.is_none())
    &&& (!key.words.bounded() ==> {
        &&& cursor.head_chunk matches Some(hc) && *hc.value() == meta.pointer
        &&& cursor.entry matches Some(er) && mp_entry_right_valid(er, meta, key.words.head(), view)
        &&& cursor.give matches Some(gv)
            && key.ring matches Some(r)
            && gv.id() == r.constant().tail_owner
            && !gv@.pending
            && view.contains(gv@.view)
    })
    &&& cursor.reader.id() == meta.key.reader
    &&& cursor.reader@.consumed == c.gen_consumed
    &&& match held {
        None => cursor.reader@.hold == Hold::Free && !c.word_loaned && c.word_loan_hist.is_none(),
        Some(h) => {
            &&& cursor.reader@.hold == Hold::Loaned
            &&& c.word_loaned == h.word_loan.is_some()
            &&& match h.word_loan {
                None => c.word_loan_hist.is_none(),
                Some(wpt) => c.word_loan_hist == Some((S::spsc_claim_history())(wpt)),
            }
        }
    }
    &&& view.contains(cursor.reader@.floor)
    &&& view.contains(key.base)
    &&& view.contains(c.head_view)
    &&& view.contains(c.gen_cover_view)
    &&& view.contains(meta.owner.1@.initialized_at())
    &&& forall |i: usize| i < key.slots
        && #[trigger] c.gen_vacated.contains_key(i)
        ==> view.contains(c.gen_vacated[i].seen)
}

/// Monotonicity of `mp_cursor_borrowed_any` under view extension.
pub(in crate::queues) proof fn mp_cursor_borrowed_any_later<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    cursor: ConsumerCursor<T, S>,
    share: ConsumerShare<T, S>,
    held: Option<UnifiedMpHeld<T, S, Chunk<T, S>>>,
    earlier: ThreadView,
    later: ThreadView,
)
    requires
        mp_cursor_borrowed_any(key, cursor, share, held, earlier),
        later.contains(earlier),
    ensures
        mp_cursor_borrowed_any(key, cursor, share, held, later),
{
    let meta = cursor.gen_receipt.1@.1;
    let c = cursor.head_tok@;
    if !key.words.bounded() {
        mp_entry_right_monotonic(cursor.entry.unwrap(), meta, key.words.head(), earlier, later);
        ThreadView::contains_trans(later, earlier, cursor.give.unwrap()@.view);
    }
    ThreadView::contains_trans(later, earlier, cursor.reader@.floor);
    ThreadView::contains_trans(later, earlier, key.base);
    ThreadView::contains_trans(later, earlier, c.head_view);
    ThreadView::contains_trans(later, earlier, c.gen_cover_view);
    ThreadView::contains_trans(later, earlier, meta.owner.1@.initialized_at());
    assert forall |i: usize| i < key.slots && #[trigger] c.gen_vacated.contains_key(i) implies
        later.contains(c.gen_vacated[i].seen) by {
        ThreadView::contains_trans(later, earlier, c.gen_vacated[i].seen);
    };
}

/// Validity of a held live-MP front slot with respect to `key`, `slot`, `slots`, `cursor`, and `view`.
pub(in crate::queues) open spec fn mp_held_entry_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    slot: &S,
    slots: Seq<S>,
    cursor: ConsumerCursor<T, S>,
    held: UnifiedMpHeld<T, S, Chunk<T, S>>,
    view: ThreadView,
    need_loan: bool,
) -> bool {
    let meta = cursor.gen_receipt.1@.1;
    let h = held.meta;
    &&& key.observer.is_none()
    &&& cursor.head_tok.id() == key.consumer_id
    &&& cursor.head_tok@.head_pos <= 2 * cursor.head_tok@.gen_consumed
    &&& observations::gen_issued(cursor.gen_receipt, key.gen_log)
    &&& cursor.gen_receipt.1@.0 == cursor.head_tok@.gen_stamp
    &&& meta.owner.1@.chunk_value().slot_values() == slots
    &&& slots.len() == key.slots
    &&& meta.key.slots() == key.slots
    &&& cursor.reader.id() == meta.key.reader
    &&& cursor.reader@.consumed == cursor.head_tok@.gen_consumed
    &&& cursor.reader@.hold == Hold::Loaned
    &&& cursor.reader@.lent == Some((h.rec, h.share_guard))
    &&& cursor.head_tok@.word_loaned == need_loan
    &&& match held.word_loan {
        None => !need_loan && cursor.head_tok@.word_loan_hist.is_none(),
        Some(wpt) => need_loan && wpt == h.point
            && cursor.head_tok@.word_loan_hist == Some((S::spsc_claim_history())(wpt)),
    }
    &&& h.gen_stamp == cursor.head_tok@.gen_stamp
    &&& h.pos == cursor.head_tok@.gen_consumed
    &&& h.index == meta.key.index(h.pos)
    &&& h.index < slots.len()
    &&& *slot == slots[h.index as int]
    &&& (S::spsc_records(slots))(h.index, Some(h.rec), h.point, h.msg)
    &&& S::item(h.rec) == h.item
    &&& S::front_readable_from_record(slot, held.readable, h.rec)
    &&& S::front_readable_matches_record(slot, held.readable, h.point, h.msg, h.item)
    &&& (!S::spsc_needs_word_loan() || need_loan ==> S::front_readable_valid(slot, held.readable, held.word_loan, view))
    &&& sees_latest(h.point, h.seen, h.msg.stamp)
    &&& h.seen.contains(h.msg.message)
    &&& h.point.covers_writes(h.msg.stamp, h.seen)
    &&& h.seen.contains(cursor.reader@.floor)
    &&& view.contains(h.seen)
    &&& view.contains(cursor.reader@.floor)
    &&& lends(meta.owner, meta.share_id, h.index, h.share_guard, h.msg.message)
    &&& observations::pub_issued(h.receipt, key.pub_log)
    &&& h.receipt.1@.0 == h.pos
    &&& h.receipt.1@.1 == h.gen_stamp
    &&& h.receipt.1@.3 == h.item
    &&& h.seen.contains(h.receipt.1@.4)
    &&& view.contains(h.receipt.1@.4)
}

/// Monotonicity of `mp_held_entry_valid` under view extension.
pub(in crate::queues) proof fn mp_held_entry_valid_later<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    slot: &S,
    slots: Seq<S>,
    cursor: ConsumerCursor<T, S>,
    held: UnifiedMpHeld<T, S, Chunk<T, S>>,
    earlier: ThreadView,
    later: ThreadView,
    need_loan: bool,
)
    requires
        mp_held_entry_valid(key, slot, slots, cursor, held, earlier, need_loan),
        later.contains(earlier),
    ensures
        mp_held_entry_valid(key, slot, slots, cursor, held, later, need_loan),
{
    ThreadView::contains_trans(later, earlier, held.meta.seen);
    ThreadView::contains_trans(later, earlier, held.meta.receipt.1@.4);
    ThreadView::contains_trans(later, earlier, cursor.reader@.floor);
    if !S::spsc_needs_word_loan() || need_loan {
        S::front_readable_valid_later(slot, held.readable, held.word_loan, earlier, later);
    }
}

/// Validity of a taken live-MP front slot during `sc_transfer`.
pub(in crate::queues) open spec fn mp_taken_entry_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    slot: &S,
    slots: Seq<S>,
    cursor: ConsumerCursor<T, S>,
    taken: UnifiedMpTaken<T, S, Chunk<T, S>>,
    value: T,
    view: ThreadView,
) -> bool {
    let meta = cursor.gen_receipt.1@.1;
    let tk = taken.meta;
    &&& key.observer.is_none()
    &&& cursor.head_tok.id() == key.consumer_id
    &&& cursor.head_tok@.head_pos <= 2 * cursor.head_tok@.gen_consumed
    &&& !cursor.head_tok@.word_loaned
    &&& cursor.head_tok@.word_loan_hist.is_none()
    &&& observations::gen_issued(cursor.gen_receipt, key.gen_log)
    &&& cursor.gen_receipt.1@.0 == cursor.head_tok@.gen_stamp
    &&& meta.owner.1@.chunk_value().slot_values() == slots
    &&& slots.len() == key.slots
    &&& meta.key.slots() == key.slots
    &&& cursor.reader.id() == meta.key.reader
    &&& cursor.reader@.consumed == cursor.head_tok@.gen_consumed
    &&& cursor.reader@.hold == Hold::Taken
    &&& cursor.reader@.taken == Some((taken.vacancy, tk.share_guard))
    &&& tk.gen_stamp == cursor.head_tok@.gen_stamp
    &&& tk.pos == cursor.head_tok@.gen_consumed
    &&& tk.index == meta.key.index(tk.pos)
    &&& tk.index < slots.len()
    &&& *slot == slots[tk.index as int]
    &&& tk.item == value
    &&& (S::spsc_vacant(slots))(tk.index, taken.vacancy, tk.seen)
    &&& lends(meta.owner, meta.share_id, tk.index, tk.share_guard, tk.seen)
    &&& tk.seen.contains(cursor.reader@.floor)
    &&& view.contains(tk.seen)
    &&& view.contains(cursor.reader@.floor)
    &&& observations::pub_issued(tk.receipt, key.pub_log)
    &&& tk.receipt.1@.0 == tk.pos
    &&& tk.receipt.1@.1 == tk.gen_stamp
    &&& tk.receipt.1@.3 == tk.item
    &&& tk.seen.contains(tk.receipt.1@.4)
}

proof fn frozen_gen_facts<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    state: LiveState<T, S>,
    g: nat,
)
    requires
        live_inv(key, state),
        state.generations.contains_key(g),
        state.consumer_auth@.gen_stamp <= g,
        GenEntry::from_parts(state.generations[g]).life matches Some(lp)
            && Life::from_parts(lp).frozen.is_some(),
    ensures
        !key.words.bounded(),
        ({
            let e = GenEntry::from_parts(state.generations[g]);
            let life = Life::from_parts(e.life.unwrap());
            let fr = life.frozen.unwrap();
            let link_slot = e.fixed@.key.index(fr);
            &&& e.link_point@.is_some()
            &&& e.link_word matches Some(lw)
                && lw.loc() == e.fixed@.key.cells[link_slot as int]
        }),
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    let ghost tip = state.tails@.tip();
    let ghost active_g = state.ledger@.generation_at(tip);
    assert(gen_entry_valid(key, state, g));
    let ghost e = GenEntry::from_parts(state.generations[g]);
    let ghost life = Life::from_parts(e.life.unwrap());
    let ghost fr = life.frozen.unwrap();
    let ghost link_slot = e.fixed@.key.index(fr);
    if key.words.bounded() {
        assert(active_g == key.first_gen);
        assert(g <= key.first_gen);
        if g < key.first_gen {
            assert(state.generations.contains_key(key.first_gen));
            let ghost eg_first = GenEntry::from_parts(state.generations[key.first_gen]);
            assert(gen_entry_valid(key, state, key.first_gen));
            assert(eg_first.fixed@.key.first == 0);
            reveal(crate::queues::sp_access::verus::multi_producer::live::gen_intervals_valid);
            assert(crate::queues::sp_access::verus::multi_producer::live::gen_intervals_valid(state.generations));
            assert(0 <= e.fixed@.key.first);
            assert(e.fixed@.key.first < eg_first.fixed@.key.first);
            assert(false);
        }
        assert(g == active_g);
        if state.tail.hist().value(tip) & RESIZING != 0 {
            assert(!key.words.bounded());
        } else {
            assert(Life::from_parts(GenEntry::from_parts(state.generations[active_g]).life.unwrap()).frozen.is_none());
        }
        assert(false);
    }
    if g < active_g {
        assert(e.link_handoff.is_some());
        assert(e.link_point@.is_some());
        assert(e.link_word.is_some());
        assert(e.link_word.unwrap().loc() == e.fixed@.key.cells[link_slot as int]);
    } else {
        assert(g == active_g);
        if state.tail.hist().value(tip) & RESIZING == 0 {
            assert(life.frozen.is_none());
            assert(false);
        }
        assert(e.link_point@.is_some());
        assert(e.link_word.is_some());
        if e.link_handoff.is_some() {
            assert(e.link_word.unwrap().loc() == e.fixed@.key.cells[link_slot as int]);
        } else {
            assert(e.link_word == e.link_point@);
            let ghost full = life.with_link_word(e.link_point@);
            assert(full.valid());
            full.key.index_is_mod(fr);
            full.slot_words(link_slot);
            assert(full.points[link_slot] == e.link_point@.unwrap());
            assert(e.link_word.unwrap().loc() == e.fixed@.key.cells[link_slot as int]);
        }
    }
}

impl<T, S: SlotStorage<T>> UnifiedConsumerWindow<T, S> for Chunk<T, S> {
    type MpKey = Option<LiveKey<T, S>>;
    type MpState = LiveStateParts<T, S>;
    type MpPred = LiveMpOpt;
    type MpCursor = ConsumerCursor<T, S>;
    type MpShare = ConsumerShare<T, S>;
    type MpHeldMeta = MpHeldMeta<T, S>;
    type MpTakenMeta = MpTakenMeta<T, S>;
    type MpLinkRet = MpCrossLinkRetirement<T, S>;
    type MpConsumeReceipt = PubReceipt<T>;
    type MpObsCtx = MpObsCtx<T, S>;
    type MpWriteCtx = MpWriteCtx<T, S>;

    type BmpKey = Option<BoundedMpKey<T, S>>;
    type BmpState = Option<BoundedMpState<T, S>>;
    type BmpPred = BoundedMpOptPred;
    type BmpAccess = BoundedMpAccess<T, S>;
    type BmpLoanMeta = BmpLoanMeta<T, S>;
    type BmpObsCtx = BmpObsCtx<T, S>;
    type BmpWriteCtx = BmpWriteCtx<T, S>;

    open spec fn mp_key_active(mp_key: Self::MpKey) -> bool {
        mp_key.is_some()
    }

    open spec fn bmp_key_active(bmp_key: Self::BmpKey, acc: &Self::BmpAccess) -> bool {
        bmp_key == Some(acc.key())
    }

    open spec fn mp_observe_ready(
        mp_key: Self::MpKey,
        slot: &S,
        slots: Seq<S>,
        cursor: Self::MpCursor,
        share: Self::MpShare,
        held: Option<UnifiedMpHeld<T, S, Self>>,
        view: ThreadView,
    ) -> bool {
        mp_key matches Some(key) && {
            let meta = cursor.gen_receipt.1@.1;
            let idx = meta.key.index(cursor.head_tok@.gen_consumed);
            &&& mp_cursor_borrowed_any(key, cursor, share, held, view)
            &&& meta.owner.1@.chunk_value().slot_values() == slots
            &&& idx < slots.len()
            &&& *slot == slots[idx as int]
            &&& (held matches Some(h) ==> mp_held_entry_valid(key, slot, slots, cursor, h, view, false))
        }
    }

    open spec fn mp_obs_ctx_pt(ctx: Self::MpObsCtx) -> AtomicPointsTo<S::MarkerWord> {
        if ctx.kind == 0u8 {
            ctx.entry.unwrap().link_word.unwrap()
        } else if ctx.kind == 1u8 {
            ctx.life.unwrap().points[ctx.slot_idx]
        } else {
            Life::from_parts(StagedNext::from_parts(ctx.sn_parts.unwrap()).life).points[ctx.slot_idx]
        }
    }

    open spec fn mp_obs_ctx_valid(
        mp_key: Self::MpKey,
        ctx: Self::MpObsCtx,
        slot: &S,
        slots: Seq<S>,
        cursor: Self::MpCursor,
        _share: Self::MpShare,
        held: Option<UnifiedMpHeld<T, S, Self>>,
        before: ThreadView,
    ) -> bool {
        mp_key matches Some(key) && {
            let g_cur = cursor.head_tok@.gen_stamp;
            let consumed = cursor.head_tok@.gen_consumed;
            let meta = cursor.gen_receipt.1@.1;
            let idx = meta.key.index(consumed);
            &&& key.observer.is_none()
            &&& cursor.head_tok.id() == key.consumer_id
            &&& cursor.head_tok@.head_pos <= 2 * consumed
            &&& !cursor.head_tok@.word_loaned
            &&& cursor.head_tok@.word_loan_hist.is_none()
            &&& observations::gen_issued(cursor.gen_receipt, key.gen_log)
            &&& cursor.gen_receipt.1@.0 == g_cur
            &&& meta.owner.1@.chunk_value().slot_values() == slots
            &&& slots.len() == key.slots
            &&& meta.key.slots() == key.slots
            &&& idx < slots.len()
            &&& *slot == slots[idx as int]
            &&& cursor.reader.id() == meta.key.reader
            &&& cursor.reader@.consumed == consumed
            &&& before.contains(cursor.reader@.floor)
            &&& match held {
                None => cursor.reader@.hold == Hold::Free,
                Some(h) => mp_held_entry_valid(key, slot, slots, cursor, h, before, false),
            }
            &&& if ctx.kind == 0u8 {
                let state = ctx.state;
                let prior_state = ctx.prior_state;
                let g = ctx.g;
                let slot_idx = ctx.slot_idx;
                &&& held.is_none()
                &&& ctx.entry matches Some(entry)
                &&& ctx.life.is_none()
                &&& ctx.sn_parts.is_none()
                &&& g == g_cur
                &&& slot_idx == idx
                &&& live_inv(key, prior_state)
                &&& prior_state.consumer_auth@ == cursor.head_tok@
                &&& prior_state.generations.contains_key(g)
                &&& gen_entry_valid(key, prior_state, g)
                &&& state == (LiveState { generations: prior_state.generations.remove(g), ..prior_state })
                &&& entry == GenEntry::from_parts(prior_state.generations[g])
                &&& entry.fixed@ == meta
                &&& entry.life matches Some(lp) && {
                    let lf = Life::from_parts(lp);
                    &&& lf.frozen == Some(consumed)
                    &&& lf.loaned_word.is_none()
                    &&& lf.valid_with_link(entry.link_point@)
                    &&& lf.reader@ == cursor.reader@
                }
                &&& entry.link_word matches Some(lw) && lw.loc() == slot.link_location()
                &&& (cursor.visible_front(key, before) ==> {
                    &&& entry.link_handoff matches Some(parts)
                    &&& entry.link_word.unwrap().get_timestamp(before) matches Some(f)
                        && FrozenLinkHandoff::from_parts(parts).publication@.receipt().timestamp <= f
                })
                &&& !key.words.bounded()
            } else if ctx.kind == 1u8 {
                let state = ctx.state;
                let prior_state = ctx.prior_state;
                let g = ctx.g;
                let slot_idx = ctx.slot_idx;
                let prior_e = GenEntry::from_parts(prior_state.generations[g]);
                &&& ctx.entry matches Some(entry)
                &&& ctx.life matches Some(life)
                &&& ctx.before_life matches Some(before_life)
                &&& ctx.sn_parts.is_none()
                &&& g == g_cur
                &&& slot_idx == idx
                &&& live_inv(key, prior_state)
                &&& prior_state.consumer_auth@ == cursor.head_tok@
                &&& prior_state.generations.contains_key(g)
                &&& gen_entry_valid(key, prior_state, g)
                &&& state == (LiveState { generations: prior_state.generations.remove(g), ..prior_state })
                &&& entry == (GenEntry { life: None, ..prior_e })
                &&& entry.retired.is_none()
                &&& prior_e.life matches Some(lp) && before_life == Life::from_parts(lp)
                &&& life == before_life
                &&& entry.fixed@ == meta
                &&& entry.instance == meta.instance
                &&& life.instance == meta.instance
                &&& life.key == guarded_key(meta.key, meta.owner, meta.share_id)
                &&& life.valid_with_link(entry.link_point@)
                &&& life.loaned_word.is_none()
                &&& life.frozen != Some(consumed)
                &&& (entry.link_point@.is_some() ==> consumed < life.frozen.unwrap())
                &&& life.reader@ == cursor.reader@
                &&& life.consumed == consumed
                &&& life.points.contains_key(slot_idx)
                &&& life.points[slot_idx].loc() == slot.link_location()
                &&& (held.is_none() && cursor.visible_front(key, before) ==> {
                    &&& life.messages[slot_idx] matches Some(msg)
                    &&& S::is_payload_word(msg.word)
                    &&& life.points[slot_idx].get_timestamp(before) matches Some(f) && msg.stamp <= f
                })
                &&& S::accepts(meta.key, slots)
                &&& (held matches Some(h) ==> {
                    let pt = life.points[slot_idx];
                    &&& sees_latest(pt, before, h.meta.msg.stamp)
                    &&& pt.hist().get(h.meta.msg.stamp) == Some((h.meta.msg.word, h.meta.msg.message))
                })
            } else {
                let state = ctx.state;
                let prior_state = ctx.prior_state;
                let g = ctx.g;
                let slot_idx = ctx.slot_idx;
                &&& ctx.kind == 2u8
                &&& ctx.entry.is_none()
                &&& ctx.life.is_none()
                &&& !cursor.visible_front(key, before)
                &&& ctx.sn_parts matches Some(sn_parts) && {
                    let sn = StagedNext::from_parts(sn_parts);
                    let life = Life::from_parts(sn.life);
                    &&& held.is_none()
                    &&& g == g_cur
                    &&& slot_idx == idx
                    &&& live_inv(key, prior_state)
                    &&& prior_state.consumer_auth@ == cursor.head_tok@
                    &&& !prior_state.generations.contains_key(g)
                    &&& prior_state.staged_next == Some(sn_parts)
                    &&& state == (LiveState { staged_next: None, ..prior_state })
                    &&& sn.generation == g
                    &&& sn.fixed@ == meta
                    &&& life.valid()
                    &&& life.loaned_word.is_none()
                    &&& life.key.empty == S::link_vacancy()
                    &&& life.consumed == consumed
                    &&& life.consumed == life.end
                    &&& life.reader@ == cursor.reader@
                    &&& life.points.contains_key(slot_idx)
                    &&& life.points[slot_idx].loc() == slot.link_location()
                }
            }
        }
    }

    open spec fn mp_observe_done(
        mp_key: Self::MpKey,
        slot: &S,
        slots: Seq<S>,
        old_cursor: Self::MpCursor,
        new_cursor: Self::MpCursor,
        share: Self::MpShare,
        old_held: Option<UnifiedMpHeld<T, S, Self>>,
        before: ThreadView,
        after: ThreadView,
        for_peek: bool,
        state: u8,
        out_held: Option<UnifiedMpHeld<T, S, Self>>,
        out_link: Option<Self::MpLinkRet>,
    ) -> bool {
        mp_key matches Some(key) && {
            &&& after.contains(before)
            &&& (state == FULL || state == LINK || state == EMPTY)
            &&& if state == FULL {
                &&& out_link.is_none()
                &&& out_held matches Some(h)
                &&& mp_held_entry_valid(key, slot, slots, new_cursor, h, after, for_peek)
                &&& mp_cursor_borrowed_any(key, new_cursor, share, Some(h), after)
                &&& new_cursor.head_tok@ == (ConsumerHeadState {
                    word_loaned: for_peek,
                    word_loan_hist: match h.word_loan {
                        None => None,
                        Some(wpt) => Some((S::spsc_claim_history())(wpt)),
                    },
                    ..old_cursor.head_tok@
                })
                &&& new_cursor.gen_receipt == old_cursor.gen_receipt
                &&& new_cursor.share == old_cursor.share
                &&& new_cursor.entry == old_cursor.entry
                &&& new_cursor.give == old_cursor.give
                &&& new_cursor.head_chunk == old_cursor.head_chunk
                &&& (old_held matches Some(oh) ==> h.meta.item == oh.meta.item && h.meta.receipt == oh.meta.receipt)
            } else if state == LINK {
                &&& !key.words.bounded()
                &&& old_held.is_none()
                &&& out_held.is_none()
                &&& out_link matches Some(ret)
                &&& old_cursor.head_tok@.gen_stamp < new_cursor.head_tok@.gen_stamp
                &&& new_cursor.expected == old_cursor.expected
                &&& new_cursor.head_tok.id() == key.consumer_id
                &&& new_cursor.head_tok@.head_tip == old_cursor.head_tok@.head_tip
                &&& new_cursor.head_tok@.head_pos == old_cursor.head_tok@.head_pos
                &&& new_cursor.head_tok@.head_view == old_cursor.head_tok@.head_view
                &&& new_cursor.head_tok@.gen_consumed == old_cursor.head_tok@.gen_consumed
                &&& !new_cursor.head_tok@.word_loaned
                &&& new_cursor.head_tok@.word_loan_hist.is_none()
                &&& new_cursor.head_chunk == old_cursor.head_chunk
                &&& new_cursor.give == old_cursor.give
                &&& observations::gen_issued(new_cursor.gen_receipt, key.gen_log)
                &&& new_cursor.gen_receipt.1@.0 == new_cursor.head_tok@.gen_stamp
                &&& new_cursor.gen_receipt.1@.1.key.first == old_cursor.head_tok@.gen_consumed
                &&& new_cursor.gen_receipt.1@.1.owner.0 == Some(new_cursor.gen_receipt.1@.1.owner.1@)
                &&& new_cursor.gen_receipt.1@.1.owner.1@.binds(new_cursor.gen_receipt.1@.1.pointer)
                &&& new_cursor.gen_receipt.1@.1.owner.1@.chunk_value().slot_values().len() == key.slots
                &&& new_cursor.gen_receipt.1@.1.key.slots() == key.slots
                &&& new_cursor.share matches Some(sh)
                    && sh.valid(new_cursor.gen_receipt.1@.1.share_id, remaining(key.slots))
                    && sh.resource() == new_cursor.gen_receipt.1@.1.owner
                &&& new_cursor.entry matches Some(er)
                    && mp_entry_right_valid(er, new_cursor.gen_receipt.1@.1, key.words.head(), after)
                &&& new_cursor.reader.id() == new_cursor.gen_receipt.1@.1.key.reader
                &&& new_cursor.reader@.consumed == new_cursor.head_tok@.gen_consumed
                &&& new_cursor.reader@.hold == Hold::Free
                &&& after.contains(new_cursor.reader@.floor)
                &&& after.contains(new_cursor.head_tok@.gen_cover_view)
                &&& after.contains(new_cursor.gen_receipt.1@.1.owner.1@.initialized_at())
                &&& forall |i: usize| i < key.slots
                    && #[trigger] new_cursor.head_tok@.gen_vacated.contains_key(i)
                    ==> after.contains(new_cursor.head_tok@.gen_vacated[i].seen)
                &&& ret.valid_for(key, old_cursor.gen_receipt.1@.1, new_cursor.gen_receipt.1@.1, after)
            } else {
                &&& old_held.is_none()
                &&& out_held.is_none()
                &&& out_link.is_none()
                &&& new_cursor == (ConsumerCursor { vacancy: new_cursor.vacancy, ..old_cursor })
                &&& new_cursor.vacancy matches Some(read)
                &&& read.observed(key)
                &&& read.position() == old_cursor.head_tok@.gen_consumed
                &&& read.generation() == old_cursor.head_tok@.gen_stamp
                &&& read.observed_from() == before
                &&& read.observed_at() == after
                &&& !old_cursor.visible_front(key, before)
                &&& mp_cursor_borrowed_any(key, new_cursor, share, None, after)
            }
        }
    }

    open spec fn mp_held_valid(
        mp_key: Self::MpKey,
        slot: &S,
        slots: Seq<S>,
        cursor: Self::MpCursor,
        held: UnifiedMpHeld<T, S, Self>,
        view: ThreadView,
        need_loan: bool,
    ) -> bool {
        mp_key matches Some(key)
            && mp_held_entry_valid(key, slot, slots, cursor, held, view, need_loan)
    }

    open spec fn mp_held_index(meta: Self::MpHeldMeta) -> usize { meta.index }
    open spec fn mp_held_point(meta: Self::MpHeldMeta) -> AtomicPointsTo<S::MarkerWord> { meta.point }
    open spec fn mp_held_msg(meta: Self::MpHeldMeta) -> FrontMessage<S::MarkerWord> { meta.msg }
    open spec fn mp_held_seen(meta: Self::MpHeldMeta) -> ThreadView { meta.seen }
    open spec fn mp_held_item(meta: Self::MpHeldMeta) -> T { meta.item }

    open spec fn mp_write_ctx_valid(
        mp_key: Self::MpKey,
        ctx: Self::MpWriteCtx,
        point: AtomicPointsTo<S::MarkerWord>,
        slots: Seq<S>,
        cursor: Self::MpCursor,
        for_republish: bool,
    ) -> bool {
        mp_key matches Some(key) && {
            let g_cur = cursor.head_tok@.gen_stamp;
            let consumed = cursor.head_tok@.gen_consumed;
            let meta = cursor.gen_receipt.1@.1;
            let idx = meta.key.index(consumed);
            let prior_e = GenEntry::from_parts(ctx.prior_state.generations[ctx.g]);
            &&& key.observer.is_none()
            &&& ctx.g == g_cur
            &&& ctx.slot_idx == idx
            &&& cursor.head_tok.id() == key.consumer_id
            &&& cursor.head_tok@.head_pos <= 2 * consumed
            &&& !cursor.head_tok@.word_loaned
            &&& cursor.head_tok@.word_loan_hist.is_none()
            &&& observations::gen_issued(cursor.gen_receipt, key.gen_log)
            &&& cursor.gen_receipt.1@.0 == g_cur
            &&& meta.owner.1@.chunk_value().slot_values() == slots
            &&& slots.len() == key.slots
            &&& meta.key.slots() == key.slots
            &&& idx < slots.len()
            &&& live_inv(key, ctx.prior_state)
            &&& ctx.prior_state.consumer_auth@ == cursor.head_tok@
            &&& ctx.prior_state.generations.contains_key(ctx.g)
            &&& gen_entry_valid(key, ctx.prior_state, ctx.g)
            &&& ctx.state == (LiveState {
                generations: ctx.prior_state.generations.remove(ctx.g),
                ..ctx.prior_state
            })
            &&& ctx.entry == (GenEntry { life: None, ..prior_e })
            &&& ctx.entry.retired.is_none()
            &&& prior_e.life matches Some(lp) && ctx.before_life == Life::from_parts(lp)
            &&& ctx.entry.fixed@ == meta
            &&& ctx.entry.instance == meta.instance
            &&& ctx.before_life.instance == meta.instance
            &&& ctx.before_life.key == guarded_key(meta.key, meta.owner, meta.share_id)
            &&& ctx.before_life.valid_with_link(ctx.entry.link_point@)
            &&& ctx.before_life.loaned_word.is_none()
            &&& (ctx.entry.link_point@.is_some() ==> consumed < ctx.before_life.frozen.unwrap())
            &&& ctx.before_life.consumed == consumed
            &&& ctx.before_life.vacated == cursor.head_tok@.gen_vacated
            &&& ctx.before_life.reader@ == cursor.reader@
            &&& cursor.reader.id() == meta.key.reader
            &&& cursor.reader@.consumed == consumed
            &&& cursor.reader@.hold == (if for_republish { Hold::Taken } else { Hold::Loaned })
            &&& ctx.life.without_word(ctx.before_life, idx)
            &&& point == ctx.before_life.with_link_word(ctx.entry.link_point@).points[idx]
            &&& S::accepts(meta.key, slots)
        }
    }

    open spec fn mp_take_poll_done(
        mp_key: Self::MpKey,
        old_cursor: Self::MpCursor,
        new_cursor: Self::MpCursor,
        meta: Self::MpHeldMeta,
        before: ThreadView,
        after: ThreadView,
        item: T,
        receipt: Self::MpConsumeReceipt,
    ) -> bool {
        mp_key matches Some(key) && {
            &&& after.contains(before)
            &&& item == meta.item
            &&& receipt == meta.receipt
            &&& after.contains(receipt.1@.4)
            &&& observations::pub_issued(receipt, key.pub_log)
            &&& receipt.1@.0 == old_cursor.head_tok@.gen_consumed
            &&& receipt.1@.1 == old_cursor.head_tok@.gen_stamp
            &&& receipt.1@.3 == item
            &&& new_cursor.head_tok.id() == key.consumer_id
            &&& new_cursor.head_tok@.head_tip == old_cursor.head_tok@.head_tip
            &&& new_cursor.head_tok@.head_pos == old_cursor.head_tok@.head_pos
            &&& new_cursor.head_tok@.head_view == old_cursor.head_tok@.head_view
            &&& new_cursor.head_tok@.gen_stamp == old_cursor.head_tok@.gen_stamp
            &&& new_cursor.head_tok@.gen_consumed == old_cursor.head_tok@.gen_consumed + 1
            &&& new_cursor.head_tok@.gen_cover_view == after
            &&& !new_cursor.head_tok@.word_loaned
            &&& new_cursor.head_tok@.word_loan_hist.is_none()
            &&& new_cursor.gen_receipt == old_cursor.gen_receipt
            &&& new_cursor.share == old_cursor.share
            &&& new_cursor.entry == old_cursor.entry
            &&& new_cursor.give == old_cursor.give
            &&& new_cursor.head_chunk == old_cursor.head_chunk
            &&& new_cursor.reader.id() == old_cursor.reader.id()
            &&& new_cursor.reader@.consumed == old_cursor.head_tok@.gen_consumed + 1
            &&& new_cursor.reader@.hold == Hold::Free
            &&& new_cursor.reader@.floor == after
            &&& forall |i: usize| i < key.slots
                && #[trigger] new_cursor.head_tok@.gen_vacated.contains_key(i)
                ==> (after.contains(new_cursor.head_tok@.gen_vacated[i].seen)
                    || (old_cursor.head_tok@.gen_vacated.contains_key(i)
                        && new_cursor.head_tok@.gen_vacated[i] == old_cursor.head_tok@.gen_vacated[i]))
        }
    }

    open spec fn mp_take_transfer_done(
        mp_key: Self::MpKey,
        slots: Seq<S>,
        old_cursor: Self::MpCursor,
        new_cursor: Self::MpCursor,
        meta: Self::MpHeldMeta,
        before: ThreadView,
        after: ThreadView,
        item: T,
        taken: UnifiedMpTaken<T, S, Self>,
    ) -> bool {
        mp_key matches Some(key) && {
            &&& after.contains(before)
            &&& item == meta.item
            &&& new_cursor.head_tok == old_cursor.head_tok
            &&& new_cursor.gen_receipt == old_cursor.gen_receipt
            &&& new_cursor.share == old_cursor.share
            &&& new_cursor.entry == old_cursor.entry
            &&& new_cursor.give == old_cursor.give
            &&& new_cursor.head_chunk == old_cursor.head_chunk
            &&& new_cursor.reader.id() == old_cursor.reader.id()
            &&& new_cursor.reader@.consumed == old_cursor.head_tok@.gen_consumed
            &&& new_cursor.reader@.hold == Hold::Taken
            &&& new_cursor.reader@.floor == after
            &&& taken.meta.receipt == meta.receipt
            &&& taken.meta.index < slots.len()
            &&& mp_taken_entry_valid(key, &slots[taken.meta.index as int], slots, new_cursor, taken, item, after)
        }
    }

    open spec fn mp_republish_ready(
        mp_key: Self::MpKey,
        slot: &S,
        slots: Seq<S>,
        cursor: Self::MpCursor,
        taken: UnifiedMpTaken<T, S, Self>,
        value: T,
        view: ThreadView,
    ) -> bool {
        mp_key matches Some(key)
            && mp_taken_entry_valid(key, slot, slots, cursor, taken, value, view)
    }

    open spec fn mp_republish_done(
        mp_key: Self::MpKey,
        old_cursor: Self::MpCursor,
        new_cursor: Self::MpCursor,
        before: ThreadView,
        after: ThreadView,
    ) -> bool {
        mp_key matches Some(key) && {
            &&& after.contains(before)
            &&& new_cursor.head_tok == old_cursor.head_tok
            &&& new_cursor.gen_receipt == old_cursor.gen_receipt
            &&& new_cursor.share == old_cursor.share
            &&& new_cursor.entry == old_cursor.entry
            &&& new_cursor.give == old_cursor.give
            &&& new_cursor.head_chunk == old_cursor.head_chunk
            &&& new_cursor.reader.id() == old_cursor.reader.id()
            &&& new_cursor.reader@.consumed == old_cursor.head_tok@.gen_consumed
            &&& new_cursor.reader@.hold == Hold::Free
            &&& new_cursor.reader@.floor == after
        }
    }

    open spec fn mp_taken_index(meta: Self::MpTakenMeta) -> usize { meta.index }
    open spec fn mp_taken_seen(meta: Self::MpTakenMeta) -> ThreadView { meta.seen }

    open spec fn bmp_observe_ready(
        bmp_key: Self::BmpKey,
        acc: &Self::BmpAccess,
        slot: &S,
        slots: Seq<S>,
        reader: PhysicalReader,
        view: ThreadView,
    ) -> bool {
        &&& bmp_key == Some(acc.key())
        &&& acc.slots() == slots
        &&& reader.id() == acc.consumer_id()
        &&& !reader@.parked
        &&& !reader@.loaned()
        &&& !reader@.claimed()
        &&& 0 <= reader@.ticket
        &&& view.contains(reader@.seen)
        &&& acc.key().life_key.index(reader@.ticket) < slots.len()
        &&& *slot == slots[acc.key().life_key.index(reader@.ticket) as int]
    }

    open spec fn bmp_obs_ctx_pt(ctx: Self::BmpObsCtx) -> AtomicPointsTo<S::MarkerWord> {
        ctx.life.points[ctx.slot_idx]
    }

    open spec fn bmp_obs_ctx_valid(
        bmp_key: Self::BmpKey,
        acc: &Self::BmpAccess,
        ctx: Self::BmpObsCtx,
        slot: &S,
        slots: Seq<S>,
        reader: PhysicalReader,
        before: ThreadView,
    ) -> bool {
        &&& bmp_key == Some(acc.key())
        &&& acc.slots() == slots
        &&& reader.id() == acc.consumer_id()
        &&& !reader@.parked
        &&& !reader@.loaned()
        &&& !reader@.claimed()
        &&& 0 <= reader@.ticket
        &&& before.contains(reader@.seen)
        &&& ctx.slot_idx == acc.key().life_key.index(reader@.ticket)
        &&& ctx.slot_idx < slots.len()
        &&& *slot == slots[ctx.slot_idx as int]
        &&& BoundedMpPred::inv(acc.key(), (ctx.rest.0, (ctx.rest.1.0, (ctx.before_parts, ctx.rest.1.1))))
        &&& ctx.life == Life::from_parts(ctx.before_parts)
        &&& ctx.life.valid()
        &&& ctx.life.key == acc.key().life_key
        &&& ctx.life.instance == acc.key().life_instance
        &&& ctx.life.consumed == reader@.ticket
        &&& ctx.life.points.contains_key(ctx.slot_idx)
        &&& ctx.life.points[ctx.slot_idx].loc() == slot.link_location()
    }

    open spec fn bmp_observe_done(
        bmp_key: Self::BmpKey,
        acc: &Self::BmpAccess,
        slot: &S,
        slots: Seq<S>,
        old_reader: PhysicalReader,
        new_reader: PhysicalReader,
        before: ThreadView,
        after: ThreadView,
        state: u8,
        out_held: Option<UnifiedBmpHeld<T, S, Self>>,
    ) -> bool {
        &&& bmp_key == Some(acc.key())
        &&& after.contains(before)
        &&& (state == FULL || state == EMPTY)
        &&& new_reader.id() == old_reader.id()
        &&& !new_reader@.parked
        &&& !new_reader@.claimed()
        &&& new_reader@.ticket == old_reader@.ticket
        &&& new_reader@.published == old_reader@.published
        &&& if state == FULL {
            &&& new_reader@.loaned()
            &&& new_reader@.seen == after
            &&& out_held matches Some(h)
            &&& Self::bmp_held_valid(bmp_key, acc, slot, slots, new_reader, h, after)
            &&& (!S::spsc_needs_word_loan() ==> S::front_readable_valid(slot, h.readable, None, after))
        } else {
            &&& !new_reader@.loaned()
            &&& new_reader == old_reader
            &&& out_held.is_none()
        }
    }

    open spec fn bmp_held_valid(
        bmp_key: Self::BmpKey,
        acc: &Self::BmpAccess,
        slot: &S,
        slots: Seq<S>,
        reader: PhysicalReader,
        held: UnifiedBmpHeld<T, S, Self>,
        view: ThreadView,
    ) -> bool {
        let m = held.meta;
        &&& bmp_key == Some(acc.key())
        &&& acc.slots() == slots
        &&& reader.id() == acc.consumer_id()
        &&& !reader@.parked
        &&& reader@.loaned()
        &&& !reader@.claimed()
        &&& view.contains(reader@.seen)
        &&& m.position == reader@.ticket
        &&& 0 <= m.position
        &&& m.index == acc.key().life_key.index(m.position)
        &&& m.index < slots.len()
        &&& *slot == slots[m.index as int]
        &&& reader@.loan_floor == Some((m.msg.stamp, reader@.seen))
        &&& reader@.seen.contains(m.msg.message)
        &&& S::front_readable_matches_record(slot, held.readable, m.point, m.msg, m.occ.value)
        &&& window_snap_valid(m.loan_snap, acc.key().win_log)
        &&& m.loan_snap.1@.head == m.position as nat
        &&& m.loan_snap.1@.slots.len() > 0
        &&& m.loan_snap.1@.slots[0].item == m.occ
    }

    open spec fn bmp_held_index(meta: Self::BmpLoanMeta) -> usize { meta.index }
    open spec fn bmp_held_point(meta: Self::BmpLoanMeta) -> AtomicPointsTo<S::MarkerWord> { meta.point }
    open spec fn bmp_held_msg(meta: Self::BmpLoanMeta) -> FrontMessage<S::MarkerWord> { meta.msg }
    open spec fn bmp_held_item(meta: Self::BmpLoanMeta) -> T { meta.occ.value }

    open spec fn bmp_write_ctx_valid(
        bmp_key: Self::BmpKey,
        acc: &Self::BmpAccess,
        ctx: Self::BmpWriteCtx,
        point: AtomicPointsTo<S::MarkerWord>,
        slots: Seq<S>,
        reader: PhysicalReader,
    ) -> bool {
        &&& bmp_key == Some(acc.key())
        &&& acc.slots() == slots
        &&& reader.id() == acc.consumer_id()
        &&& !reader@.parked
        &&& reader@.loaned()
        &&& !reader@.claimed()
        &&& 0 <= reader@.ticket
        &&& ctx.slot_idx == acc.key().life_key.index(reader@.ticket)
        &&& ctx.slot_idx < slots.len()
        &&& BoundedMpPred::inv(acc.key(), (ctx.rest.0, (ctx.rest.1.0, (ctx.before_parts, ctx.rest.1.1))))
        &&& ctx.before == Life::from_parts(ctx.before_parts)
        &&& ctx.before.valid()
        &&& ctx.before.loaned_word.is_none()
        &&& ctx.before.key == acc.key().life_key
        &&& ctx.before.instance == acc.key().life_instance
        &&& ctx.before.consumed == reader@.ticket
        &&& ctx.before.points.contains_key(ctx.slot_idx)
        &&& ctx.life.without_word(ctx.before, ctx.slot_idx)
        &&& point == ctx.before.points[ctx.slot_idx]
    }

    open spec fn bmp_take_poll_done(
        bmp_key: Self::BmpKey,
        acc: &Self::BmpAccess,
        old_reader: PhysicalReader,
        new_reader: PhysicalReader,
        meta: Self::BmpLoanMeta,
        before: ThreadView,
        after: ThreadView,
        item: T,
    ) -> bool {
        &&& bmp_key == Some(acc.key())
        &&& after.contains(before)
        &&& item == meta.occ.value
        &&& new_reader.id() == old_reader.id()
        &&& !new_reader@.parked
        &&& !new_reader@.claimed()
        &&& !new_reader@.loaned()
        &&& new_reader@.ticket == old_reader@.ticket + 1
        &&& new_reader@.published == old_reader@.published
        &&& new_reader@.seen == after
    }

    proof fn mp_held_facts(
        _mp_key: Self::MpKey,
        _slot: &S,
        _slots: Seq<S>,
        _cursor: Self::MpCursor,
        _held: UnifiedMpHeld<T, S, Self>,
        _view: ThreadView,
        _need_loan: bool,
    ) {}

    proof fn mp_taken_facts(
        _mp_key: Self::MpKey,
        _slot: &S,
        _slots: Seq<S>,
        _cursor: Self::MpCursor,
        _taken: UnifiedMpTaken<T, S, Self>,
        _value: T,
        _view: ThreadView,
    ) {}

    proof fn bmp_held_facts(
        _bmp_key: Self::BmpKey,
        _acc: &Self::BmpAccess,
        _slot: &S,
        _slots: Seq<S>,
        reader: PhysicalReader,
        held: UnifiedBmpHeld<T, S, Self>,
        view: ThreadView,
    ) {
        ThreadView::contains_trans(view, reader@.seen, held.meta.msg.message);
    }

    #[verifier::spinoff_prover]
    proof fn open_mp_observe(
        mp_key: Self::MpKey,
        tracked mp_state: Self::MpState,
        slot: &S,
        slots: Seq<S>,
        tracked cursor: &Self::MpCursor,
        _share: Self::MpShare,
        held: Option<UnifiedMpHeld<T, S, Self>>,
        before: ThreadView,
    ) -> (tracked ctx: Self::MpObsCtx) {
        let ghost key = mp_key.unwrap();
        let tracked mut state = LiveState::unpack(mp_state);
        let ghost prior_state = state;
        let ghost g = cursor.head_tok@.gen_stamp;
        let ghost consumed = cursor.head_tok@.gen_consumed;
        let ghost meta = cursor.gen_receipt.1@.1;
        let ghost slot_idx = meta.key.index(consumed);
        open_mp_consumer_gen(key, &state, cursor);
        if held.is_none() && cursor.visible_front(key, before) {
            open_pub_hint_facts(key, &state, cursor, cursor.expected.tracked_borrow(), before);
        }
        if state.generations.contains_key(g) {
            let tracked mut entry = GenEntry::unpack(state.generations.tracked_remove(g));
            let ghost before_life = Life::from_parts(entry.life.unwrap());
            let ghost full = before_life.with_link_word(entry.link_point@);
            assert(full.valid());
            Life::borrow_reader_parts(entry.life.tracked_borrow()).agree(&cursor.reader);
            full.key.index_is_mod(consumed);
            full.slot_words(slot_idx);
            S::physical_is_link_word(slots[slot_idx as int]);
            if before_life.frozen == Some(consumed) {
                assert(held.is_none()) by {
                    if held.is_some() {
                        assert(full.hold() == Hold::Loaned);
                        assert(full.marks.contains_key(consumed));
                        assert(full.state(consumed) is Loaned);
                        assert(full.state(consumed).at_link());
                        assert(false);
                    }
                };
                frozen_gen_facts(key, prior_state, g);
                MpObsCtx {
                    kind: 0u8,
                    state,
                    entry: Some(entry),
                    life: None,
                    sn_parts: None,
                    prior_state,
                    before_life: None,
                    g,
                    slot_idx,
                }
            } else {
                let tracked life = Life::unpack(entry.life.tracked_take(), entry.instance.clone());
                assert(entry.link_point@.is_some() ==> consumed < life.frozen.unwrap()) by {
                    if entry.link_point@.is_some() {
                        let ghost fr = life.frozen.unwrap();
                        assert(full.end == fr + 1);
                        assert(consumed <= full.end);
                        if consumed == full.end {
                            assert(full.marks.contains_key(fr));
                            assert(full.state(fr) is Retired);
                            assert(full.state(fr).at_link());
                            assert(false);
                        }
                    }
                };
                assert(life.points.contains_key(slot_idx)) by {
                    if let Some(lp) = entry.link_point@ {
                        let ghost fr = life.frozen.unwrap();
                        let ghost link_slot = full.key.index(fr);
                        assert(full.live(consumed) && full.live(fr));
                        if slot_idx == link_slot {
                            full.key.same_slot_same_position(consumed, fr);
                        }
                        assert(slot_idx != link_slot);
                    }
                };
                assert(life.points[slot_idx] == full.points[slot_idx]);
                if held.is_none() && cursor.visible_front(key, before) {
                    S::accepts_implies_spsc_key(meta.key, slots);
                    assert(full.marks.contains_key(consumed));
                    assert(full.state(consumed) is Published);
                    assert(full.live(consumed));
                    assert((meta.key.full)(full.message(consumed).unwrap().word));
                }
                if let Some(h) = held {
                    S::accepts_implies_spsc_key(meta.key, slots);
                    assert(full.marks.contains_key(consumed) && full.state(consumed) is Loaned);
                    let ghost cur_msg = full.message(consumed).unwrap();
                    let ghost pt = life.points[slot_idx];
                    assert((S::spsc_records(slots))(slot_idx, Some(h.meta.rec), pt, cur_msg));
                    S::record_determines_message(slots, slot_idx, h.meta.rec, h.meta.point, h.meta.msg, pt, cur_msg);
                    assert(cur_msg == h.meta.msg);
                    pt.get_timestamp_monotonic(before, life.floor);
                    assert(sees_latest(pt, before, h.meta.msg.stamp));
                    assert(pt.hist().get(h.meta.msg.stamp) == Some((h.meta.msg.word, h.meta.msg.message)));
                }
                MpObsCtx {
                    kind: 1u8,
                    state,
                    entry: Some(entry),
                    life: Some(life),
                    sn_parts: None,
                    prior_state,
                    before_life: Some(before_life),
                    g,
                    slot_idx,
                }
            }
        } else {
            let tracked sn_parts = state.staged_next.tracked_take();
            let ghost sn = StagedNext::from_parts(sn_parts);
            let ghost life = Life::from_parts(sn.life);
            assert(life.valid());
            Life::borrow_reader_parts(&sn_parts.1.0).agree(&cursor.reader);
            assert(held.is_none()) by {
                if held.is_some() {
                    assert(life.hold() == Hold::Free);
                    assert(false);
                }
            };
            life.key.index_is_mod(consumed);
            life.slot_words(slot_idx);
            S::physical_is_link_word(slots[slot_idx as int]);
            MpObsCtx {
                kind: 2u8,
                state,
                entry: None,
                life: None,
                sn_parts: Some(sn_parts),
                prior_state,
                before_life: None,
                g,
                slot_idx,
            }
        }
    }

    #[verifier::spinoff_prover]
    proof fn open_mp_for_take_read(
        mp_key: Self::MpKey,
        tracked mp_state: Self::MpState,
        slot: &S,
        slots: Seq<S>,
        tracked cursor: &Self::MpCursor,
        held: UnifiedMpHeld<T, S, Self>,
        before: ThreadView,
    ) -> (tracked ctx: Self::MpObsCtx) {
        let ghost key = mp_key.unwrap();
        let tracked mut state = LiveState::unpack(mp_state);
        let ghost prior_state = state;
        let ghost g = cursor.head_tok@.gen_stamp;
        let ghost consumed = cursor.head_tok@.gen_consumed;
        let ghost meta = cursor.gen_receipt.1@.1;
        let ghost slot_idx = meta.key.index(consumed);
        open_mp_consumer_gen(key, &state, cursor);
        if !state.generations.contains_key(g) {
            let tracked sn = StagedNext::unpack(state.staged_next.tracked_take());
            let tracked life = Life::unpack(sn.life, sn.instance.clone());
            life.reader.agree(&cursor.reader);
            assert(life.hold() == Hold::Free);
            assert(false);
        }
        let tracked mut entry = GenEntry::unpack(state.generations.tracked_remove(g));
        let tracked life = Life::unpack(entry.life.tracked_take(), entry.instance.clone());
        let ghost before_life = life;
        let ghost full = life.with_link_word(entry.link_point@);
        assert(full.valid());
        life.reader.agree(&cursor.reader);
        full.key.index_is_mod(consumed);
        full.slot_words(slot_idx);
        S::physical_is_link_word(slots[slot_idx as int]);
        assert(full.marks.contains_key(consumed) && full.state(consumed) is Loaned);
        assert(life.frozen != Some(consumed)) by {
            if life.frozen == Some(consumed) {
                assert(full.state(consumed).at_link());
                assert(false);
            }
        };
        assert(entry.link_point@.is_some() ==> consumed < life.frozen.unwrap()) by {
            if entry.link_point@.is_some() {
                let ghost fr = life.frozen.unwrap();
                assert(full.end == fr + 1);
                if consumed >= fr {
                    assert(consumed == fr);
                    assert(false);
                }
            }
        };
        assert(life.points.contains_key(slot_idx)) by {
            if let Some(lp) = entry.link_point@ {
                let ghost fr = life.frozen.unwrap();
                let ghost link_slot = full.key.index(fr);
                assert(full.live(consumed) && full.live(fr));
                if slot_idx == link_slot {
                    full.key.same_slot_same_position(consumed, fr);
                }
                assert(slot_idx != link_slot);
            }
        };
        S::accepts_implies_spsc_key(meta.key, slots);
        let ghost cur_msg = full.message(consumed).unwrap();
        let ghost pt = life.points[slot_idx];
        assert((S::spsc_records(slots))(slot_idx, Some(held.meta.rec), pt, cur_msg));
        S::record_determines_message(slots, slot_idx, held.meta.rec, held.meta.point, held.meta.msg, pt, cur_msg);
        pt.get_timestamp_monotonic(before, life.floor);
        assert(sees_latest(pt, before, held.meta.msg.stamp));
        assert(pt.hist().get(held.meta.msg.stamp) == Some((held.meta.msg.word, held.meta.msg.message)));
        MpObsCtx {
            kind: 1u8,
            state,
            entry: Some(entry),
            life: Some(life),
            sn_parts: None,
            prior_state,
            before_life: Some(before_life),
            g,
            slot_idx,
        }
    }

    proof fn borrow_mp_observe_pt<'a>(
        _mp_key: Self::MpKey,
        tracked ctx: &'a Self::MpObsCtx,
        _slot: &S,
        _slots: Seq<S>,
        _cursor: Self::MpCursor,
        _share: Self::MpShare,
        _held: Option<UnifiedMpHeld<T, S, Self>>,
        _before: ThreadView,
    ) -> (tracked pt: &'a AtomicPointsTo<S::MarkerWord>) {
        if ctx.kind == 0u8 {
            ctx.entry.tracked_borrow().link_word.tracked_borrow()
        } else if ctx.kind == 1u8 {
            ctx.life.tracked_borrow().points.tracked_borrow(ctx.slot_idx)
        } else {
            Life::borrow_point_parts(&ctx.sn_parts.tracked_borrow().1.0, ctx.slot_idx)
        }
    }

    proof fn close_mp_reobserve(
        mp_key: Self::MpKey,
        tracked ctx: Self::MpObsCtx,
        _slot: &S,
        _slots: Seq<S>,
        _cursor: Self::MpCursor,
        _held: UnifiedMpHeld<T, S, Self>,
        _before: ThreadView,
    ) -> (tracked mp_state: Self::MpState) {
        let ghost key = mp_key.unwrap();
        let tracked MpObsCtx {
            kind,
            mut state,
            entry,
            life,
            sn_parts: _,
            prior_state,
            before_life: _,
            g,
            slot_idx: _,
        } = ctx;
        assert(kind == 1u8);
        let tracked mut entry = entry.tracked_unwrap();
        let tracked life = life.tracked_unwrap();
        entry.life = Some(life.pack());
        state.generations.tracked_insert(g, entry.pack());
        preserve_repacked_gen(key, prior_state, state, g);
        state.pack()
    }

    #[verifier::spinoff_prover]
    proof fn finish_mp_observe(
        mp_key: Self::MpKey,
        tracked ctx: Self::MpObsCtx,
        slot: &S,
        slots: Seq<S>,
        tracked cursor: &mut Self::MpCursor,
        share: Self::MpShare,
        tracked held_meta: Option<Self::MpHeldMeta>,
        old_held_spec: Option<UnifiedMpHeld<T, S, Self>>,
        pt_val: AtomicPointsTo<S::MarkerWord>,
        word: S::MarkerWord,
        load: LoadData,
        before: ThreadView,
        tracked after: ViewSeen,
        for_peek: bool,
    ) -> (tracked out: (
        Self::MpState,
        MpObserveStep<S::Record, S::MarkerWord, Self::MpHeldMeta, Self::MpLinkRet>,
    )) {
        let ghost key = mp_key.unwrap();
        let ghost need_loan = for_peek && S::spsc_needs_word_loan();
        let tracked MpObsCtx {
            kind,
            mut state,
            entry,
            life,
            sn_parts,
            prior_state,
            before_life,
            g,
            slot_idx,
        } = ctx;
        if kind == 0u8 {
            let tracked entry = entry.tracked_unwrap();
            let ghost has_handoff = entry.link_handoff.is_some();
            let ghost link_pt = entry.link_point@;
            let ghost life_snap = Life::from_parts(entry.life.unwrap());
            state.generations.tracked_insert(g, entry.pack());
            preserve_repacked_gen(key, prior_state, state, g);
            if !has_handoff {
                reveal(live_inv);
                reveal(gen_entry_valid_fields);
                let ghost full = life_snap.with_link_word(link_pt);
                full.key.index_is_mod(life_snap.consumed);
                full.slot_words(slot_idx);
                let ghost lp_pt = link_pt.unwrap();
                assert(pt_val == lp_pt);
                lp_pt.get_timestamp_monotonic(before, life_snap.floor);
                classify_acquire(
                    lp_pt, before, after@, life_snap.empties[slot_idx],
                    S::link_vacancy(), None, word, load,
                );
                assert(word == S::link_vacancy());
                mp_cursor_borrowed_any_later(key, *cursor, share, None, before, after@);
                record_vacancy(key, cursor, *slot, pt_val, load, before, after@);
                (
                    state.pack(),
                    MpObserveStep { reobserved: None, lent: None, link: None },
                )
            } else if word == S::link_vacancy() {
                if cursor.visible_front(key, before) {
                    reveal(live_inv);
                    reveal(gen_entry_valid_fields);
                    let ghost e = GenEntry::from_parts(prior_state.generations[g]);
                    let ghost link = FrozenLinkHandoff::from_parts(e.link_handoff.unwrap()).publication@;
                    assert(pt_val == e.link_word.unwrap());
                    assert(load.timestamp == link.receipt().timestamp);
                    assert(word == link.marker());
                    S::word_classified(word);
                    assert(false);
                }
                mp_cursor_borrowed_any_later(key, *cursor, share, None, before, after@);
                record_vacancy(key, cursor, *slot, pt_val, load, before, after@);
                (
                    state.pack(),
                    MpObserveStep { reobserved: None, lent: None, link: None },
                )
            } else {
                let tracked ret = commit_cross_link_and_retire(
                    key, &mut state, cursor, share, g, before, after, word, load,
                );
                (
                    state.pack(),
                    MpObserveStep { reobserved: None, lent: None, link: Some(ret) },
                )
            }
        } else if kind == 2u8 {
            let tracked sn_parts = sn_parts.tracked_unwrap();
            let ghost life = Life::from_parts(StagedNext::from_parts(sn_parts).life);
            life.key.index_is_mod(life.consumed);
            life.slot_words(slot_idx);
            assert(!life.occupied(slot_idx)) by {
                if life.occupied(slot_idx) {
                    let q = choose |q: int| life.live(q) && #[trigger] life.key.index(q) == slot_idx;
                    assert(false);
                }
            };
            assert(life.vacant.contains_key(slot_idx));
            assert(life.messages[slot_idx].is_none());
            life.points[slot_idx].get_timestamp_monotonic(before, life.floor);
            classify_acquire(
                life.points[slot_idx], before, after@, life.empties[slot_idx],
                S::link_vacancy(), None, word, load,
            );
            assert(word == S::link_vacancy());
            state.staged_next = Some(sn_parts);
            assert(state == prior_state);
            mp_cursor_borrowed_any_later(key, *cursor, share, None, before, after@);
            record_vacancy(key, cursor, *slot, pt_val, load, before, after@);
            (
                state.pack(),
                MpObserveStep { reobserved: None, lent: None, link: None },
            )
        } else {
            let tracked mut entry = entry.tracked_unwrap();
            let tracked mut life = life.tracked_unwrap();
            let ghost before_life = before_life.unwrap();
                let ghost meta_f = cursor.gen_receipt.1@.1;
                let ghost consumed = cursor.head_tok@.gen_consumed;
                let ghost lp = entry.link_point@;
                let ghost full_before = before_life.with_link_word(lp);
                S::accepts_implies_spsc_key(meta_f.key, slots);
                full_before.key.index_is_mod(consumed);
                full_before.slot_words(slot_idx);
                if old_held_spec.is_some() {
                    let ghost oh = old_held_spec.unwrap();
                    let tracked old_meta = held_meta.tracked_unwrap();
                    assert(full_before.marks.contains_key(consumed) && full_before.state(consumed) is Loaned);
                    let ghost cur_msg = full_before.message(consumed).unwrap();
                    assert((S::spsc_records(slots))(slot_idx, Some(old_meta.rec), pt_val, cur_msg));
                    S::record_determines_message(slots, slot_idx, old_meta.rec, old_meta.point, old_meta.msg, pt_val, cur_msg);
                    assert(cur_msg == old_meta.msg);
                    assert(load.timestamp == old_meta.msg.stamp);
                    assert(word == old_meta.msg.word);
                    assert(S::is_payload_word(word));
                    pt_val.get_timestamp_monotonic(after@, before);
                    ThreadView::contains_trans(after@, before, old_meta.seen);
                    ThreadView::contains_trans(after@, before, cursor.reader@.floor);
                    ThreadView::contains_trans(after@, old_meta.seen, old_meta.msg.message);
                    ThreadView::contains_trans(after@, old_meta.seen, old_meta.receipt.1@.4);
                    visible_front(
                        pt_val, full_before.empties[slot_idx], full_before.key.empty, cur_msg,
                        full_before.floor, after@,
                    );
                    S::front_readable_rebind_point(slot, slots, slot_idx, oh.readable, old_meta.rec, pt_val, cur_msg);
                    let tracked new_meta = MpHeldMeta {
                        point: pt_val,
                        seen: after@,
                        ..old_meta
                    };
                    let tracked wl = if need_loan {
                        let tracked wpt = life.withdraw_front_word_with_link(&cursor.reader, lp);
                        let ghost after_life = life;
                        entry.life = Some(life.pack());
                        let tracked ep = entry.pack();
                        state.generations.tracked_insert(g, ep);
                        assert(state.generations =~= prior_state.generations.insert(g, ep));
                        assert(after_life.with_link_word(lp).all_points() =~= before_life.with_link_word(lp).all_points());
                        commit_word_loan_toggle(
                            key, prior_state, &mut state, &mut cursor.head_tok,
                            g, before_life, after_life, true, Some((S::spsc_claim_history())(wpt)),
                        );
                        S::front_readable_matches_implies_valid(
                            slot, oh.readable, pt_val, new_meta.msg, new_meta.item, Some(wpt), after@,
                        );
                        Some(wpt)
                    } else {
                        entry.life = Some(life.pack());
                        state.generations.tracked_insert(g, entry.pack());
                        preserve_repacked_gen(key, prior_state, state, g);
                        if !S::spsc_needs_word_loan() {
                            S::front_readable_matches_implies_valid(
                                slot, oh.readable, pt_val, new_meta.msg, new_meta.item, None, after@,
                            );
                        }
                        None
                    };
                    let ghost out_h = UnifiedMpHeld {
                        phantom: core::marker::PhantomData,
                        readable: oh.readable,
                        word_loan: wl,
                        meta: new_meta,
                    };
                    mp_cursor_borrowed_any_later(key, *old(cursor), share, old_held_spec, before, after@);
                    assert(mp_cursor_borrowed_any(key, *cursor, share, Some(out_h), after@));
                    assert(mp_held_entry_valid(key, slot, slots, *cursor, out_h, after@, need_loan));
                    (
                        state.pack(),
                        MpObserveStep {
                            reobserved: Some((new_meta, wl)),
                            lent: None,
                            link: None,
                        },
                    )
                } else {
                    pt_val.get_timestamp_monotonic(before, before_life.floor);
                    classify_acquire(
                        pt_val, before, after@, before_life.empties[slot_idx],
                        S::link_vacancy(), before_life.messages[slot_idx], word, load,
                    );
                    if word == S::link_vacancy() {
                        if cursor.visible_front(key, before) {
                            let ghost msg = before_life.messages[slot_idx].unwrap();
                            assert(before_life.empties[slot_idx] < msg.stamp <= load.timestamp);
                            assert(word == msg.word);
                            S::word_classified(word);
                            assert(false);
                        }
                        entry.life = Some(life.pack());
                        state.generations.tracked_insert(g, entry.pack());
                        preserve_repacked_gen(key, prior_state, state, g);
                        mp_cursor_borrowed_any_later(key, *cursor, share, None, before, after@);
                        record_vacancy(key, cursor, *slot, pt_val, load, before, after@);
                        (
                            state.pack(),
                            MpObserveStep { reobserved: None, lent: None, link: None },
                        )
                    } else {
                        assert(before_life.messages[slot_idx] matches Some(full_msg) && word == full_msg.word);
                        assert(before_life.live(consumed)) by {
                            if consumed == before_life.end {
                                assert(!full_before.occupied(slot_idx)) by {
                                    if full_before.occupied(slot_idx) {
                                        let q = choose |q: int| full_before.live(q) && #[trigger] full_before.key.index(q) == slot_idx;
                                        assert(false);
                                    }
                                };
                                assert(full_before.vacant.contains_key(slot_idx));
                                assert(false);
                            }
                        };
                        assert(full_before.marks.contains_key(consumed));
                        assert(full_before.state(consumed).has_message());
                        assert(!(full_before.state(consumed) is Linked)) by {
                            if full_before.state(consumed) is Linked {
                                assert(full_before.frozen == Some(consumed));
                                assert(false);
                            }
                        };
                        assert(before_life.state(consumed) is Published);
                        assert(full_before.records.contains_key(consumed));
                        assert(before_life.records.contains_key(consumed));
                        assert((meta_f.key.full)(word));
                        assert(S::is_payload_word(word));
                        ThreadView::contains_trans(after@, before, before_life.floor);
                        let tracked (rec_parts, share_guard) = life.lend_with_link(
                            &mut cursor.reader, lp, load, before, after@, word,
                        );
                        let ghost msg = before_life.message(consumed).unwrap();
                        visible_front(
                            pt_val, full_before.empties[slot_idx], full_before.key.empty, msg,
                            full_before.floor, after@,
                        );
                        let ghost lent_life = life;
                        entry.life = Some(life.pack());
                        let tracked ep = entry.pack();
                        state.generations.tracked_insert(g, ep);
                        assert(state.generations =~= prior_state.generations.insert(g, ep));
                        let tracked (_cov, pub_rcpt) = commit_lend_slot_with_pub(
                            key, prior_state, &mut state, g, before_life, lent_life, after@,
                        );
                        let tracked wl = if need_loan {
                            let ghost mid_state = state;
                            let tracked mut e2 = GenEntry::unpack(state.generations.tracked_remove(g));
                            let tracked mut l2 = Life::unpack(e2.life.tracked_take(), e2.instance.clone());
                            let tracked wpt = l2.withdraw_front_word_with_link(&cursor.reader, lp);
                            let ghost final_life = l2;
                            e2.life = Some(l2.pack());
                            let tracked ep2 = e2.pack();
                            state.generations.tracked_insert(g, ep2);
                            assert(state.generations =~= mid_state.generations.insert(g, ep2));
                            assert(final_life.with_link_word(lp).all_points() =~= lent_life.with_link_word(lp).all_points());
                            commit_word_loan_toggle(
                                key, mid_state, &mut state, &mut cursor.head_tok,
                                g, lent_life, final_life, true, Some((S::spsc_claim_history())(wpt)),
                            );
                            Some(wpt)
                        } else {
                            None
                        };
                        pt_val.get_timestamp_monotonic(after@, before);
                        assert(sees_latest(pt_val, after@, msg.stamp));
                        ThreadView::contains_refl(after@);
                        let tracked new_meta = MpHeldMeta {
                            gen_stamp: g,
                            pos: consumed,
                            index: slot_idx,
                            point: pt_val,
                            msg,
                            seen: after@,
                            item: S::item(rec_parts),
                            rec: rec_parts,
                            share_guard,
                            receipt: pub_rcpt,
                        };
                        mp_cursor_borrowed_any_later(key, *old(cursor), share, None, before, after@);
                        assert forall |readable: S::FrontReadable|
                            #[trigger] S::front_readable_matches_record(slot, readable, pt_val, msg, S::item(rec_parts))
                            && S::front_readable_from_record(slot, readable, rec_parts)
                            && (need_loan ==> S::front_readable_valid(slot, readable, wl, after@))
                            implies Self::mp_observe_done(
                                mp_key, slot, slots, *old(cursor), *cursor, share,
                                old_held_spec, before, after@, need_loan,
                                FULL,
                                Some(UnifiedMpHeld {
                                    phantom: core::marker::PhantomData,
                                    readable,
                                    word_loan: wl,
                                    meta: new_meta,
                                }),
                                None,
                            ) by {
                            if !need_loan && !S::spsc_needs_word_loan() {
                                S::front_readable_matches_implies_valid(
                                    slot, readable, pt_val, msg, S::item(rec_parts), None, after@,
                                );
                            }
                        };
                        (
                            state.pack(),
                            MpObserveStep {
                                reobserved: None,
                                lent: Some((rec_parts, Ghost(pt_val), Ghost(msg), new_meta, wl)),
                                link: None,
                            },
                        )
                    }
                }
        }
    }

    proof fn extract_mp_write_word(
        mp_key: Self::MpKey,
        tracked mp_state: Self::MpState,
        slots: Seq<S>,
        tracked cursor: &Self::MpCursor,
        for_republish: bool,
        _held_opt: Option<UnifiedMpHeld<T, S, Self>>,
        _taken_opt: Option<(UnifiedMpTaken<T, S, Self>, T)>,
        _slot: &S,
        _view: ThreadView,
    ) -> (tracked out: (AtomicPointsTo<S::MarkerWord>, Self::MpWriteCtx)) {
        let ghost key = mp_key.unwrap();
        let tracked mut state = LiveState::unpack(mp_state);
        let ghost prior_state = state;
        let ghost g = cursor.head_tok@.gen_stamp;
        let ghost consumed = cursor.head_tok@.gen_consumed;
        let ghost meta = cursor.gen_receipt.1@.1;
        let ghost slot_idx = meta.key.index(consumed);
        open_mp_consumer_gen(key, &state, cursor);
        if !state.generations.contains_key(g) {
            let tracked sn = StagedNext::unpack(state.staged_next.tracked_take());
            let tracked life = Life::unpack(sn.life, sn.instance.clone());
            life.reader.agree(&cursor.reader);
            assert(life.hold() == Hold::Free);
            assert(false);
        }
        let tracked mut entry = GenEntry::unpack(state.generations.tracked_remove(g));
        let tracked mut life = Life::unpack(entry.life.tracked_take(), entry.instance.clone());
        let ghost before_life = life;
        let ghost full = life.with_link_word(entry.link_point@);
        assert(full.valid());
        life.reader.agree(&cursor.reader);
        full.key.index_is_mod(consumed);
        assert(entry.link_point@.is_some() ==> consumed < life.frozen.unwrap()) by {
            if entry.link_point@.is_some() {
                let ghost fr = life.frozen.unwrap();
                assert(full.marks.contains_key(consumed));
                assert(full.end == fr + 1);
                if consumed >= fr {
                    assert(consumed == fr);
                    assert(full.state(fr).at_link());
                    assert(false);
                }
            }
        };
        let tracked point = life.extract_consumer_word(&cursor.reader, entry.link_point@);
        S::physical_is_link_word(slots[slot_idx as int]);
        (
            point,
            MpWriteCtx { state, entry, life, prior_state, before_life, g, slot_idx },
        )
    }

    #[verifier::spinoff_prover]
    proof fn finish_mp_take_poll(
        mp_key: Self::MpKey,
        tracked ctx: Self::MpWriteCtx,
        slots: Seq<S>,
        tracked cursor: &mut Self::MpCursor,
        tracked meta: Self::MpHeldMeta,
        _held: UnifiedMpHeld<T, S, Self>,
        tracked point: AtomicPointsTo<S::MarkerWord>,
        _prior_point: AtomicPointsTo<S::MarkerWord>,
        tracked vac: S::Vacancy,
        clear: StoreData,
        init_view: ThreadView,
        start: ThreadView,
        after: ThreadView,
        _item: T,
    ) -> (tracked out: (Self::MpState, Self::MpConsumeReceipt)) {
        let ghost key = mp_key.unwrap();
        let tracked MpWriteCtx { mut state, mut entry, mut life, prior_state, before_life, g, slot_idx } = ctx;
        ThreadView::contains_trans(after, start, init_view);
        let ghost lp = entry.link_point@;
        let ghost meta_f = cursor.gen_receipt.1@.1;
        let ghost consumed = cursor.head_tok@.gen_consumed;
        S::accepts_implies_spsc_key(meta_f.key, slots);
        let tracked MpHeldMeta { share_guard, receipt, seen, msg, .. } = meta;
        ThreadView::contains_trans(after, start, seen);
        ThreadView::contains_trans(after, seen, receipt.1@.4);
        ThreadView::contains_trans(after, seen, msg.message);
        ThreadView::contains_trans(after, msg.message, share_guard.0.thread_view());
        assert(lends(meta_f.owner, meta_f.share_id, slot_idx, share_guard, after));
        assert((before_life.key.vacant)(slot_idx, (vac, share_guard), after));
        let ghost full_before = before_life.with_link_word(lp);
        assert(full_before.valid());
        assert(full_before.marks.contains_key(consumed) && full_before.state(consumed) is Loaned);
        assert(before_life.floor.contains(before_life.marks[consumed]@.granted));
        assert(start.contains(cursor.reader@.floor)) by {
            ThreadView::contains_trans(start, seen, cursor.reader@.floor);
        };
        let tracked held_vac = life.take_with_link(
            before_life, lp, &mut cursor.reader, (vac, share_guard), point, clear, start, after, after,
        );
        life.retire_with_link(lp, &mut cursor.reader, held_vac);
        let ghost after_life = life;
        ThreadView::contains_trans(after, start, before_life.floor);
        ThreadView::contains_trans(after, before_life.floor, before_life.marks[consumed]@.granted);
        entry.life = Some(life.pack());
        let tracked ep = entry.pack();
        state.generations.tracked_insert(g, ep);
        assert(state.generations =~= prior_state.generations.insert(g, ep));
        assert forall |i: usize| i < before_life.key.slots() && i != slot_idx implies
            #[trigger] after_life.with_link_word(lp).all_points()[i]
                == before_life.with_link_word(lp).all_points()[i]
            && after_life.with_link_word(lp).messages[i]
                == before_life.with_link_word(lp).messages[i] by {
            before_life.with_link_word(lp).slot_words(i);
            after_life.with_link_word(lp).slot_words(i);
        };
        commit_retire_slot(
            key, prior_state, &mut state, &mut cursor.head_tok,
            g, before_life, after_life, after,
        );
        fifo::delivered(key, prior_state, &state, &receipt, _item);
        assert forall |i: usize| i < key.slots
            && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
            (after.contains(cursor.head_tok@.gen_vacated[i].seen)
                || (old(cursor).head_tok@.gen_vacated.contains_key(i)
                    && cursor.head_tok@.gen_vacated[i] == old(cursor).head_tok@.gen_vacated[i])) by {
            if i == slot_idx {
                ThreadView::contains_refl(after);
            }
        };
        (state.pack(), receipt)
    }

    #[verifier::spinoff_prover]
    proof fn finish_mp_take_transfer(
        mp_key: Self::MpKey,
        tracked ctx: Self::MpWriteCtx,
        slots: Seq<S>,
        tracked cursor: &mut Self::MpCursor,
        tracked meta: Self::MpHeldMeta,
        _held: UnifiedMpHeld<T, S, Self>,
        tracked point: AtomicPointsTo<S::MarkerWord>,
        _prior_point: AtomicPointsTo<S::MarkerWord>,
        tracked vac: S::Vacancy,
        clear: StoreData,
        init_view: ThreadView,
        start: ThreadView,
        after: ThreadView,
        item: T,
    ) -> (tracked out: (Self::MpState, UnifiedMpTaken<T, S, Self>)) {
        let ghost key = mp_key.unwrap();
        let tracked MpWriteCtx { mut state, mut entry, mut life, prior_state, before_life, g, slot_idx } = ctx;
        ThreadView::contains_trans(after, start, init_view);
        let ghost lp = entry.link_point@;
        let ghost meta_f = cursor.gen_receipt.1@.1;
        S::accepts_implies_spsc_key(meta_f.key, slots);
        let tracked MpHeldMeta { gen_stamp, pos, index, seen, msg, share_guard, receipt, .. } = meta;
        ThreadView::contains_trans(start, seen, cursor.reader@.floor);
        ThreadView::contains_trans(after, start, seen);
        ThreadView::contains_trans(after, seen, receipt.1@.4);
        ThreadView::contains_trans(after, seen, msg.message);
        ThreadView::contains_trans(after, msg.message, share_guard.0.thread_view());
        assert(lends(meta_f.owner, meta_f.share_id, slot_idx, share_guard, after));
        let tracked (out_vac, out_guard) = life.take_with_link(
            before_life, lp, &mut cursor.reader, (vac, share_guard), point, clear, start, after, after,
        );
        let ghost after_life = life;
        entry.life = Some(life.pack());
        let tracked ep = entry.pack();
        state.generations.tracked_insert(g, ep);
        assert(state.generations =~= prior_state.generations.insert(g, ep));
        assert forall |i: usize| i < before_life.key.slots() && i != slot_idx implies
            #[trigger] after_life.with_link_word(lp).all_points()[i]
                == before_life.with_link_word(lp).all_points()[i]
            && after_life.with_link_word(lp).messages[i]
                == before_life.with_link_word(lp).messages[i] by {
            before_life.with_link_word(lp).slot_words(i);
            after_life.with_link_word(lp).slot_words(i);
        };
        commit_take_slot(key, prior_state, &mut state, g, before_life, after_life);
        let tracked taken = UnifiedMpTaken {
            phantom: core::marker::PhantomData,
            vacancy: out_vac,
            meta: MpTakenMeta {
                gen_stamp,
                pos,
                index,
                seen: after,
                item,
                share_guard: out_guard,
                receipt,
            },
        };
        (state.pack(), taken)
    }

    #[verifier::spinoff_prover]
    proof fn finish_mp_republish(
        mp_key: Self::MpKey,
        tracked ctx: Self::MpWriteCtx,
        slots: Seq<S>,
        tracked cursor: &mut Self::MpCursor,
        tracked meta: Self::MpTakenMeta,
        _taken: UnifiedMpTaken<T, S, Self>,
        tracked record: S::Record,
        tracked point: AtomicPointsTo<S::MarkerWord>,
        _prior_point: AtomicPointsTo<S::MarkerWord>,
        word: S::MarkerWord,
        release: StoreData,
        init_view: ThreadView,
        start: ThreadView,
        after: ThreadView,
        _value: T,
    ) -> (tracked mp_state: Self::MpState) {
        let ghost key = mp_key.unwrap();
        let tracked MpWriteCtx { mut state, mut entry, mut life, prior_state, before_life, g, slot_idx } = ctx;
        ThreadView::contains_trans(after, start, init_view);
        let ghost lp = entry.link_point@;
        let ghost meta_f = cursor.gen_receipt.1@.1;
        S::accepts_implies_spsc_key(meta_f.key, slots);
        let tracked MpTakenMeta { seen, share_guard, receipt, .. } = meta;
        ThreadView::contains_trans(start, seen, cursor.reader@.floor);
        assert(release.message_view.contains(start));
        ThreadView::contains_trans(release.message_view, start, seen);
        ThreadView::contains_trans(release.message_view, seen, receipt.1@.4);
        ThreadView::contains_trans(release.message_view, seen, share_guard.0.thread_view());
        assert(lends(meta_f.owner, meta_f.share_id, slot_idx, share_guard, release.message_view));
        life.republish_with_link(
            before_life, lp, &mut cursor.reader, (record, share_guard), point, word, release, start, after,
        );
        let ghost after_life = life;
        entry.life = Some(life.pack());
        let tracked ep = entry.pack();
        state.generations.tracked_insert(g, ep);
        assert(state.generations =~= prior_state.generations.insert(g, ep));
        assert forall |i: usize| i < before_life.key.slots() && i != slot_idx implies
            #[trigger] after_life.with_link_word(lp).all_points()[i]
                == before_life.with_link_word(lp).all_points()[i]
            && after_life.with_link_word(lp).messages[i]
                == before_life.with_link_word(lp).messages[i] by {
            before_life.with_link_word(lp).slot_words(i);
            after_life.with_link_word(lp).slot_words(i);
        };
        commit_republish_slot(key, prior_state, &mut state, &receipt, g, before_life, after_life);
        state.pack()
    }

    proof fn open_bmp_observe(
        _bmp_key: Self::BmpKey,
        tracked acc: &Self::BmpAccess,
        tracked bmp_state: Self::BmpState,
        _slot: &S,
        _slots: Seq<S>,
        tracked reader: &PhysicalReader,
        _before: ThreadView,
    ) -> (tracked ctx: Self::BmpObsCtx) {
        acc.expose_key();
        let ghost slot_idx = acc.key().life_key.index(reader@.ticket);
        let tracked (life, Ghost(before_parts), rest) = acc.open_observe_state(
            bmp_state.tracked_unwrap(), reader,
        );
        BmpObsCtx { life, before_parts, rest, slot_idx }
    }

    proof fn borrow_bmp_observe_pt<'a>(
        _bmp_key: Self::BmpKey,
        _acc: &Self::BmpAccess,
        tracked ctx: &'a Self::BmpObsCtx,
        _slot: &S,
        _slots: Seq<S>,
        _reader: PhysicalReader,
        _before: ThreadView,
    ) -> (tracked pt: &'a AtomicPointsTo<S::MarkerWord>) {
        ctx.life.points.tracked_borrow(ctx.slot_idx)
    }

    proof fn finish_bmp_observe(
        bmp_key: Self::BmpKey,
        tracked acc: &Self::BmpAccess,
        tracked ctx: Self::BmpObsCtx,
        slot: &S,
        slots: Seq<S>,
        tracked reader: &mut PhysicalReader,
        _pt_val: AtomicPointsTo<S::MarkerWord>,
        word: S::MarkerWord,
        load: LoadData,
        before: ThreadView,
        after: ThreadView,
    ) -> (tracked out: (
        Self::BmpState,
        Option<(S::PublishedParts, Ghost<AtomicPointsTo<S::MarkerWord>>, Ghost<FrontMessage<S::MarkerWord>>, Self::BmpLoanMeta)>,
    )) {
        acc.expose_key();
        let tracked BmpObsCtx { life, before_parts, rest, slot_idx: _ } = ctx;
        if S::is_payload_word(word) {
            let tracked (next_state, receipt) = acc.finish_observe_full_proof(
                rest, life, before_parts, reader, None, word, load, before, after,
            );
            let ghost pos = receipt.position;
            let ghost idx = receipt.slot_index;
            let ghost tag = receipt.tag;
            let ghost msg = receipt.msg;
            let ghost occ = receipt.occ;
            let tracked (parts, loan_snap) = receipt.take_parts();
            let tracked meta = BmpLoanMeta { position: pos, index: idx, point: tag, msg, occ, loan_snap };
            assert forall |readable: S::FrontReadable|
                #[trigger] S::front_readable_matches_record(slot, readable, tag, msg, S::packed_item(parts))
                implies Self::bmp_observe_done(
                    bmp_key, acc, slot, slots, *old(reader), *reader, before, after, FULL,
                    Some(UnifiedBmpHeld {
                        phantom: core::marker::PhantomData,
                        readable,
                        meta,
                    }),
                ) by {
                if !S::spsc_needs_word_loan() {
                    // `TaggedSlot::front_readable_valid` depends only on `readable.matches_slot(slot)`.
                    assert(S::front_readable_matches_record(slot, readable, tag, msg, occ.value));
                    S::front_readable_matches_implies_valid(
                        slot, readable, tag, msg, occ.value, None, after,
                    );
                }
            };
            (Some(next_state), Some((parts, Ghost(tag), Ghost(msg), meta)))
        } else {
            let tracked (next_state, _, _, _, _) = acc.finish_observe_empty_proof(
                rest, life, before_parts, reader, None, None, word, load, before, after,
            );
            (Some(next_state), None)
        }
    }

    proof fn extract_bmp_write_word(
        _bmp_key: Self::BmpKey,
        tracked acc: &Self::BmpAccess,
        tracked bmp_state: Self::BmpState,
        _slot: &S,
        _slots: Seq<S>,
        tracked reader: &PhysicalReader,
        _held: UnifiedBmpHeld<T, S, Self>,
        _view: ThreadView,
    ) -> (tracked out: (AtomicPointsTo<S::MarkerWord>, Self::BmpWriteCtx)) {
        acc.expose_key();
        let ghost slot_idx = acc.key().life_key.index(reader@.ticket);
        let tracked (point, life, before_pair, rest) = acc.open_clear_word(
            bmp_state.tracked_unwrap(), reader,
        );
        let ghost (before, before_parts) = before_pair@;
        (point, BmpWriteCtx { life, before, before_parts, rest, slot_idx })
    }

    proof fn finish_bmp_take_poll(
        _bmp_key: Self::BmpKey,
        tracked acc: &Self::BmpAccess,
        tracked ctx: Self::BmpWriteCtx,
        _slots: Seq<S>,
        tracked reader: &mut PhysicalReader,
        tracked meta: Self::BmpLoanMeta,
        _held: UnifiedBmpHeld<T, S, Self>,
        tracked point: AtomicPointsTo<S::MarkerWord>,
        _prior_point: AtomicPointsTo<S::MarkerWord>,
        tracked vac: ViewAt<S::LinkCell>,
        clear: StoreData,
        init_view: ThreadView,
        start: ThreadView,
        after: ThreadView,
        _item: T,
    ) -> (tracked bmp_state: Self::BmpState) {
        acc.expose_key();
        let tracked BmpWriteCtx { life, before, before_parts, rest, slot_idx: _ } = ctx;
        ThreadView::contains_trans(after, start, init_view);
        ThreadView::contains_trans(start, init_view, reader@.seen);
        let tracked (new_state, _, _, _) = acc.finish_clear_proof(
            rest, life, before, before_parts, reader, None, &meta.loan_snap, meta.occ,
            vac, point, clear, start, after,
        );
        Some(new_state)
    }
}

/// Restores any lent live-MP compact front atomic word back into `LiveShared` with zero runtime
/// instructions, clearing `cursor.head_tok@.word_loaned`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn restore_mp_word_loan<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked cursor: &mut ConsumerCursor<T, S>,
    tracked held: &mut UnifiedMpHeld<T, S, Chunk<T, S>>,
    tracked credit: OpenInvariantCredit,
    slot: &S,
    slots: Seq<S>,
    view: ThreadView,
)
    requires
        mp_held_entry_valid(shared.constant(), slot, slots, *old(cursor), *old(held), view, true),
    ensures
        final(cursor).head_tok.id() == old(cursor).head_tok.id(),
        final(cursor).head_tok@ == (ConsumerHeadState {
            word_loaned: false, word_loan_hist: None, ..old(cursor).head_tok@
        }),
        final(cursor).gen_receipt == old(cursor).gen_receipt,
        final(cursor).share == old(cursor).share,
        final(cursor).entry == old(cursor).entry,
        final(cursor).give == old(cursor).give,
        final(cursor).head_chunk == old(cursor).head_chunk,
        final(cursor).reader == old(cursor).reader,
        final(held).readable == old(held).readable,
        final(held).meta == old(held).meta,
        final(held).word_loan.is_none(),
        mp_held_entry_valid(shared.constant(), slot, slots, *final(cursor), *final(held), view, false),
    opens_invariants [shared.namespace()]
{
    let ghost key = shared.constant();
    let ghost g = cursor.head_tok@.gen_stamp;
    let ghost consumed = cursor.head_tok@.gen_consumed;
    let ghost meta = cursor.gen_receipt.1@.1;
    let ghost slot_idx = meta.key.index(consumed);
    let tracked word_pt = held.word_loan.tracked_take();
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => mp_parts => {
        let tracked mut state = LiveState::unpack(mp_parts);
        let ghost prior_state = state;
        open_mp_consumer_gen(key, &state, cursor);
        if !state.generations.contains_key(g) {
            assert(!cursor.head_tok@.word_loaned);
            assert(false);
        }
        let tracked mut entry = GenEntry::unpack(state.generations.tracked_remove(g));
        let tracked mut life = Life::unpack(entry.life.tracked_take(), entry.instance.clone());
        let ghost before_life = life;
        let ghost lp = entry.link_point@;
        let ghost full = life.with_link_word(lp);
        assert(full.valid());
        life.reader.agree(&cursor.reader);
        full.key.index_is_mod(consumed);
        assert(lp.is_some() ==> consumed < life.frozen.unwrap()) by {
            if lp.is_some() {
                let ghost fr = life.frozen.unwrap();
                assert(full.marks.contains_key(consumed) && full.state(consumed) is Loaned);
                assert(full.end == fr + 1);
                if consumed >= fr {
                    assert(consumed == fr);
                    assert(full.state(fr).at_link());
                    assert(false);
                }
            }
        };
        assert(life.loaned_word == Some((slot_idx, word_pt))) by {
            assert(life.loaned_word.is_some());
            assert(life.loaned_word.unwrap().0 == slot_idx);
            let ghost pt_loan = life.loaned_word.unwrap().1;
            assert((S::spsc_claim_history())(pt_loan) == (S::spsc_claim_history())(word_pt));
            S::claim_history_injective(pt_loan, word_pt);
        };
        life.restore_front_word_with_link(&cursor.reader, lp, word_pt);
        let ghost after_life = life;
        entry.life = Some(life.pack());
        let tracked ep = entry.pack();
        state.generations.tracked_insert(g, ep);
        assert(state.generations =~= prior_state.generations.insert(g, ep));
        assert(after_life.with_link_word(lp).all_points() =~= before_life.with_link_word(lp).all_points());
        commit_word_loan_toggle(
            key, prior_state, &mut state, &mut cursor.head_tok,
            g, before_life, after_life, false, None,
        );
        mp_parts = state.pack();
    });
    if !S::spsc_needs_word_loan() {
        ThreadView::contains_trans(view, held.meta.seen, held.meta.msg.message);
        S::front_readable_matches_implies_valid(
            slot, held.readable, held.meta.point, held.meta.msg, held.meta.item, None, view,
        );
    }
}

/// Retires an already-taken live-MP front slot after `Sink::push` accepts, with zero runtime
/// instructions, advancing `cursor.head_tok@.gen_consumed` and returning the authenticated `PubReceipt`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn retire_mp_transfer<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked cursor: &mut ConsumerCursor<T, S>,
    tracked taken: UnifiedMpTaken<T, S, Chunk<T, S>>,
    tracked credit: OpenInvariantCredit,
    slot: &S,
    slots: Seq<S>,
    view: ThreadView,
) -> (tracked receipt: PubReceipt<T>)
    requires
        mp_taken_entry_valid(shared.constant(), slot, slots, *old(cursor), taken, taken.meta.item, view),
    ensures
        receipt == taken.meta.receipt,
        view.contains(receipt.1@.4),
        observations::pub_issued(receipt, shared.constant().pub_log),
        receipt.1@.0 == old(cursor).head_tok@.gen_consumed,
        receipt.1@.1 == old(cursor).head_tok@.gen_stamp,
        receipt.1@.3 == taken.meta.item,
        final(cursor).head_tok.id() == shared.constant().consumer_id,
        final(cursor).head_tok@.head_tip == old(cursor).head_tok@.head_tip,
        final(cursor).head_tok@.head_pos == old(cursor).head_tok@.head_pos,
        final(cursor).head_tok@.head_view == old(cursor).head_tok@.head_view,
        final(cursor).head_tok@.gen_stamp == old(cursor).head_tok@.gen_stamp,
        final(cursor).head_tok@.gen_consumed == old(cursor).head_tok@.gen_consumed + 1,
        final(cursor).head_tok@.gen_cover_view == view,
        !final(cursor).head_tok@.word_loaned,
        final(cursor).head_tok@.word_loan_hist.is_none(),
        final(cursor).gen_receipt == old(cursor).gen_receipt,
        final(cursor).share == old(cursor).share,
        final(cursor).entry == old(cursor).entry,
        final(cursor).give == old(cursor).give,
        final(cursor).head_chunk == old(cursor).head_chunk,
        final(cursor).reader.id() == old(cursor).reader.id(),
        final(cursor).reader@.consumed == old(cursor).head_tok@.gen_consumed + 1,
        final(cursor).reader@.hold == Hold::Free,
        final(cursor).reader@.floor == old(cursor).reader@.floor,
        forall |i: usize| i < shared.constant().slots
            && #[trigger] final(cursor).head_tok@.gen_vacated.contains_key(i)
            ==> (view.contains(final(cursor).head_tok@.gen_vacated[i].seen)
                || (old(cursor).head_tok@.gen_vacated.contains_key(i)
                    && final(cursor).head_tok@.gen_vacated[i] == old(cursor).head_tok@.gen_vacated[i])),
    opens_invariants [shared.namespace()]
{
    let ghost key = shared.constant();
    let ghost g = cursor.head_tok@.gen_stamp;
    let ghost consumed = cursor.head_tok@.gen_consumed;
    let tracked UnifiedMpTaken { phantom: _, vacancy, meta } = taken;
    ThreadView::contains_trans(view, meta.seen, meta.receipt.1@.4);
    let tracked MpTakenMeta { share_guard, receipt, .. } = meta;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => mp_parts => {
        let tracked mut state = LiveState::unpack(mp_parts);
        let ghost prior_state = state;
        open_mp_consumer_gen(key, &state, cursor);
        if !state.generations.contains_key(g) {
            let tracked sn = StagedNext::unpack(state.staged_next.tracked_take());
            let tracked lf = Life::unpack(sn.life, sn.instance.clone());
            lf.reader.agree(&cursor.reader);
            assert(lf.hold() == Hold::Free);
            assert(false);
        }
        let tracked mut entry = GenEntry::unpack(state.generations.tracked_remove(g));
        let tracked mut life = Life::unpack(entry.life.tracked_take(), entry.instance.clone());
        let ghost before_life = life;
        let ghost lp = entry.link_point@;
        let ghost full = life.with_link_word(lp);
        assert(full.valid());
        life.reader.agree(&cursor.reader);
        assert(lp.is_some() ==> consumed < life.frozen.unwrap()) by {
            if lp.is_some() {
                let ghost fr = life.frozen.unwrap();
                assert(full.marks.contains_key(consumed) && full.state(consumed) is Taken);
                assert(full.end == fr + 1);
                if consumed >= fr {
                    assert(consumed == fr);
                    assert(full.state(fr).at_link());
                    assert(false);
                }
            }
        };
        assert(full.marks.contains_key(consumed) && full.state(consumed) is Taken);
        assert(before_life.floor.contains(before_life.marks[consumed]@.granted));
        ThreadView::contains_trans(view, before_life.floor, before_life.marks[consumed]@.granted);
        life.retire_with_link(lp, &mut cursor.reader, (vacancy, share_guard));
        let ghost after_life = life;
        entry.life = Some(life.pack());
        let tracked ep = entry.pack();
        state.generations.tracked_insert(g, ep);
        assert(state.generations =~= prior_state.generations.insert(g, ep));
        commit_retire_taken_slot(
            key, prior_state, &mut state, &mut cursor.head_tok,
            g, before_life, after_life, view,
        );
        fifo::delivered(key, prior_state, &state, &receipt, taken.meta.item);
        let ghost slot_idx = before_life.key.index(consumed);
        assert forall |i: usize| i < key.slots
            && #[trigger] cursor.head_tok@.gen_vacated.contains_key(i) implies
            (view.contains(cursor.head_tok@.gen_vacated[i].seen)
                || (old(cursor).head_tok@.gen_vacated.contains_key(i)
                    && cursor.head_tok@.gen_vacated[i] == old(cursor).head_tok@.gen_vacated[i])) by {
            if i == slot_idx {
                assert(cursor.head_tok@.gen_vacated[i].seen == before_life.floor);
                assert(view.contains(before_life.floor));
            }
        };
        mp_parts = state.pack();
    });
    receipt
}

/// Returns a loaned stationary bounded-MP front slot back to `Published` with zero runtime
/// instructions, restoring `!reader@.loaned()`.
pub(in crate::queues) proof fn give_back_bmp_held<T, S: SlotStorage<T>>(
    tracked acc: &BoundedMpAccess<T, S>,
    tracked reader: &mut PhysicalReader,
    tracked held: UnifiedBmpHeld<T, S, Chunk<T, S>>,
    tracked view: &mut ViewSeen,
    tracked credit: OpenInvariantCredit,
    slot: &S,
    slots: Seq<S>,
)
    requires
        !S::spsc_needs_word_loan(),
        <Chunk<T, S> as UnifiedConsumerWindow<T, S>>::bmp_held_valid(
            Some(acc.key()), acc, slot, slots, *old(reader), held, old(view)@,
        ),
    ensures
        final(view)@.contains(old(view)@),
        final(reader).id() == old(reader).id(),
        !final(reader)@.parked,
        !final(reader)@.claimed(),
        !final(reader)@.loaned(),
        !final(reader)@.taken,
        final(reader)@.ticket == old(reader)@.ticket,
        final(reader)@.published == old(reader)@.published,
        final(reader)@.seen == final(view)@,
    opens_invariants [acc.namespace()]
{
    acc.expose_key();
    let tracked UnifiedBmpHeld { phantom: _, readable, meta } = held;
    let tracked BmpLoanMeta { index, point, msg, occ, loan_snap, .. } = meta;
    let ghost before = view@;
    let tracked new_parts = S::readable_to_bmp_parts(
        slots, index, readable, point, msg, occ.value, view,
    );
    ThreadView::contains_trans(view@, before, reader@.seen);
    let tracked inv = acc.inner_invariant();
    open_atomic_invariant_in_proof!(credit => inv.inner() => bmp_opt => {
        let tracked state = bmp_opt.tracked_unwrap();
        let tracked next_state = acc.give_back_loaned(
            state, reader, &loan_snap, occ, new_parts, view@,
        );
        bmp_opt = Some(next_state);
    });
}

} // verus!
