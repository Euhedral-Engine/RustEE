// verus: proven
//! Invariant-preserving transitions for `LiveShared<T, S>`:
//! ordinary multi-round claims, epoch renewal, freeze + resize handoff, staging,
//! epoch install, reopen with resizer's first slot, and consumer head publication.

use super::coherence::{
    claim_keeps, epoch_append_keeps, frozen_append_keeps, seen_by, tip_sees_install,
    unfrozen_append_keeps,
};
use super::custody::{ChunkGenerations, release_update_facts, resizing_is_set, update_facts};
use super::cycle_budget::CycleBudgetTok;
use super::head_cover::{
    head_covered_live_after_epoch_install, head_covered_live_after_epoch_renew,
    head_covered_live_after_tail_write, head_covered_live_at, head_live_append_keeps,
    view_covers_tail, view_covers_tail_after_epoch_install, view_covers_tail_after_epoch_renew,
    view_covers_tail_after_tail_write, view_covers_tail_from_install,
    view_covers_tail_from_message, view_covers_tail_monotonic, view_covers_tail_seen,
};
use super::live::{
    ConsumerCursor, ConsumerGenStart, ConsumerHeadState, ConsumerHeadTok, CycleObserver,
    FreezeCustody, FrozenLinkHandoff, GenEntry, GenEntryParts, GenFixed, HeadRead, LiveBatch,
    LiveGenReceipt, LiveGrant, LiveKey, LiveLease, LiveRecord, LiveSample, LiveSlots, LiveState,
    LiveVacancy, LiveWitness, ResizePhase, ResizePhaseTok, active_gen_valid, consumer_valid,
    cycle_valid, epoch_authorizes_next_claim, epoch_reuse_valid, gen_entry_valid,
    gen_entry_valid_fields, gen_fixed_map, gen_intervals_valid, head_carries_vacated, live_inv,
    logs_valid, observer_valid, phase_valid, pub_valid, tail_views_monotone,
    tail_views_monotone_at, tail_views_valid, witness_id, words_valid,
};
use super::observations::{self, GenLog, StartBound, TailRead};
use super::{MpEpochHistory, MpTailHistory, ResizeClaim, TailReservation, tail_reservation};
use crate::queues::chunk::front_selection::Marker;
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::returned::Payload;
use crate::queues::chunk::successor::verus::exchange;
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::core::assembly::chunk_link::SlotRight as LinkSlotRight;
use crate::queues::queue_utils::{INCREMENT, RESIZING};
use crate::queues::sp_access::verus::{
    HeadRight, TicketEvidence, TicketObservation, ticket_observation,
};
use crate::queues::verus::chunk_window::SideRight;
use crate::queues::verus::growing_physical::life::{Hold, Life, PosState, Reader};
use crate::queues::verus::growing_physical::loan;
use crate::queues::verus::growing_physical::shares::{guarded_key, remaining};
use crate::queues::verus::growing_physical::tickets::TicketInstance;
use crate::queues::verus::sp_credit::{
    TICKET_PERIOD, one_ticket_per_position, represents, sees_latest,
};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, UpdateData, group_view_history, store_insert_history, store_relaxed,
    store_release, update_success,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use std::ptr;
use std::sync::atomic::Ordering;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod;
use vstd::arithmetic::div_mod::lemma_mod_multiples_vanish;
use vstd::arithmetic::power2::lemma_pow2_adds;
use vstd::arithmetic::power2::lemma_pow2_pos;
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;
use vstd::tokens::CountToken;
use vstd::wrapping::i64_specs::wrapping_add;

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
    ticket_observation,
};

proof fn open_active_gen_key<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    generation: nat,
)
    requires
        live_inv(key, prior_state),
        generation == prior_state.ledger@.generation_at(prior_state.tails@.tip()),
    ensures
        prior_state.generations.contains_key(generation),
        ({
            let eg = GenEntry::from_parts(prior_state.generations[generation]);
            let meta = eg.fixed@;
            let active = Life::from_parts(eg.life);
            &&& 0 < meta.key.slots() <= usize::MAX
            &&& meta.key.slots() == key.slots
            &&& meta.key.slots() == meta.owner.1@.chunk_value().slot_values().len()
            &&& active.key == guarded_key(meta.key, meta.owner, meta.share_id)
            &&& forall |i: usize| i < meta.key.slots() ==>
                #[trigger] meta.key.cells[i as int] == S::physical_cell(meta.owner.1@.chunk_value().slot_values()[i as int])
        }),
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    assert(active_gen_valid(key, prior_state));
    assert(gen_entry_valid(key, prior_state, generation));
}

/// Claims `[life.end .. end)` across arbitrary wrap-around rounds using `epoch_authorizes_next_claim`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn take_live_interval<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked ledger: &ChunkGenerations<T, S>,
    tracked winner: &TailReservation,
    generation: nat,
    meta: GenFixed<T, S>,
    credit: nat,
    gen_map: Map<nat, GenFixed<T, S>>,
    tracked gen_log: &mut GenLog<GenFixed<T, S>>,
    tracked gen_log_inst: &TicketInstance,
    tracked life: &mut LiveSlots<T, S>,
    tracked seen: ViewSeen,
    end: int,
) -> (tracked out: Map<int, LiveGrant<T, S>>)
    requires
        live_inv(key, prior_state),
        prior_state.tail.hist().value(prior_state.tails@.tip()) & RESIZING == 0,
        generation == prior_state.ledger@.generation_at(prior_state.tails@.tip()),
        meta == GenEntry::from_parts(prior_state.generations[generation]).fixed@,
        ({
            let active = Life::from_parts(GenEntry::from_parts(prior_state.generations[generation]).life);
            &&& old(life).valid()
            &&& old(life).key == active.key
            &&& old(life).instance == active.instance
            &&& old(life).consumed == active.consumed
            &&& old(life).vacated == active.vacated
            &&& old(life).points == active.points
            &&& old(life).empties == active.empties
            &&& old(life).floor == active.floor
            &&& old(life).frozen.is_none()
            &&& active.end <= old(life).end <= end
            &&& prior_state.epochs@.positions().contains_key(credit)
            &&& 2 * end <= prior_state.epochs@.positions()[credit]
            &&& seen@.contains(prior_state.epoch.hist().thread_view(credit))
            &&& seen@.contains(meta.key.initial)
        }),
        ledger.tail() == winner.interval().0,
        ledger.has_tail(winner.interval().1),
        ledger.generation_at(winner.interval().1) == generation,
        ledger.knows(generation),
        ledger.identity(generation) == meta.owner.1@,
        winner.interval().2 <= 2 * old(life).end,
        2 * end == winner.interval().3,
        *gen_log_inst == key.gen_log,
        observations::gen_recorded(*old(gen_log), *gen_log_inst, gen_map),
        gen_map.contains_key(generation),
        gen_map[generation] == meta,
    ensures
        observations::gen_recorded(*final(gen_log), *gen_log_inst, gen_map),
        final(life).valid(),
        final(life).key == old(life).key,
        final(life).instance == old(life).instance,
        final(life).consumed == old(life).consumed,
        final(life).end == end,
        final(life).frozen.is_none(),
        final(life).points == old(life).points,
        final(life).empties == old(life).empties,
        final(life).messages == old(life).messages,
        final(life).vacated == old(life).vacated,
        final(life).floor == old(life).floor,
        final(life).link_view == old(life).link_view,
        final(life).reader@ == old(life).reader@,
        final(life).records == old(life).records,
        forall |p: int| #[trigger] old(life).marks.contains_key(p) ==> final(life).marks.contains_key(p) && final(life).marks[p] == old(life).marks[p],
        forall |p: int| old(life).end <= p < end ==> #[trigger] final(life).marks.contains_key(p),
        forall |p: int| #![trigger final(life).marks[p]] old(life).end <= p < end ==>
            final(life).marks[p]@.granted == seen@
            && final(life).state(p) is Claimed,
        forall |p: int| #[trigger] out.contains_key(p) <==> old(life).end <= p < end,
        forall |p: int| #[trigger] out.contains_key(p) ==> key.grant_ok(*winner, generation, meta, p, out[p], seen@),
    decreases end - old(life).end,
{
    if life.end == end {
        return Map::tracked_empty();
    }
    let p = life.end;
    open_active_gen_key(key, prior_state, generation);
    epoch_authorizes_next_claim(key, prior_state, *life, credit, seen@);
    meta.key.index_is_mod(p);
    assert(0 <= p % meta.key.slots() < meta.key.slots()) by (nonlinear_arith)
        requires meta.key.slots() > 0;
    let tracked (slot_grant, vac) = ledger.claim_live_slot(
        winner, generation, meta.owner, life, meta.key, meta.share_id, seen,
    );
    let ghost mid_marks = life.marks;
    assert(mid_marks.contains_key(p) && mid_marks[p]@.granted == seen@ && mid_marks[p]@.state is Claimed);
    let tracked receipt = observations::register_gen(gen_log, gen_log_inst, gen_map, generation, meta);
    let tracked mut rest = take_live_interval(
        key, prior_state, ledger, winner, generation, meta, credit, gen_map,
        gen_log, gen_log_inst, life, seen, end,
    );
    assert forall |q: int| #[trigger] old(life).marks.contains_key(q) implies
        life.marks.contains_key(q) && life.marks[q] == old(life).marks[q] by {
        assert(mid_marks.contains_key(q));
        assert(mid_marks[q] == old(life).marks[q]);
    };
    assert(life.marks.contains_key(p) && life.marks[p] == mid_marks[p]);
    assert forall |q: int| old(life).end <= q < end implies #[trigger] life.marks.contains_key(q) by {
        if q == p {
            assert(life.marks[p] == mid_marks[p]);
        } else {
            assert(p + 1 <= q < end);
            assert(life.marks.contains_key(q));
        }
    };
    assert forall |q: int| #![trigger life.marks[q]] old(life).end <= q < end implies
        life.marks[q]@.granted == seen@
        && life.state(q) is Claimed by {
        if q == p {
            assert(life.marks[p] == mid_marks[p]);
            assert(life.marks[p]@.state is Claimed);
        } else {
            assert(p + 1 <= q < end);
            let _m = life.marks[q];
            assert(life.marks[q]@.granted == seen@ && life.state(q) is Claimed);
        }
    };
    rest.tracked_insert(p, (slot_grant, vac, receipt));
    rest
}

#[verifier::spinoff_prover]
proof fn commit_claim_gen_entries<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    state: LiveState<T, S>,
    g: nat,
    old_life: LiveSlots<T, S>,
    life: LiveSlots<T, S>,
    next: i64,
    write_stamp: nat,
    store_view: ThreadView,
    seen_view: ThreadView,
    end_pos: int,
)
    requires
        live_inv(key, prior_state),
        g == prior_state.ledger@.generation_at(prior_state.tails@.tip()),
        write_stamp == prior_state.tails@.tip() + 1,
        state.tail.hist().is_max_timestamp(write_stamp),
        state.tails@.valid(state.tail),
        state.tails@.tip() == write_stamp,
        state.tails@.positions() == prior_state.tails@.positions().insert(write_stamp, end_pos),
        store_insert_history(prior_state.tail, state.tail, next, write_stamp, store_view),
        state.tail.hist().value(write_stamp) & RESIZING == 0,
        state.tail.get_timestamp(store_view) matches Some(tf) && write_stamp <= tf,
        super::coherence::coherent(state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int),
        seen_view.contains(store_view),
        state.epoch == prior_state.epoch,
        state.epochs == prior_state.epochs,
        state.consumer_auth@.gen_stamp == prior_state.consumer_auth@.gen_stamp,
        state.ledger@.generation_at(write_stamp) == g,
        forall |gx: nat| prior_state.ledger@.knows(gx) ==>
            #[trigger] state.ledger@.knows(gx) && state.ledger@.identity(gx) == prior_state.ledger@.identity(gx),
        forall |s: nat| prior_state.ledger@.has_tail(s) ==>
            #[trigger] state.ledger@.has_tail(s) && state.ledger@.generation_at(s) == prior_state.ledger@.generation_at(s),
        state.generations.dom() =~= prior_state.generations.dom(),
        forall |gx: nat| prior_state.generations.contains_key(gx) && gx != g ==>
            #[trigger] state.generations[gx] == prior_state.generations[gx],
        ({
            let eg_before = GenEntry::from_parts(prior_state.generations[g]);
            let eg_after = GenEntry::from_parts(state.generations[g]);
            &&& old_life == Life::from_parts(eg_before.life)
            &&& life == Life::from_parts(eg_after.life)
            &&& eg_after.fixed == eg_before.fixed
            &&& eg_after.instance == eg_before.instance
            &&& eg_after.link_point == eg_before.link_point
            &&& eg_after.link_word == eg_before.link_word
            &&& eg_after.successor == eg_before.successor
            &&& eg_after.consumer_start == eg_before.consumer_start
            &&& eg_after.link_handoff == eg_before.link_handoff
        }),
        life.valid(),
        life.loaned_word.is_none(),
        life.key == old_life.key,
        life.instance == old_life.instance,
        life.end == end_pos / 2,
        end_pos % 2 == 0,
        life.frozen.is_none(),
        seen_view.contains(GenEntry::from_parts(prior_state.generations[g]).fixed@.key.initial),
        forall |p: int| #[trigger] old_life.marks.contains_key(p) ==>
            life.marks.contains_key(p) && life.marks[p] == old_life.marks[p],
        forall |p: int| #[trigger] life.marks.contains_key(p) && !old_life.marks.contains_key(p) ==>
            old_life.end <= p < end_pos / 2 && life.marks[p]@.granted == seen_view,
    ensures
        forall |gx: nat| #[trigger] state.generations.contains_key(gx) ==> gen_entry_valid(key, state, gx),
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    let ghost prior_tail = prior_state.tail;
    let ghost prior_tails = prior_state.tails@;
    let ghost progress = state.tails@;
    let ghost ledger = state.ledger@;
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, state, gx) by {
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
        let eg_after = GenEntry::from_parts(state.generations[gx]);
        let eg_before = GenEntry::from_parts(prior_state.generations[gx]);
        let f = eg_after.fixed@;
        let l_after = Life::from_parts(eg_after.life);
        let l_before = Life::from_parts(eg_before.life);
        assert(ledger.knows(gx));
        assert(ledger.has_tail(f.born_tail_stamp));
        prior_tails.positions_cover(prior_tail);
        assert(prior_tail.hist().contains_timestamp(f.born_tail_stamp));
        assert(f.born_tail_stamp != write_stamp);
        assert forall |p: int| #[trigger] l_after.marks.contains_key(p) && Some(p) != l_after.frozen implies {
            &&& l_after.marks[p]@.granted.contains(f.key.initial)
            &&& exists |t: nat| #[trigger] progress.positions().contains_key(t)
                && 2 * (p + 1) <= progress.positions()[t]
                && view_covers_tail(
                    progress, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                    l_after.marks[p]@.granted, t,
                )
        } by {
            if gx != g || l_before.marks.contains_key(p) {
                assert(l_before.marks.contains_key(p));
                assert(l_after.marks[p] == l_before.marks[p]);
                let t = choose |t: nat| #[trigger] prior_tails.positions().contains_key(t)
                    && 2 * (p + 1) <= prior_tails.positions()[t]
                    && view_covers_tail(
                        prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int,
                        l_before.marks[p]@.granted, t,
                    );
                view_covers_tail_after_tail_write(
                    prior_tails, prior_tail, progress, state.tail, state.epochs@, state.epoch,
                    key.words.window() as int, l_before.marks[p]@.granted, t,
                    next, write_stamp, store_view, end_pos,
                );
                assert(progress.positions().contains_key(t));
            } else {
                assert(old_life.end <= p < end_pos / 2);
                assert(l_after.marks[p]@.granted == seen_view);
                assert(2 * (p + 1) <= end_pos == progress.positions()[write_stamp]);
                assert(seen_view.contains(store_view));
                view_covers_tail_from_message(
                    progress, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                    seen_view, write_stamp,
                );
                assert(progress.positions().contains_key(write_stamp));
            }
        };
        if eg_after.link_handoff.is_some() {
            let lh = eg_after.link_handoff.unwrap().value();
            assert(prior_tail.hist().contains_timestamp(lh.freeze_stamp));
            assert(lh.freeze_stamp != write_stamp);
            assert(prior_tail.hist().contains_timestamp((lh.freeze_stamp - 1) as nat));
            assert((lh.freeze_stamp - 1) as nat != write_stamp);
            let next_f = GenEntry::from_parts(prior_state.generations[lh.next_gen]).fixed@;
            assert(prior_tail.hist().contains_timestamp(next_f.born_tail_stamp));
            assert(next_f.born_tail_stamp != write_stamp);
        }
    };
}

/// Commits a successful ordinary claim CAS inside `mp_claim_shared`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_claim<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked progress: MpTailHistory,
    tracked winner: TailReservation,
    tracked budget: &mut CycleBudgetTok,
    tracked sample: LiveSample<T, S>,
    tracked obs: &CycleObserver,
    tracked witness: &mut LiveWitness<T, S>,
    tracked seen: ViewSeen,
    call_start_view: ThreadView,
    before: ThreadView,
    current: i64,
    next: i64,
    count: i64,
    event: UpdateData,
) -> (tracked out: (LiveBatch<T, S>, StartBound, TailRead))
    requires
        live_inv(key, prior_state),
        *old(state) == (LiveState { tail: old(state).tail, ..prior_state }),
        key.observer == witness_id(*old(witness)),
        old(witness).is_some() ==> prior_state.auth.unwrap()@ == old(witness).unwrap()@,
        before.contains(call_start_view),
        call_start_view.contains(key.base),
        key.observer_ready(*obs, before),
        key.sample_ready(sample, *obs, before),
        current == sample.tail.1@.0.observation().ticket,
        current & RESIZING == 0,
        0 < count, count % 2 == 0,
        next == wrapping_add(current, count),
        next & RESIZING == 0,
        old(budget).instance_id() == key.cycle.id(),
        old(budget).count() >= count as nat,
        event.load_timestamp == sample.tail.1@.0.observation().stamp,
        prior_state.tail.hist().is_max_timestamp(event.load_timestamp),
        old(state).tail.hist().is_max_timestamp(event.load_timestamp + 1),
        prior_state.tails@.tip() == event.load_timestamp,
        progress.valid(old(state).tail),
        progress.tip() == event.load_timestamp + 1,
        progress.positions() == prior_state.tails@.positions().insert(progress.tip(), sample.tail.1@.1 + count),
        sample.tail.1@.1 + count <= sample.epoch.1@.1,
        winner.interval() == (key.words.tail(), event.load_timestamp + 1, sample.tail.1@.1, sample.tail.1@.1 + count),
        update_success(prior_state.tail, old(state).tail, before, seen@, current, next, Ordering::AcqRel, event),
    ensures
        live_inv(key, *final(state)),
        final(state).tail == old(state).tail,
        final(state).tails@ == progress,
        final(state).epoch == prior_state.epoch,
        final(state).epochs == prior_state.epochs,
        final(state).chunk_word == prior_state.chunk_word,
        final(state).head == prior_state.head,
        witness_id(*final(witness)) == witness_id(*old(witness)),
        final(budget).instance_id() == key.cycle.id(),
        final(budget).count() == old(budget).count() - count as nat,
        out.0.0 == winner,
        out.0.1@ == prior_state.ledger@.generation_at(prior_state.tails@.tip()),
        key.batch_ok(out.0, sample.chunk.1@.1, sample.tail.1@.1, count as int, seen@),
        observations::start_bound_issued(out.1, key.start_bounds),
        out.1.1@ == (call_start_view, event.load_timestamp, sample.tail.1@.1),
        observations::issued(out.2, key.tail_reads),
        out.2.1@.0.observation().ticket == next,
        out.2.1@.0.observation().ticket & RESIZING == 0,
        out.2.1@.0.observation().seen == seen@,
        out.2.1@.1 == sample.tail.1@.1 + count,
        old(witness).is_some() ==> final(witness).unwrap()@ == final(state).snapshot(key),
{
    reveal(live_inv);
    let ghost prior_tail = prior_state.tail;
    let ghost prior_tails = prior_state.tails@;
    let ghost chunk_pt = prior_state.chunk_pt(key);
    let ghost head = HeadRight::from_parts(prior_state.head);
    let ghost tail_stamp = event.load_timestamp;
    let ghost write_stamp = tail_stamp + 1;
    let ghost start_pos = sample.tail.1@.1;
    let ghost end_pos = start_pos + count;
    let ghost epoch_stamp = sample.epoch.1@.0.observation().stamp;
    let ghost g = prior_state.ledger@.generation_at(tail_stamp);

    ThreadView::contains_trans(before, sample.chunk.1@.2, sample.tail.1@.0.observation().seen);
    observations::authenticate_word(
        &state.tail_reads, &state.tail_reads_inst, &sample.tail, prior_tail, prior_tails.positions(), before,
    );
    observations::authenticate_word(
        &state.epoch_reads, &state.epoch_reads_inst, &sample.epoch, state.epoch, state.epochs@.positions(), before,
    );
    observations::authenticate_chunk(
        &state.chunk_reads, &state.chunk_reads_inst, &sample.chunk, chunk_pt,
    );
    update_facts(prior_tail, state.tail, before, seen@, current, next, event);
    ThreadView::contains_trans(seen@, event.intermediate_thread_view, before);
    ThreadView::contains_trans(event.store_message_view, seen@, before);
    state.tail.get_timestamp_monotonic(seen@, event.store_message_view);
    assert(prior_tail.hist().value(tail_stamp) == current);
    assert(prior_tail.hist().thread_view(tail_stamp) == event.load_message_view);
    assert(seen@.contains(event.load_message_view));

    let tracked spent = budget.split(count as nat);
    state.cycle_inst.spend_tail(count as nat, &mut state.cycle_tail, spent);

    claim_keeps(
        prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int,
        progress, state.tail, before, seen@, current, next, event, sample.epoch.1@.0, end_pos,
    );
    head_covered_live_after_tail_write(
        prior_tails, prior_tail, progress, state.tail, state.epochs@, state.epoch,
        key.words.window() as int, head, next, write_stamp, event.store_message_view, end_pos,
    );
    observations::preserve_word(
        state.tail_reads, state.tail_reads_inst, prior_tail, prior_tails.positions(),
        state.tail, progress.positions(), next, write_stamp, event.store_message_view, end_pos,
    );
    observations::preserve_start_bound(
        state.start_bounds, state.start_bounds_inst, prior_tail, prior_tails.positions(),
        state.tail, progress.positions(), next, write_stamp, event.store_message_view, end_pos,
    );

    let tracked mut ledger = ChunkGenerations::unpack_ledger(state.ledger);
    let ghost chunk_before = sample.chunk.1@.2;
    ThreadView::contains_trans(chunk_before, sample.tail.1@.0.observation().seen, sample.tail.1@.0.observation().message);
    ThreadView::contains_trans(chunk_before, sample.tail.1@.0.observation().seen, key.base);
    ThreadView::contains_trans(chunk_before, key.base, ledger.base());
    ledger.sampled_generation(chunk_pt, prior_tail, tail_stamp, chunk_before, sample.chunk.1@.0, sample.chunk.1@.1);
    assert(sample.chunk.1@.0 == g);
    let ghost prior_eg = GenEntry::from_parts(prior_state.generations[g]);
    let ghost prior_meta = prior_eg.fixed@;
    assert(prior_eg.instance == prior_meta.instance
        && Life::from_parts(prior_eg.life).instance == prior_meta.instance
        && Life::from_parts(prior_eg.life).key == guarded_key(prior_meta.key, prior_meta.owner, prior_meta.share_id)
        && Life::from_parts(prior_eg.life).valid()
        && Life::from_parts(prior_eg.life).loaned_word.is_none()
        && prior_meta.owner.1@ == ledger.identity(g)
        && prior_meta.owner.1@.binds(prior_meta.pointer)
        && prior_meta.owner.1@.chunk_value().slot_values().len() == key.slots
        && (key.words.bounded() ==> prior_meta.owner.0.is_none())
        && (!key.words.bounded() ==> prior_meta.owner.0 == Some(prior_meta.owner.1@))
        && S::accepts(prior_meta.key, prior_meta.owner.1@.chunk_value().slot_values())
        && prior_meta.key.slots() == key.slots
        && prior_meta.instance.id() == prior_meta.key.registry
        && (g == key.first_gen ==> key.base.contains(prior_meta.key.initial))
    ) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior_state, g));
    };
    assert(prior_meta.pointer == sample.chunk.1@.1) by {
        ledger.identity(g).binds_pointer(prior_meta.pointer);
        ledger.identity(g).binds_pointer(sample.chunk.1@.1);
    };
    ThreadView::contains_trans(seen@, before, chunk_before);
    ThreadView::contains_trans(seen@, chunk_before, ledger.identity(g).initialized_at());
    ledger.advance(chunk_pt, prior_tail, state.tail, before, seen@, current, next, event);
    assert(ledger.knows(g));
    assert(ledger.identity(g) == prior_state.ledger@.identity(g));

    let tracked entry_parts = state.generations.tracked_remove(g);
    let tracked GenEntry { fixed, instance: entry_inst, life: parts, link_point, link_word, successor, consumer_start, link_handoff } =
        GenEntry::unpack(entry_parts);
    let ghost meta = fixed@;
    let tracked mut life = Life::unpack(parts, entry_inst.clone());
    let ghost old_life = life;
    assert(meta == prior_meta);
    assert(meta.pointer == sample.chunk.1@.1);
    ThreadView::contains_trans(seen@, before, key.base);
    if g == key.first_gen {
        ThreadView::contains_trans(seen@, key.base, meta.key.initial);
    } else {
        assert(prior_tail.hist().thread_view(tail_stamp).contains(meta.key.initial)) by {
            reveal(tail_views_valid);
            assert(tail_views_valid(key, prior_tail, prior_tails, prior_state.ledger@, prior_state.generations));
        };
        ThreadView::contains_trans(seen@, event.load_message_view, meta.key.initial);
    }
    ThreadView::contains_trans(seen@, before, sample.epoch.1@.0.observation().seen);
    ThreadView::contains_trans(seen@, sample.epoch.1@.0.observation().seen, sample.epoch.1@.0.observation().message);
    assert(state.epoch.hist().thread_view(epoch_stamp) == sample.epoch.1@.0.observation().message);

    let ghost gen_map = gen_fixed_map(prior_state.generations);
    let tracked grants = take_live_interval(
        key, prior_state, &ledger, &winner, g, meta, epoch_stamp, gen_map,
        &mut state.gen_log, &state.gen_log_inst, &mut life, seen, end_pos / 2,
    );
    let tracked batch_inst = entry_inst.clone();
    let tracked new_entry = GenEntry {
        fixed, instance: entry_inst, life: life.pack(), link_point, link_word, successor, consumer_start, link_handoff,
    };
    state.generations.tracked_insert(g, new_entry.pack());
    state.tails = Ghost(progress);
    state.ledger = Ghost(ledger);

    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior_state.generations));
    if witness.is_some() {
        let ghost snap = state.snapshot(key);
        state.auth.tracked_borrow_mut().update(witness.tracked_borrow_mut(), snap);
    }

    assert(words_valid(key, *state)) by {
        prior_tails.positions_cover(prior_tail);
        assert(prior_tail.hist().contains_timestamp(key.first_tail_stamp));
        assert(key.first_tail_stamp != write_stamp);
        assert(ledger.has_tail(key.first_tail_stamp));
        assert(ledger.knows(key.first_gen));
        assert(state.tail.get_timestamp(event.store_message_view) matches Some(f) && write_stamp <= f);
        state.tail.get_timestamp_loc(prior_tail, key.base);
        assert forall |s: nat| #[trigger] progress.positions().contains_key(s) implies
            (state.tail.get_timestamp(state.tail.hist().thread_view(s)) matches Some(f) && s <= f) by {
            if s != write_stamp {
                assert(prior_tails.positions().contains_key(s));
                state.tail.get_timestamp_loc(prior_tail, prior_tail.hist().thread_view(s));
            }
        };
        reveal(tail_views_monotone);
        assert forall |s1: nat, s2: nat|
            #[trigger] progress.positions().contains_key(s1)
            && #[trigger] progress.positions().contains_key(s2)
            && s1 <= s2
            implies state.tail.hist().thread_view(s2).contains(state.tail.hist().thread_view(s1)) by {
            if s2 != write_stamp {
                assert(prior_tails.positions().contains_key(s2));
                assert(prior_tail.hist().contains_timestamp(s2));
                assert(s2 <= tail_stamp);
                assert(s1 != write_stamp);
                assert(prior_tails.positions().contains_key(s1) && prior_tails.positions().contains_key(s2));
            } else if s1 == write_stamp {
                ThreadView::contains_refl(event.store_message_view);
            } else {
                assert(prior_tails.positions().contains_key(s1));
                assert(s1 <= tail_stamp);
                assert(prior_tail.hist().thread_view(tail_stamp).contains(prior_tail.hist().thread_view(s1)));
                ThreadView::contains_trans(event.store_message_view, event.load_message_view, prior_tail.hist().thread_view(s1));
            }
        };
    };
    assert(phase_valid(key, *state)) by {
        if !key.words.bounded() {
            if !key.base.contains(state.take.unwrap()@.view) {
                assert(prior_tail.hist().thread_view(tail_stamp).contains(state.take.unwrap()@.view));
                ThreadView::contains_trans(event.store_message_view, event.load_message_view, state.take.unwrap()@.view);
            }
        }
    };
    assert(consumer_valid(key, *state)) by {
        view_covers_tail_seen(
            prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int,
            state.consumer_auth@.gen_cover_view, state.consumer_auth@.gen_cover_stamp,
        );
        prior_tails.positions_cover(prior_tail);
        assert(prior_tail.hist().contains_timestamp(state.consumer_auth@.gen_cover_stamp));
        assert(state.consumer_auth@.gen_cover_stamp != write_stamp);
        view_covers_tail_after_tail_write(
            prior_tails, prior_tail, progress, state.tail, state.epochs@, state.epoch,
            key.words.window() as int, state.consumer_auth@.gen_cover_view,
            state.consumer_auth@.gen_cover_stamp, next, write_stamp, event.store_message_view, end_pos,
        );
    };
    commit_claim_gen_entries(
        key, prior_state, *state, g, old_life, life, next, write_stamp,
        event.store_message_view, seen@, end_pos,
    );
    assert(gen_intervals_valid(state.generations)) by {
        reveal(gen_intervals_valid);
        assert forall |g1: nat, g2: nat|
            #[trigger] state.generations.contains_key(g1)
            && #[trigger] state.generations.contains_key(g2)
            && g1 < g2 implies {
            let e1 = GenEntry::from_parts(state.generations[g1]);
            let l1 = Life::from_parts(e1.life);
            let f2 = GenEntry::from_parts(state.generations[g2]).fixed@;
            &&& l1.frozen matches Some(fr)
            &&& l1.key.first < fr <= f2.key.first
            &&& l1.end == fr + 1
            &&& (e1.link_handoff matches Some(lh) ==> lh.value().next_gen <= g2)
        } by {
            assert(prior_state.generations.contains_key(g1) && prior_state.generations.contains_key(g2));
            assert(g2 <= g) by {
                reveal(gen_entry_valid_fields);
                assert(gen_entry_valid(key, prior_state, g2));
            };
            assert(g1 != g);
            assert(state.generations[g1] == prior_state.generations[g1]);
            assert(gen_intervals_valid(prior_state.generations));
        };
    };
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value())) by {
        reveal(pub_valid);
        assert forall |p: int| #[trigger] state.pub_table@.contains_key(p) implies {
            let (gp, mid, it, pv) = state.pub_table@[p];
            &&& 0 <= p
            &&& state.pub_slots_map.value().contains_key(p)
            &&& state.pub_slots_map.value()[p] == (gp, mid)
            &&& state.generations.contains_key(gp)
            &&& ({
                let eg = GenEntry::from_parts(state.generations[gp]);
                let l = Life::from_parts(eg.life);
                let slot = eg.fixed@.key.index(p);
                &&& eg.fixed@.key.first <= p < l.end
                &&& (l.frozen matches Some(fr) ==> p < fr)
                &&& l.marks.contains_key(p)
                &&& l.marks[p].id() == mid
                &&& pv.contains(l.marks[p]@.granted)
                &&& !(l.state(p) is Claimed)
                &&& (l.records.contains_key(p) ==> S::item(l.records[p].0) == it)
                &&& (l.state(p) is Published ==> {
                    let full = l.with_link_word(eg.link_point@);
                    &&& full.messages[slot] matches Some(msg)
                    &&& full.points[slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f
                })
            })
        } by {
            assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
            let (gp, _, _, _) = state.pub_table@[p];
            if gp == g {
                assert(old_life.marks.contains_key(p));
                assert(life.marks[p] == old_life.marks[p]);
            }
        };
    };
    assert(active_gen_valid(key, *state));
    assert(tail_views_valid(key, state.tail, progress, ledger, state.generations)) by {
        reveal(tail_views_valid);
        assert(tail_views_valid(key, prior_tail, prior_tails, prior_state.ledger@, prior_state.generations));
        assert forall |s: nat| #[trigger] progress.positions().contains_key(s)
            && state.tail.hist().value(s) & RESIZING == 0 implies {
            let gs = ledger.generation_at(s);
            let eg = GenEntry::from_parts(state.generations[gs]);
            &&& ledger.has_tail(s)
            &&& state.generations.contains_key(gs)
            &&& (gs == key.first_gen || state.tail.hist().thread_view(s).contains(eg.fixed@.key.initial))
            &&& (gs == key.first_gen || eg.successor.is_none()
                || (eg.successor.unwrap().get_timestamp(state.tail.hist().thread_view(s)) matches Some(f)
                    && eg.fixed@.successor_empty <= f))
        } by {
            if s != write_stamp {
                assert(prior_tails.positions().contains_key(s));
                assert(ledger.has_tail(s));
                assert(state.tail.hist().value(s) == prior_tail.hist().value(s));
                assert(state.tail.hist().thread_view(s) == prior_tail.hist().thread_view(s));
                let gs = ledger.generation_at(s);
                assert(GenEntry::from_parts(state.generations[gs]).fixed == GenEntry::from_parts(prior_state.generations[gs]).fixed);
                assert(GenEntry::from_parts(state.generations[gs]).successor == GenEntry::from_parts(prior_state.generations[gs]).successor);
            } else {
                assert(ledger.generation_at(write_stamp) == g);
                if g != key.first_gen {
                    assert(prior_tail.hist().thread_view(tail_stamp).contains(meta.key.initial));
                    ThreadView::contains_trans(event.store_message_view, event.load_message_view, meta.key.initial);
                    let eg = GenEntry::from_parts(state.generations[g]);
                    if eg.successor.is_some() {
                        eg.successor.unwrap().get_timestamp_monotonic(event.store_message_view, event.load_message_view);
                    }
                }
            }
        };
    };
    assert(epoch_reuse_valid(key, *state));
    let ghost end_ev = TicketEvidence { observation: TicketObservation {
        word: key.words.tail(), ticket: next, stamp: write_stamp,
        message: event.store_message_view, seen: seen@,
    } };
    assert(state.tail.hist().get(write_stamp) == Some((next, event.store_message_view)));
    assert(end_ev.recorded(state.tail, seen@));
    let tracked end_read = observations::register_word(
        &mut state.tail_reads, &state.tail_reads_inst, state.tail, progress.positions(), end_ev,
    );
    prior_tail.get_timestamp_monotonic(call_start_view, key.base);
    prior_tail.get_timestamp_monotonic(before, call_start_view);
    state.tail.get_timestamp_loc(prior_tail, call_start_view);
    assert(state.tail.get_timestamp(call_start_view) matches Some(f) && f <= tail_stamp);
    let tracked start_bound = observations::register_start_bound(
        &mut state.start_bounds, &state.start_bounds_inst, state.tail, progress.positions(),
        call_start_view, tail_stamp, start_pos,
    );
    assert(logs_valid(key, *state));
    assert(cycle_valid(key, *state));
    assert(observer_valid(key, *state));
    ((winner, Ghost(g), Ghost(meta), batch_inst, grants), start_bound, end_read)
}

/// For any power-of-two ring size `slots <= 2^30`, wrapping signed ticket `position` maps to
/// the same ring index as its logical ticket `ticket`.
proof fn ticket_slot_matches(position: i64, ticket: int, slots: nat)
    requires
        represents(position, 2 * ticket),
        exists |shift: nat| shift <= 30 && slots == #[trigger] pow2(shift),
    ensures
        (position as int / 2) % (slots as int) == ticket % (slots as int),
{
    let shift = choose |shift: nat| shift <= 30 && slots == pow2(shift);
    reveal_with_fuel(vstd::arithmetic::power::pow, 66);
    assert(TICKET_PERIOD == 2 * pow2(63) as int) by (compute);
    let difference = 2 * ticket - position as int;
    let turns = difference / TICKET_PERIOD;
    lemma_fundamental_div_mod(difference, TICKET_PERIOD);
    let half = pow2(63) as int;
    assert(position as int == 2 * (ticket - turns * half)) by (nonlinear_arith)
        requires difference == turns * TICKET_PERIOD, TICKET_PERIOD == 2 * half,
            difference == 2 * ticket - position as int;
    lemma_fundamental_div_mod_converse_mod(position as int, 2, ticket - turns * half, 0);
    lemma_fundamental_div_mod(position as int, 2);
    assert(position as int / 2 == ticket - turns * half);
    let s = pow2(shift) as int;
    let cycles = pow2((63 - shift) as nat) as int;
    lemma_pow2_pos(shift);
    lemma_pow2_adds(shift, (63 - shift) as nat);
    let multiples = -turns * cycles;
    assert(position as int / 2 == s * multiples + ticket) by (nonlinear_arith)
        requires position as int / 2 == ticket - turns * half, half == s * cycles,
            multiples == -turns * cycles;
    lemma_mod_multiples_vanish(multiples, ticket, s);
}

/// Commits a successful epoch renewal CAS inside `mp_renew_shared` (0 budget spent).
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_renew<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked epochs_after: MpEpochHistory,
    tracked head_read: &HeadRead,
    tracked witness: &mut LiveWitness<T, S>,
    before: ThreadView,
    after: ThreadView,
    current: i64,
    next: i64,
    event: UpdateData,
)
    requires
        live_inv(key, prior_state),
        *old(state) == (LiveState { epoch: old(state).epoch, ..prior_state }),
        key.observer == witness_id(*old(witness)),
        old(witness).is_some() ==> prior_state.auth.unwrap()@ == old(witness).unwrap()@,
        observations::issued(*head_read, key.head_reads),
        before.contains(head_read.1@.0.observation().seen),
        epochs_after.valid(old(state).epoch),
        epochs_after.installed() == prior_state.epochs@.installed(),
        prior_state.epochs@.positions().contains_key(event.load_timestamp),
        epochs_after.positions() == prior_state.epochs@.positions().insert(
            event.load_timestamp + 1, head_read.1@.1 + key.words.window(),
        ),
        update_success(prior_state.epoch, old(state).epoch, before, after, current, next, Ordering::AcqRel, event),
        event.store_message_view.contains(head_read.1@.0.observation().seen),
    ensures
        live_inv(key, *final(state)),
        final(state).epoch == old(state).epoch,
        final(state).epochs@ == epochs_after,
        final(state).tail == prior_state.tail,
        final(state).tails == prior_state.tails,
        final(state).head == prior_state.head,
        witness_id(*final(witness)) == witness_id(*old(witness)),
        old(witness).is_some() ==> final(witness).unwrap()@ == final(state).snapshot(key),
{
    reveal(live_inv);
    let ghost prior_epoch = prior_state.epoch;
    let ghost prior_epochs = prior_state.epochs@;
    let ghost head = HeadRight::from_parts(state.head);
    let ghost write_stamp = event.load_timestamp + 1;
    let ghost new_pos = head_read.1@.1 + key.words.window();

    observations::authenticate_word(
        &state.head_reads, &state.head_reads_inst, head_read, head.word(), head.positions(), before,
    );
    let ghost h_stamp = head_read.1@.0.observation().stamp;
    head_covered_live_at(
        state.tails@, state.tail, prior_epochs, prior_epoch, key.words.window() as int, head, h_stamp,
    );
    let covering = choose |t: nat| #![trigger state.tails@.positions()[t]]
        head.positions()[h_stamp] <= state.tails@.positions()[t]
        && view_covers_tail(
            state.tails@, state.tail, prior_epochs, prior_epoch, key.words.window() as int,
            head.word().hist().thread_view(h_stamp), t,
        );
    view_covers_tail_seen(
        state.tails@, state.tail, prior_epochs, prior_epoch, key.words.window() as int,
        head.word().hist().thread_view(h_stamp), covering,
    );
    state.tails@.positions_cover(state.tail);
    assert(state.tail.hist().contains_timestamp(covering));
    assert(covering <= state.tails@.tip());
    if covering < state.tails@.tip() {
        assert(state.tails@.positions()[covering] < state.tails@.positions()[state.tails@.tip()]);
    }
    assert(new_pos <= state.tails@.positions()[state.tails@.tip()] + key.words.window());
    assert(new_pos % 2 == 0);

    epoch_append_keeps(
        state.tails@, state.tail, prior_epochs, prior_epoch, key.words.window() as int,
        epochs_after, state.epoch, next, write_stamp, event.store_message_view, new_pos,
    );
    head_covered_live_after_epoch_renew(
        state.tails@, state.tail, prior_epochs, prior_epoch, epochs_after, state.epoch,
        key.words.window() as int, head, next, event.load_timestamp, event.store_message_view, new_pos,
    );
    observations::preserve_word(
        state.epoch_reads, state.epoch_reads_inst, prior_epoch, prior_epochs.positions(),
        state.epoch, epochs_after.positions(), next, write_stamp, event.store_message_view, new_pos,
    );
    state.epochs = Ghost(epochs_after);
    if witness.is_some() {
        let ghost snap = state.snapshot(key);
        state.auth.tracked_borrow_mut().update(witness.tracked_borrow_mut(), snap);
    }

    prior_epochs.positions_cover(prior_epoch);
    epochs_after.positions_cover(state.epoch);
    assert(words_valid(key, *state)) by {
        assert(prior_epoch.hist().contains_timestamp(key.first_epoch_stamp));
        assert(key.first_epoch_stamp != write_stamp);
        state.epoch.get_timestamp_loc(prior_epoch, key.base);
        assert(key.words.window() <= prior_epochs.positions()[event.load_timestamp]);
        assert(epochs_after.positions().contains_key(event.load_timestamp));
        assert(epochs_after.positions().contains_key(write_stamp));
        assert(epochs_after.positions()[event.load_timestamp] <= epochs_after.positions()[write_stamp]);
        assert(key.words.window() <= new_pos);
    };
    assert(phase_valid(key, *state)) by {
        let phase = state.phase_auth@;
        if phase.frozen_at.is_some() {
            let es = phase.freeze_epoch_stamp.unwrap();
            assert(prior_epoch.hist().contains_timestamp(es));
            assert(es != write_stamp);
            state.epoch.get_timestamp_loc(prior_epoch, state.tail.hist().thread_view(state.tails@.tip()));
            if let Some((e_inst, iv)) = phase.installed_epoch {
                assert(prior_epoch.hist().contains_timestamp(e_inst));
                assert(e_inst != write_stamp);
                state.epoch.get_timestamp_loc(prior_epoch, iv);
            }
        }
    };
    assert(consumer_valid(key, *state)) by {
        view_covers_tail_after_epoch_renew(
            state.tails@, state.tail, prior_epochs, prior_epoch, epochs_after, state.epoch,
            key.words.window() as int, state.consumer_auth@.gen_cover_view,
            state.consumer_auth@.gen_cover_stamp, next, event.load_timestamp, event.store_message_view, new_pos,
        );
    };
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, *state, gx) by {
        reveal(gen_entry_valid_fields);
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
        let eg = GenEntry::from_parts(state.generations[gx]);
        let l = Life::from_parts(eg.life);
        assert forall |p: int| #[trigger] l.marks.contains_key(p) && Some(p) != l.frozen implies {
            &&& l.marks[p]@.granted.contains(eg.fixed@.key.initial)
            &&& exists |t: nat| #[trigger] state.tails@.positions().contains_key(t)
                && 2 * (p + 1) <= state.tails@.positions()[t]
                && view_covers_tail(
                    state.tails@, state.tail, epochs_after, state.epoch, key.words.window() as int,
                    l.marks[p]@.granted, t,
                )
        } by {
            let t = choose |t: nat| #[trigger] state.tails@.positions().contains_key(t)
                && 2 * (p + 1) <= state.tails@.positions()[t]
                && view_covers_tail(
                    state.tails@, state.tail, prior_epochs, prior_epoch, key.words.window() as int,
                    l.marks[p]@.granted, t,
                );
            view_covers_tail_after_epoch_renew(
                state.tails@, state.tail, prior_epochs, prior_epoch, epochs_after, state.epoch,
                key.words.window() as int, l.marks[p]@.granted, t,
                next, event.load_timestamp, event.store_message_view, new_pos,
            );
            assert(state.tails@.positions().contains_key(t));
        };
    };
    assert(gen_intervals_valid(state.generations));
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()));
    assert(active_gen_valid(key, *state));
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations));
    assert(epoch_reuse_valid(key, *state)) by {
        assert forall |e: nat| #[trigger] epochs_after.positions().contains_key(e) implies {
            epochs_after.positions()[e] <= state.phase_auth@.epoch_reuse_floor + 2 * (key.slots as int - 1)
            || exists |h: nat| #[trigger] head.positions().contains_key(h)
                && epochs_after.positions()[e] <= head.positions()[h] + key.words.window()
                && state.epoch.hist().thread_view(e).contains(head.word().hist().thread_view(h))
        } by {
            if e != write_stamp {
                assert(prior_epochs.positions().contains_key(e));
                assert(epoch_reuse_valid(key, prior_state));
                assert(state.epoch.hist().thread_view(e) == prior_epoch.hist().thread_view(e));
            } else {
                assert(head.positions().contains_key(h_stamp));
                assert(head_read.1@.0.observation().message == head.word().hist().thread_view(h_stamp));
                ThreadView::contains_trans(
                    event.store_message_view,
                    head_read.1@.0.observation().seen,
                    head.word().hist().thread_view(h_stamp),
                );
            }
        };
    };
    assert(logs_valid(key, *state));
    assert(cycle_valid(key, *state));
    assert(observer_valid(key, *state));
}

#[verifier::spinoff_prover]
proof fn commit_freeze_gen_entries<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    state: LiveState<T, S>,
    g_old: nat,
    old_life: LiveSlots<T, S>,
    life: LiveSlots<T, S>,
    link_point: AtomicPointsTo<Marker<S>>,
    current: i64,
    write_stamp: nat,
    store_view: ThreadView,
    l: int,
)
    requires
        live_inv(key, prior_state),
        g_old == prior_state.ledger@.generation_at(prior_state.tails@.tip()),
        write_stamp == prior_state.tails@.tip() + 1,
        state.tail.hist().is_max_timestamp(write_stamp),
        state.tails@.valid(state.tail),
        state.tails@.tip() == write_stamp,
        state.tails@.positions() == prior_state.tails@.positions().insert(write_stamp, l + RESIZING),
        store_insert_history(prior_state.tail, state.tail, current | RESIZING, write_stamp, store_view),
        state.epoch == prior_state.epoch,
        state.epochs == prior_state.epochs,
        state.consumer_auth@.gen_stamp == prior_state.consumer_auth@.gen_stamp,
        state.ledger@.generation_at(write_stamp) == g_old,
        forall |gx: nat| prior_state.ledger@.knows(gx) ==>
            #[trigger] state.ledger@.knows(gx) && state.ledger@.identity(gx) == prior_state.ledger@.identity(gx),
        forall |s: nat| prior_state.ledger@.has_tail(s) ==>
            #[trigger] state.ledger@.has_tail(s) && state.ledger@.generation_at(s) == prior_state.ledger@.generation_at(s),
        state.generations.dom() =~= prior_state.generations.dom(),
        forall |gx: nat| prior_state.generations.contains_key(gx) && gx != g_old ==>
            #[trigger] state.generations[gx] == prior_state.generations[gx],
        ({
            let eg_before = GenEntry::from_parts(prior_state.generations[g_old]);
            let eg_after = GenEntry::from_parts(state.generations[g_old]);
            &&& old_life == Life::from_parts(eg_before.life)
            &&& life == Life::from_parts(eg_after.life)
            &&& eg_after.fixed == eg_before.fixed
            &&& eg_after.instance == eg_before.instance
            &&& eg_after.link_point@ == Some(link_point)
            &&& eg_after.link_word is None
            &&& eg_after.successor is None
            &&& eg_after.consumer_start == eg_before.consumer_start
            &&& eg_after.link_handoff == eg_before.link_handoff
        }),
        life.valid_with_link(Some(link_point)),
        life.loaned_word.is_none(),
        life.key == old_life.key,
        life.instance == old_life.instance,
        life.frozen == Some(l / 2),
        forall |p: int| #[trigger] life.marks.contains_key(p) && p != l / 2 ==>
            old_life.marks.contains_key(p) && life.marks[p] == old_life.marks[p],
    ensures
        forall |gx: nat| #[trigger] state.generations.contains_key(gx) ==> gen_entry_valid(key, state, gx),
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    let ghost prior_tail = prior_state.tail;
    let ghost prior_tails = prior_state.tails@;
    let ghost progress = state.tails@;
    let ghost ledger = state.ledger@;
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, state, gx) by {
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
        let eg_after = GenEntry::from_parts(state.generations[gx]);
        let eg_before = GenEntry::from_parts(prior_state.generations[gx]);
        let f = eg_after.fixed@;
        let l_after = Life::from_parts(eg_after.life);
        let l_before = Life::from_parts(eg_before.life);
        assert(ledger.knows(gx));
        assert(ledger.has_tail(f.born_tail_stamp));
        prior_tails.positions_cover(prior_tail);
        assert(prior_tail.hist().contains_timestamp(f.born_tail_stamp));
        assert(f.born_tail_stamp != write_stamp);
        assert forall |p: int| #[trigger] l_after.marks.contains_key(p) && Some(p) != l_after.frozen implies {
            &&& l_after.marks[p]@.granted.contains(f.key.initial)
            &&& exists |t: nat| #[trigger] progress.positions().contains_key(t)
                && 2 * (p + 1) <= progress.positions()[t]
                && view_covers_tail(
                    progress, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                    l_after.marks[p]@.granted, t,
                )
        } by {
            if gx == g_old {
                assert(p != l / 2);
                assert(old_life.marks.contains_key(p));
                assert(l_after.marks[p] == old_life.marks[p]);
            }
            let t = choose |t: nat| #[trigger] prior_tails.positions().contains_key(t)
                && 2 * (p + 1) <= prior_tails.positions()[t]
                && view_covers_tail(
                    prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int,
                    l_before.marks[p]@.granted, t,
                );
            view_covers_tail_after_tail_write(
                prior_tails, prior_tail, progress, state.tail, state.epochs@, state.epoch,
                key.words.window() as int, l_before.marks[p]@.granted, t,
                current | RESIZING, write_stamp, store_view, l + RESIZING,
            );
            assert(progress.positions().contains_key(t));
        };
        if eg_after.link_handoff.is_some() {
            let lh = eg_after.link_handoff.unwrap().value();
            assert(prior_tail.hist().contains_timestamp(lh.freeze_stamp));
            assert(lh.freeze_stamp != write_stamp);
            assert(prior_tail.hist().contains_timestamp((lh.freeze_stamp - 1) as nat));
            assert((lh.freeze_stamp - 1) as nat != write_stamp);
            let next_f = GenEntry::from_parts(prior_state.generations[lh.next_gen]).fixed@;
            assert(prior_tail.hist().contains_timestamp(next_f.born_tail_stamp));
            assert(next_f.born_tail_stamp != write_stamp);
        }
    };
}

#[verifier::spinoff_prover]
proof fn commit_freeze_aux_inv<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    state: LiveState<T, S>,
    g_old: nat,
    old_life: LiveSlots<T, S>,
    life: LiveSlots<T, S>,
    link_point: AtomicPointsTo<Marker<S>>,
    current: i64,
    write_stamp: nat,
    store_view: ThreadView,
    l: int,
)
    requires
        live_inv(key, prior_state),
        g_old == prior_state.ledger@.generation_at(prior_state.tails@.tip()),
        write_stamp == prior_state.tails@.tip() + 1,
        state.tail.hist().is_max_timestamp(write_stamp),
        state.tails@.valid(state.tail),
        state.tails@.tip() == write_stamp,
        state.tails@.positions() == prior_state.tails@.positions().insert(write_stamp, l + RESIZING),
        store_insert_history(prior_state.tail, state.tail, current | RESIZING, write_stamp, store_view),
        state.tail.hist().value(write_stamp) & RESIZING != 0,
        state.pub_table == prior_state.pub_table,
        state.pub_slots_map == prior_state.pub_slots_map,
        forall |s: nat| prior_state.ledger@.has_tail(s) ==>
            #[trigger] state.ledger@.has_tail(s) && state.ledger@.generation_at(s) == prior_state.ledger@.generation_at(s),
        state.generations.dom() =~= prior_state.generations.dom(),
        forall |gx: nat| prior_state.generations.contains_key(gx) && gx != g_old ==>
            #[trigger] state.generations[gx] == prior_state.generations[gx],
        ({
            let eg_before = GenEntry::from_parts(prior_state.generations[g_old]);
            let eg_after = GenEntry::from_parts(state.generations[g_old]);
            &&& old_life == Life::from_parts(eg_before.life)
            &&& life == Life::from_parts(eg_after.life)
            &&& eg_after.fixed == eg_before.fixed
            &&& eg_before.link_point@ is None
            &&& eg_after.link_point@ == Some(link_point)
            &&& eg_after.successor is None
        }),
        old_life.end == l / 2,
        life.end == l / 2 + 1,
        life.frozen == Some(l / 2),
        life.records == old_life.records,
        forall |p: int| #[trigger] old_life.marks.contains_key(p) ==>
            life.marks.contains_key(p) && life.marks[p] == old_life.marks[p],
        life.with_link_word(Some(link_point)).points =~= old_life.points,
        life.with_link_word(Some(link_point)).messages =~= old_life.messages,
    ensures
        gen_intervals_valid(state.generations),
        pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()),
        tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations),
{
    reveal(live_inv);
    let ghost prior_tail = prior_state.tail;
    let ghost prior_tails = prior_state.tails@;
    let ghost progress = state.tails@;
    let ghost ledger = state.ledger@;
    assert(gen_intervals_valid(state.generations)) by {
        reveal(gen_intervals_valid);
        assert forall |g1: nat, g2: nat|
            #[trigger] state.generations.contains_key(g1)
            && #[trigger] state.generations.contains_key(g2)
            && g1 < g2 implies {
            let e1 = GenEntry::from_parts(state.generations[g1]);
            let l1 = Life::from_parts(e1.life);
            let f2 = GenEntry::from_parts(state.generations[g2]).fixed@;
            &&& l1.frozen matches Some(fr)
            &&& l1.key.first < fr <= f2.key.first
            &&& l1.end == fr + 1
            &&& (e1.link_handoff matches Some(lh) ==> lh.value().next_gen <= g2)
        } by {
            assert(prior_state.generations.contains_key(g1) && prior_state.generations.contains_key(g2));
            assert(g2 <= g_old) by {
                reveal(gen_entry_valid_fields);
                assert(gen_entry_valid(key, prior_state, g2));
            };
            assert(g1 != g_old);
            assert(state.generations[g1] == prior_state.generations[g1]);
            assert(gen_intervals_valid(prior_state.generations));
        };
    };
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value())) by {
        reveal(pub_valid);
        assert forall |p: int| #[trigger] state.pub_table@.contains_key(p) implies {
            let (gp, mid, it, pv) = state.pub_table@[p];
            &&& 0 <= p
            &&& state.pub_slots_map.value().contains_key(p)
            &&& state.pub_slots_map.value()[p] == (gp, mid)
            &&& state.generations.contains_key(gp)
            &&& ({
                let eg = GenEntry::from_parts(state.generations[gp]);
                let lx = Life::from_parts(eg.life);
                let slot = eg.fixed@.key.index(p);
                &&& eg.fixed@.key.first <= p < lx.end
                &&& (lx.frozen matches Some(fr) ==> p < fr)
                &&& lx.marks.contains_key(p)
                &&& lx.marks[p].id() == mid
                &&& pv.contains(lx.marks[p]@.granted)
                &&& !(lx.state(p) is Claimed)
                &&& (lx.records.contains_key(p) ==> S::item(lx.records[p].0) == it)
                &&& (lx.state(p) is Published ==> {
                    let full = lx.with_link_word(eg.link_point@);
                    &&& full.messages[slot] matches Some(msg)
                    &&& full.points[slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f
                })
            })
        } by {
            assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
            let (gp, _, _, _) = state.pub_table@[p];
            if gp == g_old {
                assert(p < old_life.end == l / 2);
                assert(old_life.marks.contains_key(p));
                assert(life.marks[p] == old_life.marks[p]);
            }
        };
    };
    assert(tail_views_valid(key, state.tail, progress, ledger, state.generations)) by {
        reveal(tail_views_valid);
        assert(tail_views_valid(key, prior_tail, prior_tails, prior_state.ledger@, prior_state.generations));
        assert forall |s: nat| #[trigger] progress.positions().contains_key(s)
            && state.tail.hist().value(s) & RESIZING == 0 implies {
            let gs = ledger.generation_at(s);
            let eg = GenEntry::from_parts(state.generations[gs]);
            &&& ledger.has_tail(s)
            &&& state.generations.contains_key(gs)
            &&& (gs == key.first_gen || state.tail.hist().thread_view(s).contains(eg.fixed@.key.initial))
            &&& (gs == key.first_gen || eg.successor.is_none()
                || (eg.successor.unwrap().get_timestamp(state.tail.hist().thread_view(s)) matches Some(f)
                    && eg.fixed@.successor_empty <= f))
        } by {
            assert(s != write_stamp);
            assert(prior_tails.positions().contains_key(s));
            assert(ledger.has_tail(s));
            let gs = ledger.generation_at(s);
            assert(GenEntry::from_parts(state.generations[gs]).fixed == GenEntry::from_parts(prior_state.generations[gs]).fixed);
            if gs != g_old {
                assert(GenEntry::from_parts(state.generations[gs]).successor == GenEntry::from_parts(prior_state.generations[gs]).successor);
            }
        };
    };
}

#[verifier::spinoff_prover]
proof fn commit_freeze_words_and_phase<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    state: LiveState<T, S>,
    g_old: nat,
    meta: GenFixed<T, S>,
    current: i64,
    tail_stamp: nat,
    write_stamp: nat,
    l: int,
    epoch_stamp: nat,
    before: ThreadView,
    seen: ThreadView,
    load_view: ThreadView,
    store_view: ThreadView,
)
    requires
        live_inv(key, prior_state),
        !key.words.bounded(),
        prior_state.tails@.tip() == tail_stamp,
        prior_state.tails@.positions().contains_key(tail_stamp),
        prior_state.tail.hist().contains_timestamp(tail_stamp),
        write_stamp == tail_stamp + 1,
        prior_state.tails@.positions()[tail_stamp] == l,
        prior_state.tail.hist().value(tail_stamp) == current,
        current & RESIZING == 0,
        represents(current, l),
        prior_state.tail.hist().thread_view(tail_stamp) == load_view,
        g_old == prior_state.ledger@.generation_at(tail_stamp),
        prior_state.generations.contains_key(g_old),
        meta == GenEntry::from_parts(prior_state.generations[g_old]).fixed@,
        g_old == key.first_gen ==> meta.key.first == 0,
        g_old != key.first_gen ==>
            prior_state.tails@.positions().contains_key(meta.born_tail_stamp)
            && prior_state.tails@.positions()[meta.born_tail_stamp] == 2 * meta.key.first + INCREMENT,
        state.tail.loc() == key.words.tail(),
        state.tail.hist().is_max_timestamp(write_stamp),
        state.tails@.valid(state.tail),
        state.tails@.tip() == write_stamp,
        state.tails@.positions() == prior_state.tails@.positions().insert(write_stamp, l + RESIZING),
        store_insert_history(prior_state.tail, state.tail, current | RESIZING, write_stamp, store_view),
        state.tail.hist().value(write_stamp) == current | RESIZING,
        state.tail.hist().value(write_stamp) & RESIZING != 0,
        state.tail.hist().thread_view(write_stamp) == store_view,
        state.tail.get_timestamp(store_view) matches Some(tf) && write_stamp <= tf,
        store_view.contains(seen),
        seen.contains(before),
        store_view.contains(load_view),
        state.epoch == prior_state.epoch,
        state.epochs == prior_state.epochs,
        state.chunk_word == prior_state.chunk_word,
        state.head == prior_state.head,
        state.consumer_auth == prior_state.consumer_auth,
        state.cycle_floor == prior_state.cycle_floor,
        state.epochs@.positions().contains_key(epoch_stamp),
        state.epochs@.positions()[epoch_stamp] == l,
        state.epoch.hist().get_value(epoch_stamp) == Some(current),
        state.epoch.get_timestamp(before) matches Some(ef) && epoch_stamp <= ef,
        super::coherence::coherent(state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int),
        super::head_cover::head_covered_live(
            state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
            HeadRight::from_parts(state.head),
        ),
        state.ledger@.valid(state.chunk_pt(key), state.tail),
        state.ledger@.tail() == key.words.tail() && state.ledger@.chunk() == key.chunk_loc,
        state.ledger@.slots() == key.slots,
        state.ledger@.tip() == write_stamp,
        key.base.contains(state.ledger@.base()),
        state.ledger@.staged().is_none(),
        state.ledger@.generation_at(write_stamp) == g_old,
        forall |gx: nat| prior_state.ledger@.knows(gx) ==>
            #[trigger] state.ledger@.knows(gx) && state.ledger@.identity(gx) == prior_state.ledger@.identity(gx),
        forall |s: nat| prior_state.ledger@.has_tail(s) ==>
            #[trigger] state.ledger@.has_tail(s) && state.ledger@.generation_at(s) == prior_state.ledger@.generation_at(s),
        state.generations.dom() =~= prior_state.generations.dom(),
        forall |gx: nat| prior_state.generations.contains_key(gx) && gx != g_old ==>
            #[trigger] state.generations[gx] == prior_state.generations[gx],
        GenEntry::from_parts(state.generations[g_old]).fixed@ == meta,
        GenEntry::from_parts(state.generations[g_old]).consumer_start
            == GenEntry::from_parts(prior_state.generations[g_old]).consumer_start,
        Life::from_parts(GenEntry::from_parts(state.generations[g_old]).life).consumed
            == Life::from_parts(GenEntry::from_parts(prior_state.generations[g_old]).life).consumed,
        Life::from_parts(GenEntry::from_parts(state.generations[g_old]).life).vacated
            == Life::from_parts(GenEntry::from_parts(prior_state.generations[g_old]).life).vacated,
        state.phase_auth.id() == key.phase_id,
        state.phase_var.is_none(),
        state.take.is_none(),
        state.phase_auth@.frozen_at == Some(l),
        state.phase_auth@.freeze_stamp == Some(write_stamp),
        state.phase_auth@.freeze_ticket == Some(current),
        state.phase_auth@.freeze_view == Some(store_view),
        state.phase_auth@.freeze_epoch_stamp == Some(epoch_stamp),
        state.phase_auth@.freeze_link_point == GenEntry::from_parts(state.generations[g_old]).link_point@,
        state.phase_auth@.freeze_successor_loc == Some(meta.owner.1@.chunk_value().successor_location()),
        state.phase_auth@.installed_epoch.is_none(),
        state.phase_auth@.staged_gen.is_none(),
        state.phase_auth@.staged_lease.is_none(),
        state.phase_auth@.staged_view.is_none(),
        state.phase_auth@.epoch_reuse_floor == 2 * meta.key.first,
    ensures
        words_valid(key, state),
        phase_valid(key, state),
        consumer_valid(key, state),
{
    reveal(live_inv);
    let ghost prior_tail = prior_state.tail;
    let ghost prior_tails = prior_state.tails@;
    let ghost progress = state.tails@;
    let ghost ledger = state.ledger@;
    assert(words_valid(key, state)) by {
        prior_tails.positions_cover(prior_tail);
        assert(prior_tail.hist().contains_timestamp(key.first_tail_stamp));
        assert(key.first_tail_stamp != write_stamp);
        assert(ledger.has_tail(key.first_tail_stamp));
        assert(ledger.knows(key.first_gen));
        assert(state.tail.get_timestamp(store_view) matches Some(f) && write_stamp <= f);
        state.tail.get_timestamp_loc(prior_tail, key.base);
        assert forall |s: nat| #[trigger] progress.positions().contains_key(s) implies
            (state.tail.get_timestamp(state.tail.hist().thread_view(s)) matches Some(f) && s <= f) by {
            if s != write_stamp {
                assert(prior_tails.positions().contains_key(s));
                state.tail.get_timestamp_loc(prior_tail, prior_tail.hist().thread_view(s));
            }
        };
        reveal(tail_views_monotone);
        assert forall |s1: nat, s2: nat|
            #[trigger] progress.positions().contains_key(s1)
            && #[trigger] progress.positions().contains_key(s2)
            && s1 <= s2
            implies state.tail.hist().thread_view(s2).contains(state.tail.hist().thread_view(s1)) by {
            if s2 != write_stamp {
                assert(prior_tails.positions().contains_key(s2));
                assert(prior_tail.hist().contains_timestamp(s2));
                assert(s2 <= tail_stamp);
                assert(s1 != write_stamp);
                assert(prior_tails.positions().contains_key(s1) && prior_tails.positions().contains_key(s2));
            } else if s1 == write_stamp {
                ThreadView::contains_refl(store_view);
            } else {
                assert(prior_tails.positions().contains_key(s1));
                assert(s1 <= tail_stamp);
                assert(prior_tail.hist().thread_view(tail_stamp).contains(prior_tail.hist().thread_view(s1)));
                ThreadView::contains_trans(store_view, load_view, prior_tail.hist().thread_view(s1));
            }
        };
    };
    assert(phase_valid(key, state)) by {
        state.epoch.get_timestamp_monotonic(store_view, seen);
        state.epoch.get_timestamp_monotonic(seen, before);
        assert(state.epoch.get_timestamp(store_view) matches Some(ef) && epoch_stamp <= ef);
        tip_sees_install(
            prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int,
            prior_tail.hist().thread_view(tail_stamp),
        );
        state.epoch.get_timestamp_monotonic(store_view, prior_tail.hist().thread_view(tail_stamp));
        if g_old == key.first_gen {
            assert(meta.key.first == 0);
            assert(state.epochs@.positions().contains_key(epoch_stamp));
            assert(key.words.window() <= l);
            assert(2 * meta.key.first < l);
        } else {
            assert(INCREMENT == 2) by (compute);
            assert(prior_tails.positions()[meta.born_tail_stamp] == 2 * meta.key.first + INCREMENT);
            prior_tails.positions_cover(prior_tail);
            assert(prior_tail.hist().contains_timestamp(meta.born_tail_stamp));
            assert(meta.born_tail_stamp <= tail_stamp);
            if meta.born_tail_stamp < tail_stamp {
                assert(prior_tails.positions()[meta.born_tail_stamp] < prior_tails.positions()[tail_stamp]);
            }
            assert(2 * meta.key.first < l);
        }
    };
    assert(consumer_valid(key, state)) by {
        view_covers_tail_seen(
            prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int,
            state.consumer_auth@.gen_cover_view, state.consumer_auth@.gen_cover_stamp,
        );
        prior_tails.positions_cover(prior_tail);
        assert(prior_tail.hist().contains_timestamp(state.consumer_auth@.gen_cover_stamp));
        assert(state.consumer_auth@.gen_cover_stamp != write_stamp);
        view_covers_tail_after_tail_write(
            prior_tails, prior_tail, progress, state.tail, state.epochs@, state.epoch,
            key.words.window() as int, state.consumer_auth@.gen_cover_view,
            state.consumer_auth@.gen_cover_stamp, current | RESIZING, write_stamp,
            store_view, l + RESIZING,
        );
    };
}

/// Commits a successful freeze CAS inside `mp_freeze_shared` (1 budget unit spent) and
/// hands out exclusive resize custody (`FreezeCustody<T, S>`, including `phase: ResizePhaseTok`).
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_freeze<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked progress: MpTailHistory,
    tracked claim: ResizeClaim,
    tracked budget: &mut CycleBudgetTok,
    tracked sample: LiveSample<T, S>,
    tracked head_read: HeadRead,
    tracked obs: &CycleObserver,
    tracked witness: &mut LiveWitness<T, S>,
    tracked seen: ViewSeen,
    call_start_view: ThreadView,
    before: ThreadView,
    current: i64,
    event: UpdateData,
) -> (tracked custody: FreezeCustody<T, S>)
    requires
        live_inv(key, prior_state),
        !key.words.bounded(),
        *old(state) == (LiveState { tail: old(state).tail, ..prior_state }),
        key.observer == witness_id(*old(witness)),
        old(witness).is_some() ==> prior_state.auth.unwrap()@ == old(witness).unwrap()@,
        before.contains(call_start_view),
        call_start_view.contains(key.base),
        key.observer_ready(*obs, before),
        key.sample_ready(sample, *obs, before),
        key.head_read_ok(head_read, *obs),
        before.contains(head_read.1@.0.observation().seen),
        current == sample.tail.1@.0.observation().ticket,
        current & RESIZING == 0,
        sample.tail.1@.1 == sample.epoch.1@.1,
        old(budget).instance_id() == key.cycle.id(),
        old(budget).count() >= RESIZING as nat,
        event.load_timestamp == sample.tail.1@.0.observation().stamp,
        prior_state.tail.hist().is_max_timestamp(event.load_timestamp),
        old(state).tail.hist().is_max_timestamp(event.load_timestamp + 1),
        prior_state.tails@.tip() == event.load_timestamp,
        progress.valid(old(state).tail),
        progress.tip() == event.load_timestamp + 1,
        progress.positions() == prior_state.tails@.positions().insert(progress.tip(), sample.tail.1@.1 + RESIZING),
        update_success(prior_state.tail, old(state).tail, before, seen@, current, current | RESIZING, Ordering::AcqRel, event),
        claim.sample() == prior_state.ledger@.resize_sample(
            key.words.epoch(), sample.tail.1@.0.observation().stamp, sample.epoch.1@.0.observation().stamp,
            current, sample.tail.1@.1, key.words.window(),
        ),
        claim.head() == key.words.head(),
        claim.freeze() == event,
        claim.installed().is_none(),
        claim.linked().is_none(),
    ensures
        live_inv(key, *final(state)),
        final(state).tail == old(state).tail,
        final(state).tails@ == progress,
        final(state).epoch == prior_state.epoch,
        final(state).epochs == prior_state.epochs,
        final(state).chunk_word == prior_state.chunk_word,
        final(state).head == prior_state.head,
        witness_id(*final(witness)) == witness_id(*old(witness)),
        final(budget).instance_id() == key.cycle.id(),
        final(budget).count() == old(budget).count() - RESIZING as nat,
        ({
            let meta = custody.old_meta;
            let slots = meta.owner.1@.chunk_value().slot_values();
            let link_slot = meta.key.index(sample.tail.1@.1 / 2);
            &&& custody.claim == claim
            &&& custody.phase.id() == key.phase_id
            &&& custody.phase@.frozen_at == Some(sample.tail.1@.1)
            &&& custody.phase@.freeze_stamp == Some(event.load_timestamp + 1)
            &&& custody.phase@.freeze_ticket == Some(current)
            &&& custody.phase@.freeze_view == Some(event.store_message_view)
            &&& custody.phase@.freeze_epoch_stamp == Some(sample.epoch.1@.0.observation().stamp)
            &&& custody.phase@.freeze_link_point == Some(custody.exchange.constant().prior)
            &&& custody.phase@.freeze_successor_loc == Some(claim.sample().successor_cell)
            &&& custody.phase@.installed_epoch.is_none()
            &&& custody.phase@.staged_gen.is_none()
            &&& custody.phase@.staged_lease.is_none()
            &&& custody.phase@.staged_view.is_none()
            &&& custody.head_read == head_read
            &&& observations::start_bound_issued(custody.start_bound, key.start_bounds)
            &&& custody.start_bound.1@ == (call_start_view, event.load_timestamp, sample.tail.1@.1)
            &&& custody.old_gen == prior_state.ledger@.generation_at(prior_state.tails@.tip())
            &&& meta.pointer == sample.chunk.1@.1
            &&& meta.owner.0 == Some(meta.owner.1@)
            &&& meta.owner.1@.binds(meta.pointer)
            &&& slots.len() == key.slots
            &&& meta.key.slots() == key.slots
            &&& seen@.contains(meta.owner.1@.initialized_at())
            &&& custody.take.id() == key.take_id.unwrap() && !custody.take@.pending && seen@.contains(custody.take@.view)
            &&& custody.share.resource() == meta.owner
            &&& custody.link_right.position == sample.tail.1@.1 / 2
            &&& S::link_cell_vacant(slots, link_slot, custody.cell)
            &&& custody.successor.loc() == meta.owner.1@.chunk_value().successor_location()
            &&& custody.successor.loc() == claim.sample().successor_cell
            &&& custody.successor.hist().is_max_timestamp(custody.successor_empty)
            &&& custody.successor.hist().get_value(custody.successor_empty) == Some(ptr::null_mut::<Chunk<T, S>>())
            &&& sees_latest(custody.successor, seen@, custody.successor_empty)
            &&& custody.exchange.namespace() == key.exchange_ns
            &&& custody.exchange.constant().link == LinkSlotRight::<T, S>::link_test()
            &&& custody.exchange.constant().marker.is_none()
            &&& custody.exchange.constant().prior.loc() == claim.sample().link_slot
            &&& custody.exchange.constant().prior.loc() == slots[link_slot as int].link_location()
            &&& custody.exchange.constant().prior.hist().get_value(custody.vacant_stamp) == Some(S::link_vacancy())
            &&& sees_latest(custody.exchange.constant().prior, seen@, custody.vacant_stamp)
            &&& seen@.contains(custody.exchange.constant().prior.hist().thread_view(custody.vacant_stamp))
            &&& custody.writer.id() == custody.exchange.constant().sender && custody.writer@.is_none()
            &&& custody.reader.id() == custody.exchange.constant().receiver && custody.reader@.is_none()
        }),
        old(witness).is_some() ==> final(witness).unwrap()@ == final(state).snapshot(key),
{
    reveal(live_inv);
    let ghost prior_tail = prior_state.tail;
    let ghost prior_tails = prior_state.tails@;
    let ghost chunk_pt = prior_state.chunk_pt(key);
    let ghost head = HeadRight::from_parts(prior_state.head);
    let ghost tail_stamp = event.load_timestamp;
    let ghost write_stamp = tail_stamp + 1;
    let ghost l = sample.tail.1@.1;
    let ghost epoch_stamp = sample.epoch.1@.0.observation().stamp;
    let ghost g_old = prior_state.ledger@.generation_at(tail_stamp);

    resizing_is_set(current);
    ThreadView::contains_trans(before, sample.chunk.1@.2, sample.tail.1@.0.observation().seen);
    observations::authenticate_word(
        &state.tail_reads, &state.tail_reads_inst, &sample.tail, prior_tail, prior_tails.positions(), before,
    );
    observations::authenticate_word(
        &state.epoch_reads, &state.epoch_reads_inst, &sample.epoch, state.epoch, state.epochs@.positions(), before,
    );
    observations::authenticate_chunk(
        &state.chunk_reads, &state.chunk_reads_inst, &sample.chunk, chunk_pt,
    );
    update_facts(prior_tail, state.tail, before, seen@, current, current | RESIZING, event);
    ThreadView::contains_trans(seen@, event.intermediate_thread_view, before);
    ThreadView::contains_trans(event.store_message_view, seen@, before);
    state.tail.get_timestamp_monotonic(seen@, event.store_message_view);
    assert(prior_tail.hist().value(tail_stamp) == current);
    assert(prior_tail.hist().thread_view(tail_stamp) == event.load_message_view);
    assert(seen@.contains(event.load_message_view));

    let tracked spent = budget.split(RESIZING as nat);
    state.cycle_inst.spend_tail(RESIZING as nat, &mut state.cycle_tail, spent);

    frozen_append_keeps(
        prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int,
        progress, state.tail, current | RESIZING, write_stamp, event.store_message_view, l + RESIZING,
    );
    head_covered_live_after_tail_write(
        prior_tails, prior_tail, progress, state.tail, state.epochs@, state.epoch,
        key.words.window() as int, head, current | RESIZING, write_stamp, event.store_message_view, l + RESIZING,
    );
    observations::preserve_word(
        state.tail_reads, state.tail_reads_inst, prior_tail, prior_tails.positions(),
        state.tail, progress.positions(), current | RESIZING, write_stamp, event.store_message_view, l + RESIZING,
    );
    observations::preserve_start_bound(
        state.start_bounds, state.start_bounds_inst, prior_tail, prior_tails.positions(),
        state.tail, progress.positions(), current | RESIZING, write_stamp, event.store_message_view, l + RESIZING,
    );

    let tracked mut ledger = ChunkGenerations::unpack_ledger(state.ledger);
    let ghost chunk_before = sample.chunk.1@.2;
    ThreadView::contains_trans(chunk_before, sample.tail.1@.0.observation().seen, sample.tail.1@.0.observation().message);
    ThreadView::contains_trans(chunk_before, sample.tail.1@.0.observation().seen, key.base);
    ThreadView::contains_trans(chunk_before, key.base, ledger.base());
    ledger.sampled_generation(chunk_pt, prior_tail, tail_stamp, chunk_before, sample.chunk.1@.0, sample.chunk.1@.1);
    ledger.sample_names_generation(chunk_pt, prior_tail, key.words.epoch(), tail_stamp, epoch_stamp, current, l, key.words.window());
    assert(sample.chunk.1@.0 == g_old);
    let ghost prior_eg = GenEntry::from_parts(prior_state.generations[g_old]);
    let ghost prior_meta = prior_eg.fixed@;
    assert(prior_eg.instance == prior_meta.instance
        && Life::from_parts(prior_eg.life).instance == prior_meta.instance
        && Life::from_parts(prior_eg.life).key == guarded_key(prior_meta.key, prior_meta.owner, prior_meta.share_id)
        && Life::from_parts(prior_eg.life).valid()
        && Life::from_parts(prior_eg.life).loaned_word.is_none()
        && prior_meta.owner.0 == Some(prior_meta.owner.1@)
        && prior_meta.owner.1@ == ledger.identity(g_old)
        && prior_meta.owner.1@.binds(prior_meta.pointer)
        && prior_meta.owner.1@.chunk_value().slot_values().len() == key.slots
        && S::accepts(prior_meta.key, prior_meta.owner.1@.chunk_value().slot_values())
        && prior_meta.key.slots() == key.slots
        && (forall |i: int| 0 <= i < key.slots ==>
            #[trigger] prior_meta.key.cells[i] == S::physical_cell(prior_meta.owner.1@.chunk_value().slot_values()[i]))
        && prior_meta.key.empty == S::link_vacancy()
        && S::is_link(prior_meta.key.link)
        && (g_old == key.first_gen ==> prior_meta.key.first == 0 && key.base.contains(prior_meta.key.initial))
        && (g_old != key.first_gen ==>
            prior_tails.positions().contains_key(prior_meta.born_tail_stamp)
            && prior_tails.positions()[prior_meta.born_tail_stamp] == 2 * prior_meta.key.first + INCREMENT)
        && (prior_eg.successor matches Some(succ) ==> {
            &&& succ.loc() == prior_meta.owner.1@.chunk_value().successor_location()
            &&& succ.hist().is_max_timestamp(prior_meta.successor_empty)
            &&& succ.hist().get_value(prior_meta.successor_empty) == Some(ptr::null_mut::<Chunk<T, S>>())
            &&& (g_old == key.first_gen ==> (succ.get_timestamp(key.base) matches Some(s) && prior_meta.successor_empty <= s))
        })
    ) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior_state, g_old));
    };
    assert(prior_meta.pointer == sample.chunk.1@.1) by {
        ledger.identity(g_old).binds_pointer(prior_meta.pointer);
        ledger.identity(g_old).binds_pointer(sample.chunk.1@.1);
    };
    ThreadView::contains_trans(seen@, before, chunk_before);
    ThreadView::contains_trans(seen@, chunk_before, ledger.identity(g_old).initialized_at());
    ledger.advance(chunk_pt, prior_tail, state.tail, before, seen@, current, current | RESIZING, event);

    let tracked entry_parts = state.generations.tracked_remove(g_old);
    let tracked GenEntry { fixed, instance: entry_inst, life: parts, link_point: _, link_word: _, successor: opt_succ, consumer_start, link_handoff } =
        GenEntry::unpack(entry_parts);
    let ghost meta = fixed@;
    let tracked mut life = Life::unpack(parts, entry_inst.clone());
    let ghost old_life = life;
    assert(meta == prior_meta);
    assert(meta.pointer == sample.chunk.1@.1);
    ThreadView::contains_trans(seen@, before, key.base);
    if g_old == key.first_gen {
        ThreadView::contains_trans(seen@, key.base, meta.key.initial);
    } else {
        assert(prior_tail.hist().thread_view(tail_stamp).contains(meta.key.initial)) by {
            reveal(tail_views_valid);
            assert(tail_views_valid(key, prior_tail, prior_tails, prior_state.ledger@, prior_state.generations));
        };
        ThreadView::contains_trans(seen@, event.load_message_view, meta.key.initial);
    }
    ThreadView::contains_trans(seen@, before, sample.epoch.1@.0.observation().seen);
    ThreadView::contains_trans(seen@, sample.epoch.1@.0.observation().seen, sample.epoch.1@.0.observation().message);
    assert(state.epoch.hist().thread_view(epoch_stamp) == sample.epoch.1@.0.observation().message);

    epoch_authorizes_next_claim(key, prior_state, life, epoch_stamp, seen@);
    let ghost link_pos = l / 2;
    let ghost link_slot = meta.key.index(link_pos);
    meta.key.index_is_mod(link_pos);
    assert(link_slot < key.slots);
    life.slot_words(link_slot);
    let ghost vacant_stamp = life.empties[link_slot];
    let ghost link_seen = life.next_seen();
    let tracked (slot_right, (vac, guard)) = life.claim(seen@);
    ThreadView::contains_trans(seen@, slot_right.mark@.seen, guard.0.thread_view());
    let tracked share = loan::receive(guard, seen);
    let ghost slots = meta.owner.1@.chunk_value().slot_values();
    let tracked cell = S::link_cell_from_vacancy(slots, meta.key, link_slot, vac, link_seen, seen);
    let tracked link_right = life.freeze(slot_right);
    let ghost pre_extract = life;
    let tracked link_point = life.extract_word(link_slot);
    assert(life.valid_with_link(Some(link_point))) by {
        let restored = Life { points: life.points.insert(link_slot, link_point), ..life };
        assert(restored.points =~= pre_extract.points);
        assert(restored == pre_extract);
    };
    link_point.get_timestamp_monotonic(seen@, link_seen);
    ThreadView::contains_trans(seen@, link_seen, link_point.hist().thread_view(vacant_stamp));
    S::physical_is_link_word(slots[link_slot as int]);
    assert(link_point.loc() == slots[link_slot as int].link_location());
    ticket_slot_matches(current, link_pos, key.slots);
    assert(link_slot as int == (current as int / 2) % (key.slots as int));
    assert(link_point.loc() == claim.sample().link_slot);

    let tracked (exch, writer, reader) = exchange::share::<Chunk<T, S>, Marker<S>>(
        link_point, LinkSlotRight::<T, S>::link_test(), None, key.exchange_ns,
    );
    let tracked succ = opt_succ.tracked_unwrap();
    if g_old == key.first_gen {
        succ.get_timestamp_monotonic(seen@, key.base);
    } else {
        assert(succ.get_timestamp(event.load_message_view) matches Some(f) && meta.successor_empty <= f) by {
            reveal(tail_views_valid);
            assert(tail_views_valid(key, prior_tail, prior_tails, prior_state.ledger@, prior_state.generations));
        };
        succ.get_timestamp_monotonic(seen@, event.load_message_view);
    }

    let tracked take = state.take.tracked_take();
    state.take = None;
    if key.base.contains(take@.view) {
        ThreadView::contains_trans(seen@, key.base, take@.view);
    } else {
        assert(prior_tail.hist().thread_view(tail_stamp).contains(take@.view));
        ThreadView::contains_trans(seen@, event.load_message_view, take@.view);
    }

    let tracked new_entry = GenEntry {
        fixed, instance: entry_inst, life: life.pack(), link_point: Ghost(Some(link_point)),
        link_word: None, successor: None, consumer_start, link_handoff,
    };
    state.generations.tracked_insert(g_old, new_entry.pack());
    state.tails = Ghost(progress);
    state.ledger = Ghost(ledger);
    let tracked mut phase_tok = state.phase_var.tracked_take();
    state.phase_var = None;
    state.phase_auth.update(&mut phase_tok, ResizePhase::<T, S> {
        frozen_at: Some(l),
        freeze_stamp: Some(write_stamp),
        freeze_ticket: Some(current),
        freeze_view: Some(event.store_message_view),
        freeze_epoch_stamp: Some(epoch_stamp),
        freeze_link_point: Some(link_point),
        freeze_successor_loc: Some(claim.sample().successor_cell),
        installed_epoch: None,
        staged_gen: None,
        staged_lease: None,
        staged_view: None,
        epoch_reuse_floor: 2 * meta.key.first,
    });
    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior_state.generations));
    if witness.is_some() {
        let ghost snap = state.snapshot(key);
        state.auth.tracked_borrow_mut().update(witness.tracked_borrow_mut(), snap);
    }

    commit_freeze_words_and_phase(
        key, prior_state, *state, g_old, meta, current, tail_stamp, write_stamp,
        l, epoch_stamp, before, seen@, event.load_message_view, event.store_message_view,
    );
    commit_freeze_gen_entries(
        key, prior_state, *state, g_old, old_life, life, link_point,
        current, write_stamp, event.store_message_view, l,
    );
    assert(life.with_link_word(Some(link_point)).points =~= old_life.points);
    assert(life.with_link_word(Some(link_point)).messages =~= old_life.messages);
    commit_freeze_aux_inv(
        key, prior_state, *state, g_old, old_life, life, link_point,
        current, write_stamp, event.store_message_view, l,
    );
    assert(active_gen_valid(key, *state));
    assert(epoch_reuse_valid(key, *state));
    prior_tail.get_timestamp_monotonic(call_start_view, key.base);
    prior_tail.get_timestamp_monotonic(before, call_start_view);
    state.tail.get_timestamp_loc(prior_tail, call_start_view);
    assert(state.tail.get_timestamp(call_start_view) matches Some(f) && f <= tail_stamp);
    let tracked start_bound = observations::register_start_bound(
        &mut state.start_bounds, &state.start_bounds_inst, state.tail, progress.positions(),
        call_start_view, tail_stamp, l,
    );
    assert(logs_valid(key, *state));
    assert(RESIZING == 1) by (compute);
    assert(cycle_valid(key, *state));
    assert(observer_valid(key, *state));

    FreezeCustody {
        claim,
        phase: phase_tok,
        take,
        share,
        link_right,
        cell,
        vacant_stamp,
        successor: succ,
        successor_empty: meta.successor_empty,
        exchange: exch,
        writer,
        reader,
        head_read,
        start_bound,
        old_gen: g_old,
        old_meta: meta,
    }
}

/// Commits staging the successor chunk pointer during `Growing::mp_resize`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_stage_chunk<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked phase_tok: &mut ResizePhaseTok<T, S>,
    tracked lease: &ChunkLease<T, S>,
    tracked claim: &ResizeClaim,
    tracked witness: &mut LiveWitness<T, S>,
    before: ThreadView,
    after: ThreadView,
    next: *mut Chunk<T, S>,
    wrote: StoreData,
)
    requires
        live_inv(key, prior_state),
        !key.words.bounded(),
        *old(state) == (LiveState { chunk_word: old(state).chunk_word, ..prior_state }),
        old(state).chunk_word.is_some(),
        key.observer == witness_id(*old(witness)),
        old(witness).is_some() ==> prior_state.auth.unwrap()@ == old(witness).unwrap()@,
        old(phase_tok).id() == key.phase_id,
        claim.sample().tail == key.words.tail(),
        old(phase_tok)@.frozen_at == Some(claim.sample().logical_tail),
        old(phase_tok)@.freeze_stamp == Some(claim.freeze().load_timestamp + 1),
        old(phase_tok)@.freeze_ticket == Some(claim.sample().ticket),
        old(phase_tok)@.freeze_view == Some(claim.freeze().store_message_view),
        old(phase_tok)@.staged_gen.is_none(),
        before.contains(claim.freeze().store_message_view),
        before.contains(key.base),
        before.contains(lease.initialized_at()),
        lease.binds(next),
        lease.chunk_value().slot_values().len() == key.slots,
        store_relaxed(prior_state.chunk_word.unwrap(), old(state).chunk_word.unwrap(), before, after,
            next, wrote.timestamp, wrote.message_view),
    ensures
        live_inv(key, *final(state)),
        witness_id(*final(witness)) == witness_id(*old(witness)),
        final(phase_tok).id() == key.phase_id,
        final(phase_tok)@ == (ResizePhase {
            staged_gen: Some(wrote.timestamp),
            staged_lease: Some(*lease),
            staged_view: Some(after),
            ..old(phase_tok)@
        }),
        final(state).ledger@.staged() == Some(wrote.timestamp),
        final(state).ledger@.knows(wrote.timestamp),
        final(state).ledger@.identity(wrote.timestamp) == *lease,
        old(witness).is_some() ==> final(witness).unwrap()@ == final(state).snapshot(key),
{
    reveal(live_inv);
    state.phase_auth.agree(phase_tok);
    state.tails@.positions_cover(state.tail);
    let ghost prior_chunk = prior_state.chunk_word.unwrap();
    let ghost after_chunk = state.chunk_word.unwrap();
    let ghost freeze_stamp = claim.freeze().load_timestamp + 1;
    assert(state.tail.get_timestamp(claim.freeze().store_message_view) matches Some(f) && freeze_stamp <= f);
    state.tail.get_timestamp_monotonic(before, claim.freeze().store_message_view);
    assert(claim.frozen(state.tail, before));

    let tracked mut ledger = ChunkGenerations::with_tail(state.ledger, prior_chunk, &state.tail);
    ThreadView::contains_trans(before, key.base, ledger.base());
    ledger.stage_chunk(lease, claim, state.tail, prior_chunk, after_chunk, before, after, next, wrote);
    observations::preserve_chunk(
        state.chunk_reads, state.chunk_reads_inst, prior_chunk, after_chunk, next, wrote.timestamp, wrote.message_view,
    );
    state.ledger = Ghost(ledger);
    state.phase_auth.update(phase_tok, ResizePhase {
        staged_gen: Some(wrote.timestamp),
        staged_lease: Some(*lease),
        staged_view: Some(after),
        ..prior_state.phase_auth@
    });
    if witness.is_some() {
        let ghost snap = state.snapshot(key);
        state.auth.tracked_borrow_mut().update(witness.tracked_borrow_mut(), snap);
    }

    assert(words_valid(key, *state)) by {
        after_chunk.get_timestamp_loc(prior_chunk, key.base);
        assert(ledger.has_tail(key.first_tail_stamp));
        assert(ledger.knows(key.first_gen));
    };
    assert(phase_valid(key, *state));
    assert(consumer_valid(key, *state));
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, *state, gx) by {
        reveal(gen_entry_valid_fields);
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
        let f = GenEntry::from_parts(state.generations[gx]).fixed@;
        assert(ledger.knows(gx));
        assert(ledger.has_tail(f.born_tail_stamp));
    };
    assert(gen_intervals_valid(state.generations));
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()));
    assert(active_gen_valid(key, *state));
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations)) by {
        reveal(tail_views_valid);
        assert(tail_views_valid(key, prior_state.tail, prior_state.tails@, prior_state.ledger@, prior_state.generations));
    };
    assert(epoch_reuse_valid(key, *state));
    assert(logs_valid(key, *state));
    assert(cycle_valid(key, *state));
    assert(observer_valid(key, *state));
}

/// Commits the epoch install Release store during `Growing::mp_resize`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_install<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked phase_tok: &mut ResizePhaseTok<T, S>,
    tracked epochs_after: MpEpochHistory,
    tracked claim: &ResizeClaim,
    tracked witness: &mut LiveWitness<T, S>,
    stored: i64,
    write: StoreData,
    after: ThreadView,
)
    requires
        live_inv(key, prior_state),
        !key.words.bounded(),
        *old(state) == (LiveState { epoch: old(state).epoch, ..prior_state }),
        key.observer == witness_id(*old(witness)),
        old(witness).is_some() ==> prior_state.auth.unwrap()@ == old(witness).unwrap()@,
        old(phase_tok).id() == key.phase_id,
        claim.sample().tail == key.words.tail(),
        old(phase_tok)@.frozen_at == Some(claim.sample().logical_tail),
        old(phase_tok)@.installed_epoch.is_none(),
        claim.installed() == Some((write, after)),
        epochs_after.valid(old(state).epoch),
        epochs_after.installed() == write.timestamp,
        epochs_after.tip() == write.timestamp,
        prior_state.epochs@.tip() < write.timestamp,
        epochs_after.positions() == prior_state.epochs@.positions().insert(
            write.timestamp, claim.sample().logical_tail + key.words.window(),
        ),
        sees_latest(old(state).epoch, after, write.timestamp),
        store_insert_history(prior_state.epoch, old(state).epoch, stored, write.timestamp, write.message_view),
    ensures
        live_inv(key, *final(state)),
        witness_id(*final(witness)) == witness_id(*old(witness)),
        final(phase_tok).id() == key.phase_id,
        final(phase_tok)@ == (ResizePhase {
            installed_epoch: Some((write.timestamp, after)),
            epoch_reuse_floor: claim.sample().logical_tail,
            ..old(phase_tok)@
        }),
        old(witness).is_some() ==> final(witness).unwrap()@ == final(state).snapshot(key),
{
    reveal(live_inv);
    state.phase_auth.agree(phase_tok);
    let ghost prior_epoch = prior_state.epoch;
    let ghost prior_epochs = prior_state.epochs@;
    let ghost l = claim.sample().logical_tail;
    let ghost new_pos = l + key.words.window();

    assert(state.tails@.positions()[state.tails@.tip()] == l + RESIZING);
    assert(RESIZING == 1) by (compute);
    assert(new_pos <= state.tails@.positions()[state.tails@.tip()] + key.words.window());
    assert(new_pos % 2 == 0);

    prior_epochs.positions_cover(prior_epoch);
    assert(prior_epoch.hist().contains_timestamp(prior_epochs.installed()));
    assert(prior_epochs.installed() <= prior_epochs.tip());
    assert(epochs_after.installed() != prior_epochs.installed());
    let ghost head = HeadRight::from_parts(state.head);
    epoch_append_keeps(
        state.tails@, state.tail, prior_epochs, prior_epoch, key.words.window() as int,
        epochs_after, state.epoch, stored, write.timestamp, write.message_view, new_pos,
    );
    head_covered_live_after_epoch_install(
        state.tails@, state.tail, prior_epochs, prior_epoch, epochs_after, state.epoch,
        key.words.window() as int, head, stored, write.timestamp, write.message_view, l,
    );
    observations::preserve_word(
        state.epoch_reads, state.epoch_reads_inst, prior_epoch, prior_epochs.positions(),
        state.epoch, epochs_after.positions(), stored, write.timestamp, write.message_view, new_pos,
    );
    state.epochs = Ghost(epochs_after);
    state.phase_auth.update(phase_tok, ResizePhase {
        installed_epoch: Some((write.timestamp, after)),
        epoch_reuse_floor: l,
        ..prior_state.phase_auth@
    });
    if witness.is_some() {
        let ghost snap = state.snapshot(key);
        state.auth.tracked_borrow_mut().update(witness.tracked_borrow_mut(), snap);
    }

    assert(words_valid(key, *state)) by {
        assert(prior_epoch.hist().contains_timestamp(key.first_epoch_stamp));
        assert(key.first_epoch_stamp != write.timestamp);
        state.epoch.get_timestamp_loc(prior_epoch, key.base);
    };
    assert(phase_valid(key, *state)) by {
        let es = state.phase_auth@.freeze_epoch_stamp.unwrap();
        assert(prior_epoch.hist().contains_timestamp(es));
        assert(es != write.timestamp);
        state.epoch.get_timestamp_loc(prior_epoch, state.tail.hist().thread_view(state.tails@.tip()));
    };
    assert(consumer_valid(key, *state)) by {
        view_covers_tail_after_epoch_install(
            state.tails@, state.tail, prior_epochs, prior_epoch, epochs_after, state.epoch,
            key.words.window() as int, state.consumer_auth@.gen_cover_view,
            state.consumer_auth@.gen_cover_stamp, stored, write.timestamp, write.message_view, l,
        );
    };
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, *state, gx) by {
        reveal(gen_entry_valid_fields);
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
        let eg = GenEntry::from_parts(state.generations[gx]);
        let lx = Life::from_parts(eg.life);
        assert forall |p: int| #[trigger] lx.marks.contains_key(p) && Some(p) != lx.frozen implies {
            &&& lx.marks[p]@.granted.contains(eg.fixed@.key.initial)
            &&& exists |t: nat| #[trigger] state.tails@.positions().contains_key(t)
                && 2 * (p + 1) <= state.tails@.positions()[t]
                && view_covers_tail(
                    state.tails@, state.tail, epochs_after, state.epoch, key.words.window() as int,
                    lx.marks[p]@.granted, t,
                )
        } by {
            let t = choose |t: nat| #[trigger] state.tails@.positions().contains_key(t)
                && 2 * (p + 1) <= state.tails@.positions()[t]
                && view_covers_tail(
                    state.tails@, state.tail, prior_epochs, prior_epoch, key.words.window() as int,
                    lx.marks[p]@.granted, t,
                );
            view_covers_tail_after_epoch_install(
                state.tails@, state.tail, prior_epochs, prior_epoch, epochs_after, state.epoch,
                key.words.window() as int, lx.marks[p]@.granted, t,
                stored, write.timestamp, write.message_view, l,
            );
            assert(state.tails@.positions().contains_key(t));
        };
    };
    assert(gen_intervals_valid(state.generations));
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()));
    assert(active_gen_valid(key, *state));
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations));
    assert(epoch_reuse_valid(key, *state)) by {
        let head = HeadRight::from_parts(state.head);
        assert(prior_state.phase_auth@.epoch_reuse_floor <= l);
        assert forall |e: nat| #[trigger] epochs_after.positions().contains_key(e) implies {
            epochs_after.positions()[e] <= l + 2 * (key.slots as int - 1)
            || exists |h: nat| #[trigger] head.positions().contains_key(h)
                && epochs_after.positions()[e] <= head.positions()[h] + key.words.window()
                && state.epoch.hist().thread_view(e).contains(head.word().hist().thread_view(h))
        } by {
            if e != write.timestamp {
                assert(prior_epochs.positions().contains_key(e));
                assert(epoch_reuse_valid(key, prior_state));
                assert(state.epoch.hist().thread_view(e) == prior_epoch.hist().thread_view(e));
            } else {
                assert(key.words.window() <= 2 * (key.slots as int - 1));
            }
        };
    };
    assert(logs_valid(key, *state));
    assert(cycle_valid(key, *state));
    assert(observer_valid(key, *state));
}

#[verifier::spinoff_prover]
proof fn commit_finish_gen_entry_new<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    state: LiveState<T, S>,
    g_old: nat,
    g_new: nat,
    l: int,
    next_val: i64,
    tail_stamp: nat,
    write_stamp: nat,
    e_inst: nat,
    before: ThreadView,
    seen_view: ThreadView,
    store_view: ThreadView,
    installed_view: ThreadView,
    life_new: LiveSlots<T, S>,
    meta_new: GenFixed<T, S>,
    succ_new: AtomicPointsTo<*mut Chunk<T, S>>,
    consumer_start_new: ViewAt<ConsumerGenStart<T, S>>,
)
    requires
        live_inv(key, prior_state),
        !key.words.bounded(),
        g_old == prior_state.ledger@.generation_at(tail_stamp),
        g_old < g_new,
        tail_stamp == prior_state.tails@.tip(),
        write_stamp == tail_stamp + 1,
        prior_state.tails@.positions()[tail_stamp] == l + RESIZING,
        prior_state.generations.contains_key(g_old),
        !prior_state.generations.contains_key(g_new),
        state.tail.hist().is_max_timestamp(write_stamp),
        state.tails@.valid(state.tail),
        state.tails@.tip() == write_stamp,
        state.tails@.positions() == prior_state.tails@.positions().insert(write_stamp, l + INCREMENT),
        store_insert_history(prior_state.tail, state.tail, next_val, write_stamp, store_view),
        state.tail.hist().value(write_stamp) & RESIZING == 0,
        state.tail.get_timestamp(seen_view) matches Some(tf) && write_stamp <= tf,
        store_view.contains(before),
        seen_view.contains(before),
        before.contains(installed_view),
        state.epoch == prior_state.epoch,
        state.epochs == prior_state.epochs,
        state.epochs@.installed() == e_inst,
        state.epochs@.positions().contains_key(e_inst),
        state.epochs@.positions()[e_inst] == l + key.words.window(),
        state.epoch.get_timestamp(installed_view) matches Some(ef) && e_inst <= ef,
        state.consumer_auth@.gen_stamp == prior_state.consumer_auth@.gen_stamp,
        state.ledger@.generation_at(write_stamp) == g_new,
        state.ledger@.knows(g_new),
        state.ledger@.identity(g_new) == meta_new.owner.1@,
        state.ledger@.has_tail(write_stamp),
        state.generations.contains_key(g_new),
        ({
            let new_after = GenEntry::from_parts(state.generations[g_new]);
            &&& new_after.fixed@ == meta_new
            &&& new_after.instance == meta_new.instance
            &&& Life::from_parts(new_after.life) == life_new
            &&& new_after.link_point@ is None
            &&& new_after.link_word is None
            &&& new_after.successor == Some(succ_new)
            &&& new_after.consumer_start == Some(consumer_start_new)
            &&& new_after.link_handoff is None
        }),
        meta_new.owner.0 == Some(meta_new.owner.1@),
        meta_new.owner.1@.binds(meta_new.pointer),
        meta_new.owner.1@.chunk_value().slot_values().len() == key.slots,
        S::accepts(meta_new.key, meta_new.owner.1@.chunk_value().slot_values()),
        0 <= meta_new.key.first && 2 * meta_new.key.first == l,
        meta_new.key.slots() == key.slots,
        forall |i: int| 0 <= i < key.slots ==>
            #[trigger] meta_new.key.cells[i] == S::physical_cell(meta_new.owner.1@.chunk_value().slot_values()[i]),
        meta_new.key.empty == S::link_vacancy(),
        S::is_link(meta_new.key.link),
        meta_new.born_tail_stamp == write_stamp,
        before.contains(meta_new.key.initial),
        before.contains(meta_new.owner.1@.initialized_at()),
        before.contains(consumer_start_new.thread_view()),
        consumer_start_new.value().0.valid(meta_new.share_id, remaining(key.slots)),
        consumer_start_new.value().0.resource() == meta_new.owner,
        consumer_start_new.value().1.id() == meta_new.key.reader,
        consumer_start_new.value().1@ == (Reader {
            consumed: meta_new.key.first, floor: meta_new.key.initial, hold: Hold::Free, taken: None, lent: None,
        }),
        succ_new.loc() == meta_new.owner.1@.chunk_value().successor_location(),
        succ_new.hist().is_max_timestamp(meta_new.successor_empty),
        succ_new.hist().get_value(meta_new.successor_empty) == Some(ptr::null_mut::<Chunk<T, S>>()),
        succ_new.get_timestamp(before) matches Some(sf) && meta_new.successor_empty <= sf,
        life_new.valid(),
        life_new.loaned_word.is_none(),
        life_new.instance == meta_new.instance,
        life_new.key == guarded_key(meta_new.key, meta_new.owner, meta_new.share_id),
        life_new.consumed == l / 2 && life_new.end == l / 2 + 1 && life_new.frozen.is_none(),
        life_new.marks.contains_key(l / 2),
        life_new.marks[l / 2]@.granted == seen_view,
        seen_view.contains(meta_new.key.initial),
    ensures
        gen_entry_valid(key, state, g_new),
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    let ghost prior_tail = prior_state.tail;
    let ghost prior_tails = prior_state.tails@;
    let ghost progress = state.tails@;
    assert(RESIZING == 1) by (compute);
    assert(INCREMENT == 2) by (compute);
    assert(prior_state.tails@.positions().contains_key(key.first_tail_stamp));
    assert(prior_state.ledger@.has_tail(key.first_tail_stamp));
    assert(prior_state.ledger@.generation_at(key.first_tail_stamp) == key.first_gen);
    assert(prior_state.generations.contains_key(key.first_gen)) by {
        reveal(tail_views_valid);
        assert(tail_views_valid(key, prior_tail, prior_tails, prior_state.ledger@, prior_state.generations));
        prior_tails.positions_cover(prior_tail);
        assert(represents(prior_tail.hist().value(key.first_tail_stamp), 0));
        assert(prior_tail.hist().value(key.first_tail_stamp) == 0);
        assert(0i64 & RESIZING == 0) by (compute);
    };
    assert(gen_entry_valid(key, prior_state, key.first_gen));
    assert(key.first_gen <= g_old);
    assert(g_new != key.first_gen);
    assert(state.tail.hist().thread_view(write_stamp) == store_view);
    ThreadView::contains_trans(store_view, before, meta_new.key.initial);
    ThreadView::contains_trans(store_view, before, meta_new.owner.1@.initialized_at());
    ThreadView::contains_trans(store_view, before, consumer_start_new.thread_view());
    succ_new.get_timestamp_monotonic(store_view, before);
    assert forall |p: int| #[trigger] life_new.marks.contains_key(p) && Some(p) != life_new.frozen implies {
        &&& life_new.marks[p]@.granted.contains(meta_new.key.initial)
        &&& exists |t: nat| #[trigger] progress.positions().contains_key(t)
            && 2 * (p + 1) <= progress.positions()[t]
            && view_covers_tail(
                progress, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                life_new.marks[p]@.granted, t,
            )
    } by {
        assert(p == l / 2);
        assert(life_new.marks[p]@.granted == seen_view);
        assert(seen_by(state.tail, seen_view, write_stamp));
        ThreadView::contains_trans(seen_view, before, installed_view);
        state.epoch.get_timestamp_monotonic(seen_view, installed_view);
        assert(seen_by(state.epoch, seen_view, e_inst));
        view_covers_tail_from_install(
            progress, state.tail, state.epochs@, state.epoch, key.words.window() as int,
            seen_view, write_stamp, e_inst,
        );
        assert(progress.positions().contains_key(write_stamp));
    };
}

#[verifier::spinoff_prover]
proof fn commit_finish_gen_entries<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    state: LiveState<T, S>,
    g_old: nat,
    g_new: nat,
    l: int,
    next_val: i64,
    tail_stamp: nat,
    write_stamp: nat,
    e_inst: nat,
    before: ThreadView,
    seen_view: ThreadView,
    store_view: ThreadView,
    installed_view: ThreadView,
    old_life: LiveSlots<T, S>,
    old_link_point: AtomicPointsTo<Marker<S>>,
    life_new: LiveSlots<T, S>,
    meta_new: GenFixed<T, S>,
    succ_new: AtomicPointsTo<*mut Chunk<T, S>>,
    consumer_start_new: ViewAt<ConsumerGenStart<T, S>>,
    link_word: AtomicPointsTo<Marker<S>>,
    link_handoff: ViewAt<FrozenLinkHandoff<T, S>>,
)
    requires
        live_inv(key, prior_state),
        !key.words.bounded(),
        g_old == prior_state.ledger@.generation_at(tail_stamp),
        g_old < g_new,
        tail_stamp == prior_state.tails@.tip(),
        write_stamp == tail_stamp + 1,
        prior_state.tails@.positions()[tail_stamp] == l + RESIZING,
        prior_state.generations.contains_key(g_old),
        !prior_state.generations.contains_key(g_new),
        state.tail.hist().is_max_timestamp(write_stamp),
        state.tails@.valid(state.tail),
        state.tails@.tip() == write_stamp,
        state.tails@.positions() == prior_state.tails@.positions().insert(write_stamp, l + INCREMENT),
        store_insert_history(prior_state.tail, state.tail, next_val, write_stamp, store_view),
        state.tail.hist().value(write_stamp) & RESIZING == 0,
        state.tail.get_timestamp(seen_view) matches Some(tf) && write_stamp <= tf,
        store_view.contains(before),
        seen_view.contains(before),
        before.contains(installed_view),
        state.epoch == prior_state.epoch,
        state.epochs == prior_state.epochs,
        state.epochs@.installed() == e_inst,
        state.epochs@.positions().contains_key(e_inst),
        state.epochs@.positions()[e_inst] == l + key.words.window(),
        state.epoch.get_timestamp(installed_view) matches Some(ef) && e_inst <= ef,
        state.consumer_auth@.gen_stamp == prior_state.consumer_auth@.gen_stamp,
        state.ledger@.generation_at(write_stamp) == g_new,
        state.ledger@.knows(g_new),
        state.ledger@.identity(g_new) == meta_new.owner.1@,
        state.ledger@.has_tail(write_stamp),
        forall |gx: nat| prior_state.ledger@.knows(gx) ==>
            #[trigger] state.ledger@.knows(gx) && state.ledger@.identity(gx) == prior_state.ledger@.identity(gx),
        forall |s: nat| prior_state.ledger@.has_tail(s) ==>
            #[trigger] state.ledger@.has_tail(s) && state.ledger@.generation_at(s) == prior_state.ledger@.generation_at(s),
        state.generations.dom() =~= prior_state.generations.dom().insert(g_new),
        forall |gx: nat| prior_state.generations.contains_key(gx) && gx != g_old ==>
            #[trigger] state.generations[gx] == prior_state.generations[gx],
        ({
            let old_before = GenEntry::from_parts(prior_state.generations[g_old]);
            let old_after = GenEntry::from_parts(state.generations[g_old]);
            let new_after = GenEntry::from_parts(state.generations[g_new]);
            &&& old_life == Life::from_parts(old_before.life)
            &&& old_before.link_point@ == Some(old_link_point)
            &&& old_after.fixed == old_before.fixed
            &&& old_after.instance == old_before.instance
            &&& old_after.life == old_before.life
            &&& old_after.link_point == old_before.link_point
            &&& old_after.link_word == Some(link_word)
            &&& old_after.successor == old_before.successor
            &&& old_after.consumer_start == old_before.consumer_start
            &&& old_after.link_handoff == Some(link_handoff)
            &&& new_after.fixed@ == meta_new
            &&& new_after.instance == meta_new.instance
            &&& Life::from_parts(new_after.life) == life_new
            &&& new_after.link_point@ is None
            &&& new_after.link_word is None
            &&& new_after.successor == Some(succ_new)
            &&& new_after.consumer_start == Some(consumer_start_new)
            &&& new_after.link_handoff is None
        }),
        meta_new.owner.0 == Some(meta_new.owner.1@),
        meta_new.owner.1@.binds(meta_new.pointer),
        meta_new.owner.1@.chunk_value().slot_values().len() == key.slots,
        S::accepts(meta_new.key, meta_new.owner.1@.chunk_value().slot_values()),
        0 <= meta_new.key.first && 2 * meta_new.key.first == l,
        meta_new.key.slots() == key.slots,
        forall |i: int| 0 <= i < key.slots ==>
            #[trigger] meta_new.key.cells[i] == S::physical_cell(meta_new.owner.1@.chunk_value().slot_values()[i]),
        meta_new.key.empty == S::link_vacancy(),
        S::is_link(meta_new.key.link),
        meta_new.born_tail_stamp == write_stamp,
        before.contains(meta_new.key.initial),
        before.contains(meta_new.owner.1@.initialized_at()),
        before.contains(consumer_start_new.thread_view()),
        consumer_start_new.value().0.valid(meta_new.share_id, remaining(key.slots)),
        consumer_start_new.value().0.resource() == meta_new.owner,
        consumer_start_new.value().1.id() == meta_new.key.reader,
        consumer_start_new.value().1@ == (Reader {
            consumed: meta_new.key.first, floor: meta_new.key.initial, hold: Hold::Free, taken: None, lent: None,
        }),
        succ_new.loc() == meta_new.owner.1@.chunk_value().successor_location(),
        succ_new.hist().is_max_timestamp(meta_new.successor_empty),
        succ_new.hist().get_value(meta_new.successor_empty) == Some(ptr::null_mut::<Chunk<T, S>>()),
        succ_new.get_timestamp(before) matches Some(sf) && meta_new.successor_empty <= sf,
        life_new.valid(),
        life_new.loaned_word.is_none(),
        life_new.instance == meta_new.instance,
        life_new.key == guarded_key(meta_new.key, meta_new.owner, meta_new.share_id),
        life_new.consumed == l / 2 && life_new.end == l / 2 + 1 && life_new.frozen.is_none(),
        life_new.marks.contains_key(l / 2),
        life_new.marks[l / 2]@.granted == seen_view,
        seen_view.contains(meta_new.key.initial),
        before.contains(link_handoff.thread_view()),
        before.contains(link_handoff.value().publication@.receipt().message_view),
        before.contains(link_handoff.value().succ_stored_at),
        link_handoff.value().next_gen == g_new,
        link_handoff.value().freeze_stamp == tail_stamp,
        link_handoff.value().successor.loc() == GenEntry::from_parts(prior_state.generations[g_old]).fixed@.owner.1@.chunk_value().successor_location(),
        link_handoff.value().successor.hist().is_max_timestamp(link_handoff.value().succ_stamp),
        link_handoff.value().successor.hist().get_value(link_handoff.value().succ_stamp) == Some(meta_new.pointer),
        link_handoff.value().successor.get_timestamp(link_handoff.value().succ_stored_at) matches Some(sf)
            && link_handoff.value().succ_stamp <= sf,
        link_handoff.value().publication@.recorded_by(link_word),
        S::is_link(link_handoff.value().publication@.marker()),
        link_word.hist().is_max_timestamp(link_handoff.value().publication@.receipt().timestamp),
        link_word.get_timestamp(before) matches Some(lf)
            && link_handoff.value().publication@.receipt().timestamp <= lf,
        store_insert_history(
            old_link_point, link_word, link_handoff.value().publication@.marker(),
            link_handoff.value().publication@.receipt().timestamp,
            link_handoff.value().publication@.receipt().message_view,
        ),
    ensures
        forall |gx: nat| #[trigger] state.generations.contains_key(gx) ==> gen_entry_valid(key, state, gx),
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    let ghost prior_tail = prior_state.tail;
    let ghost prior_tails = prior_state.tails@;
    let ghost progress = state.tails@;
    let ghost ledger = state.ledger@;
    assert(RESIZING == 1) by (compute);
    assert(INCREMENT == 2) by (compute);
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, state, gx) by {
        if gx == g_new {
            commit_finish_gen_entry_new(
                key, prior_state, state, g_old, g_new, l, next_val, tail_stamp, write_stamp, e_inst,
                before, seen_view, store_view, installed_view, life_new, meta_new, succ_new, consumer_start_new,
            );
        } else {
            assert(prior_state.generations.contains_key(gx));
            assert(gen_entry_valid(key, prior_state, gx));
            let eg_after = GenEntry::from_parts(state.generations[gx]);
            let eg_before = GenEntry::from_parts(prior_state.generations[gx]);
            let f = eg_after.fixed@;
            let l_after = Life::from_parts(eg_after.life);
            let l_before = Life::from_parts(eg_before.life);
            assert(ledger.knows(gx));
            assert(ledger.has_tail(f.born_tail_stamp));
            prior_tails.positions_cover(prior_tail);
            assert(prior_tail.hist().contains_timestamp(f.born_tail_stamp));
            assert(f.born_tail_stamp != write_stamp);
            assert forall |p: int| #[trigger] l_after.marks.contains_key(p) && Some(p) != l_after.frozen implies {
                &&& l_after.marks[p]@.granted.contains(f.key.initial)
                &&& exists |t: nat| #[trigger] progress.positions().contains_key(t)
                    && 2 * (p + 1) <= progress.positions()[t]
                    && view_covers_tail(
                        progress, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                        l_after.marks[p]@.granted, t,
                    )
            } by {
                let t = choose |t: nat| #[trigger] prior_tails.positions().contains_key(t)
                    && 2 * (p + 1) <= prior_tails.positions()[t]
                    && view_covers_tail(
                        prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int,
                        l_before.marks[p]@.granted, t,
                    );
                view_covers_tail_after_tail_write(
                    prior_tails, prior_tail, progress, state.tail, state.epochs@, state.epoch,
                    key.words.window() as int, l_before.marks[p]@.granted, t,
                    next_val, write_stamp, store_view, l + INCREMENT,
                );
                assert(progress.positions().contains_key(t));
            };
            if gx == g_old {
                let lh = link_handoff.value();
                assert(old_life.frozen == Some(l / 2));
                assert(lh.next_gen == g_new);
                assert(lh.freeze_stamp == tail_stamp);
                ThreadView::contains_trans(store_view, before, link_handoff.thread_view());
                ThreadView::contains_trans(store_view, before, lh.publication@.receipt().message_view);
                ThreadView::contains_trans(store_view, before, lh.succ_stored_at);
                link_word.get_timestamp_monotonic(store_view, before);
                assert(old_link_point.loc() == f.key.cells[f.key.index(l / 2) as int]) by {
                    let full_old = old_life.with_link_word(Some(old_link_point));
                    assert(full_old.valid());
                    full_old.key.index_is_mod(l / 2);
                    full_old.slot_words(full_old.key.index(l / 2));
                };
            } else if eg_after.link_handoff.is_some() {
                let lh = eg_after.link_handoff.unwrap().value();
                assert(prior_tail.hist().contains_timestamp(lh.freeze_stamp));
                assert(lh.freeze_stamp != write_stamp);
                assert(prior_tail.hist().contains_timestamp((lh.freeze_stamp - 1) as nat));
                assert((lh.freeze_stamp - 1) as nat != write_stamp);
                let next_f = GenEntry::from_parts(prior_state.generations[lh.next_gen]).fixed@;
                assert(prior_tail.hist().contains_timestamp(next_f.born_tail_stamp));
                assert(next_f.born_tail_stamp != write_stamp);
            }
        }
    };
}

/// Commits the reopening Release fetch_add inside `mp_finish_shared` (1 budget unit spent):
/// installs `g_new` (built pre-reopen from `VacantChunk`), retains all prior generations,
/// deposits `link_handoff` on `g_old` and `consumer_start` on `g_new`, restores `take` & `phase_var`,
/// and claims the resizer's own 1-item `LiveBatch` at `L / 2`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_finish<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked phase_tok: ResizePhaseTok<T, S>,
    tracked progress: MpTailHistory,
    tracked budget: &mut CycleBudgetTok,
    tracked claim: ResizeClaim,
    tracked take: SideRight,
    tracked link_word: AtomicPointsTo<Marker<S>>,
    tracked link_handoff: ViewAt<FrozenLinkHandoff<T, S>>,
    tracked life_new: LiveSlots<T, S>,
    tracked succ_new: AtomicPointsTo<*mut Chunk<T, S>>,
    succ_empty_new: nat,
    tracked consumer_start_new: ViewAt<ConsumerGenStart<T, S>>,
    meta_new: GenFixed<T, S>,
    tracked witness: &mut LiveWitness<T, S>,
    tracked seen: ViewSeen,
    before: ThreadView,
    previous: i64,
    event: UpdateData,
) -> (tracked out: (LiveBatch<T, S>, TailRead))
    requires
        live_inv(key, prior_state),
        !key.words.bounded(),
        *old(state) == (LiveState { tail: old(state).tail, ..prior_state }),
        key.observer == witness_id(*old(witness)),
        old(witness).is_some() ==> prior_state.auth.unwrap()@ == old(witness).unwrap()@,
        phase_tok.id() == key.phase_id,
        phase_tok@.frozen_at == Some(claim.sample().logical_tail),
        phase_tok@.freeze_stamp == Some(claim.freeze().load_timestamp + 1),
        phase_tok@.freeze_view == Some(claim.freeze().store_message_view),
        phase_tok@.freeze_link_point.is_some(),
        phase_tok@.installed_epoch == Some((claim.installed().unwrap().0.timestamp, claim.installed().unwrap().1)),
        phase_tok@.staged_gen.is_some(),
        phase_tok@.staged_lease == Some(meta_new.owner.1@),
        claim.installed().is_some(),
        claim.linked().is_some(),
        old(budget).instance_id() == key.cycle.id(),
        old(budget).count() >= RESIZING as nat,
        event.load_timestamp == claim.freeze().load_timestamp + 1,
        previous == claim.sample().ticket | RESIZING,
        wrapping_add(previous, RESIZING) & RESIZING == 0,
        before.contains(claim.freeze().store_message_view),
        before.contains(claim.installed().unwrap().1),
        event.store_message_view.contains(claim.installed().unwrap().1),
        progress.valid(old(state).tail),
        progress.tip() == event.load_timestamp + 1,
        progress.positions() == prior_state.tails@.positions().insert(
            progress.tip(), claim.sample().logical_tail + INCREMENT,
        ),
        update_success(prior_state.tail, old(state).tail, before, seen@,
            previous, wrapping_add(previous, RESIZING), Ordering::Release, event),
        ({
            let g_new = phase_tok@.staged_gen.unwrap();
            let slots = meta_new.owner.1@.chunk_value().slot_values();
            let lh = link_handoff.value();
            let prior_lp = phase_tok@.freeze_link_point.unwrap();
            &&& meta_new.owner.0 == Some(meta_new.owner.1@)
            &&& meta_new.owner.1@.binds(meta_new.pointer)
            &&& slots.len() == key.slots
            &&& S::accepts(meta_new.key, slots)
            &&& meta_new.key.first == claim.sample().logical_tail / 2
            &&& meta_new.key.slots() == key.slots
            &&& forall |i: int| 0 <= i < key.slots ==> #[trigger] meta_new.key.cells[i] == S::physical_cell(slots[i])
            &&& meta_new.key.empty == S::link_vacancy()
            &&& S::is_link(meta_new.key.link)
            &&& meta_new.instance == life_new.instance
            &&& meta_new.born_tail_stamp == event.load_timestamp + 1
            &&& meta_new.born_epoch_stamp == claim.installed().unwrap().0.timestamp
            &&& meta_new.successor_empty == succ_empty_new
            &&& life_new.valid()
            &&& life_new.key == guarded_key(meta_new.key, meta_new.owner, meta_new.share_id)
            &&& life_new.consumed == meta_new.key.first
            &&& life_new.end == meta_new.key.first
            &&& life_new.frozen.is_none()
            &&& succ_new.loc() == meta_new.owner.1@.chunk_value().successor_location()
            &&& succ_new.hist().is_max_timestamp(succ_empty_new)
            &&& succ_new.hist().get_value(succ_empty_new) == Some(ptr::null_mut::<Chunk<T, S>>())
            &&& sees_latest(succ_new, before, succ_empty_new)
            &&& before.contains(meta_new.owner.1@.initialized_at())
            &&& before.contains(meta_new.key.initial)
            &&& before.contains(consumer_start_new.thread_view())
            &&& consumer_start_new.value().0.valid(meta_new.share_id, remaining(key.slots))
            &&& consumer_start_new.value().0.resource() == meta_new.owner
            &&& consumer_start_new.value().1.id() == meta_new.key.reader
            &&& consumer_start_new.value().1@ == (Reader {
                consumed: meta_new.key.first, floor: meta_new.key.initial,
                hold: Hold::Free, taken: None, lent: None,
            })
            &&& before.contains(link_handoff.thread_view())
            &&& lh.next_gen == g_new
            &&& lh.freeze_stamp == claim.freeze().load_timestamp + 1
            &&& lh.publication@.recorded_by(link_word)
            &&& S::is_link(lh.publication@.marker())
            &&& link_word.hist().is_max_timestamp(lh.publication@.receipt().timestamp)
            &&& before.contains(lh.publication@.receipt().message_view)
            &&& link_word.get_timestamp(before) matches Some(lf) && lh.publication@.receipt().timestamp <= lf
            &&& store_insert_history(
                prior_lp, link_word, lh.publication@.marker(),
                lh.publication@.receipt().timestamp, lh.publication@.receipt().message_view,
            )
            &&& phase_tok@.freeze_successor_loc == Some(claim.sample().successor_cell)
            &&& lh.successor.loc() == claim.sample().successor_cell
            &&& lh.successor.hist().is_max_timestamp(lh.succ_stamp)
            &&& lh.successor.hist().get_value(lh.succ_stamp) == Some(meta_new.pointer)
            &&& lh.successor.get_timestamp(lh.succ_stored_at) matches Some(sf) && lh.succ_stamp <= sf
            &&& before.contains(lh.succ_stored_at)
            &&& prior_state.chunk_word.unwrap().get_timestamp(before) matches Some(f) && g_new <= f
            &&& take.id() == key.take_id.unwrap() && !take@.pending && before.contains(take@.view)
        }),
    ensures
        live_inv(key, *final(state)),
        final(state).tail == old(state).tail,
        final(state).tails@ == progress,
        final(state).epoch == prior_state.epoch,
        final(state).epochs == prior_state.epochs,
        final(state).chunk_word == prior_state.chunk_word,
        final(state).head == prior_state.head,
        witness_id(*final(witness)) == witness_id(*old(witness)),
        final(budget).instance_id() == key.cycle.id(),
        final(budget).count() == old(budget).count() - RESIZING as nat,
        out.0.1@ == phase_tok@.staged_gen.unwrap(),
        out.0.2@ == meta_new,
        key.batch_ok(out.0, meta_new.pointer, claim.sample().logical_tail, INCREMENT as int, seen@),
        observations::issued(out.1, key.tail_reads),
        out.1.1@.0.observation().seen == seen@,
        out.1.1@.1 == claim.sample().logical_tail + RESIZING,
        old(witness).is_some() ==> final(witness).unwrap()@ == final(state).snapshot(key),
{
    reveal(live_inv);
    broadcast use tail_reservation;
    let tracked mut phase_tok = phase_tok;
    state.phase_auth.agree(&phase_tok);
    let ghost prior_tail = prior_state.tail;
    let ghost prior_tails = prior_state.tails@;
    let ghost chunk_pt = prior_state.chunk_word.unwrap();
    let ghost head = HeadRight::from_parts(prior_state.head);
    let ghost tail_stamp = event.load_timestamp;
    let ghost write_stamp = tail_stamp + 1;
    let ghost l = claim.sample().logical_tail;
    let ghost g_old = prior_state.ledger@.generation_at(tail_stamp);
    let ghost g_new = phase_tok@.staged_gen.unwrap();
    let ghost next_val = wrapping_add(previous, RESIZING);

    resizing_is_set(claim.sample().ticket);
    release_update_facts(prior_tail, state.tail, before, seen@, previous, next_val, event);
    ThreadView::contains_trans(event.store_message_view, before, claim.installed().unwrap().1);

    let tracked spent = budget.split(RESIZING as nat);
    state.cycle_inst.spend_tail(RESIZING as nat, &mut state.cycle_tail, spent);

    let ghost e_inst = claim.installed().unwrap().0.timestamp;
    assert(state.epochs@.installed() == e_inst);
    assert(state.epochs@.positions()[e_inst] == l + key.words.window());
    assert(INCREMENT == 2) by (compute);
    assert(l + INCREMENT <= l + key.words.window());
    assert(seen_by(state.epoch, claim.installed().unwrap().1, e_inst));
    unfrozen_append_keeps(
        prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int,
        progress, state.tail, next_val, write_stamp, event.store_message_view,
        l + INCREMENT, e_inst, claim.installed().unwrap().1,
    );
    head_covered_live_after_tail_write(
        prior_tails, prior_tail, progress, state.tail, state.epochs@, state.epoch,
        key.words.window() as int, head, next_val, write_stamp, event.store_message_view, l + INCREMENT,
    );
    observations::preserve_word(
        state.tail_reads, state.tail_reads_inst, prior_tail, prior_tails.positions(),
        state.tail, progress.positions(), next_val, write_stamp, event.store_message_view, l + INCREMENT,
    );
    observations::preserve_start_bound(
        state.start_bounds, state.start_bounds_inst, prior_tail, prior_tails.positions(),
        state.tail, progress.positions(), next_val, write_stamp, event.store_message_view, l + INCREMENT,
    );

    let tracked mut ledger = ChunkGenerations::unpack_ledger(state.ledger);
    ledger.reopen(chunk_pt, prior_tail, state.tail, before, seen@, previous, next_val, event);
    assert(ledger.knows(g_new));
    assert(ledger.identity(g_new) == prior_state.ledger@.identity(g_new));
    assert(ledger.generation_at(write_stamp) == g_new);
    assert(g_old < g_new);

    let tracked old_parts = state.generations.tracked_remove(g_old);
    let tracked mut old_entry = GenEntry::unpack(old_parts);
    let ghost old_life = Life::from_parts(old_entry.life);
    let ghost old_link_point = old_entry.link_point@.unwrap();
    assert(phase_tok@.freeze_link_point == Some(old_link_point));
    old_entry.link_word = Some(link_word);
    old_entry.link_handoff = Some(link_handoff);
    state.generations.tracked_insert(g_old, old_entry.pack());

    let tracked mut life_new = life_new;
    let tracked winner = TailReservation {
        interval: (key.words.tail(), write_stamp, l, l + INCREMENT),
    };
    life_new.first_round_seen();
    ThreadView::contains_trans(seen@, before, meta_new.key.initial);
    ThreadView::contains_trans(seen@, before, meta_new.owner.1@.initialized_at());
    meta_new.key.index_is_mod(l / 2);
    assert(0 <= (l / 2) % meta_new.key.slots() < meta_new.key.slots()) by (nonlinear_arith)
        requires meta_new.key.slots() > 0;
    let tracked (slot_grant, vac) = ledger.claim_live_slot(
        &winner, g_new, meta_new.owner, &mut life_new, meta_new.key, meta_new.share_id, seen,
    );
    let tracked inst_new = life_new.instance.clone();
    let tracked batch_inst = inst_new.clone();
    let tracked new_entry = GenEntry {
        fixed: Ghost(meta_new),
        instance: inst_new,
        life: life_new.pack(),
        link_point: Ghost(None),
        link_word: None,
        successor: Some(succ_new),
        consumer_start: Some(consumer_start_new),
        link_handoff: None,
    };
    assert(!prior_state.generations.contains_key(g_new)) by {
        reveal(gen_entry_valid_fields);
        if prior_state.generations.contains_key(g_new) {
            assert(gen_entry_valid(key, prior_state, g_new));
            assert(g_new <= g_old);
        }
    };
    state.generations.tracked_insert(g_new, new_entry.pack());
    let ghost old_gen_map = gen_fixed_map(prior_state.generations);
    let ghost new_gen_map = gen_fixed_map(state.generations);
    assert(new_gen_map =~= old_gen_map.insert(g_new, meta_new));
    observations::preserve_gen(state.gen_log, state.gen_log_inst, old_gen_map, g_new, meta_new);
    let tracked gen_receipt = observations::register_gen(&mut state.gen_log, &state.gen_log_inst, new_gen_map, g_new, meta_new);

    state.tails = Ghost(progress);
    state.ledger = Ghost(ledger);
    state.take = Some(take);
    state.phase_auth.update(&mut phase_tok, ResizePhase::<T, S> {
        frozen_at: None,
        freeze_stamp: None,
        freeze_ticket: None,
        freeze_view: None,
        freeze_epoch_stamp: None,
        freeze_link_point: None,
        freeze_successor_loc: None,
        installed_epoch: None,
        staged_gen: None,
        staged_lease: None,
        staged_view: None,
        epoch_reuse_floor: l,
    });
    state.phase_var = Some(phase_tok);
    if witness.is_some() {
        let ghost snap = state.snapshot(key);
        state.auth.tracked_borrow_mut().update(witness.tracked_borrow_mut(), snap);
    }

    assert(words_valid(key, *state)) by {
        prior_tails.positions_cover(prior_tail);
        assert(prior_tail.hist().contains_timestamp(key.first_tail_stamp));
        assert(key.first_tail_stamp != write_stamp);
        assert(ledger.has_tail(key.first_tail_stamp));
        assert(ledger.knows(key.first_gen));
        assert(state.tail.get_timestamp(event.store_message_view) matches Some(f) && write_stamp <= f);
        state.tail.get_timestamp_loc(prior_tail, key.base);
        assert forall |s: nat| #[trigger] progress.positions().contains_key(s) implies
            (state.tail.get_timestamp(state.tail.hist().thread_view(s)) matches Some(f) && s <= f) by {
            if s != write_stamp {
                assert(prior_tails.positions().contains_key(s));
                state.tail.get_timestamp_loc(prior_tail, prior_tail.hist().thread_view(s));
            }
        };
        reveal(tail_views_monotone);
        assert forall |s1: nat, s2: nat|
            #[trigger] progress.positions().contains_key(s1)
            && #[trigger] progress.positions().contains_key(s2)
            && s1 <= s2
            implies state.tail.hist().thread_view(s2).contains(state.tail.hist().thread_view(s1)) by {
            if s2 != write_stamp {
                assert(prior_tails.positions().contains_key(s2));
                assert(prior_tail.hist().contains_timestamp(s2));
                assert(s2 <= tail_stamp);
                assert(s1 != write_stamp);
                assert(prior_tails.positions().contains_key(s1) && prior_tails.positions().contains_key(s2));
            } else if s1 == write_stamp {
                ThreadView::contains_refl(event.store_message_view);
            } else {
                assert(prior_tails.positions().contains_key(s1));
                assert(s1 <= tail_stamp);
                assert(prior_tail.hist().thread_view(tail_stamp).contains(prior_tail.hist().thread_view(s1)));
                ThreadView::contains_trans(event.store_message_view, event.load_message_view, prior_tail.hist().thread_view(s1));
            }
        };
    };
    assert(phase_valid(key, *state)) by {
        ThreadView::contains_trans(event.store_message_view, before, take@.view);
    };
    assert(consumer_valid(key, *state)) by {
        view_covers_tail_seen(
            prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int,
            state.consumer_auth@.gen_cover_view, state.consumer_auth@.gen_cover_stamp,
        );
        prior_tails.positions_cover(prior_tail);
        assert(prior_tail.hist().contains_timestamp(state.consumer_auth@.gen_cover_stamp));
        assert(state.consumer_auth@.gen_cover_stamp != write_stamp);
        view_covers_tail_after_tail_write(
            prior_tails, prior_tail, progress, state.tail, state.epochs@, state.epoch,
            key.words.window() as int, state.consumer_auth@.gen_cover_view,
            state.consumer_auth@.gen_cover_stamp, next_val, write_stamp, event.store_message_view,
            l + INCREMENT,
        );
        let c = state.consumer_auth@;
        assert(c.gen_stamp <= g_old);
        assert(c.gen_stamp < g_new);
        if c.gen_stamp == g_old {
            assert(c.gen_consumed == old_life.consumed);
            assert(old_life.frozen == Some(l / 2));
            assert(old_life.valid_with_link(Some(old_link_point))) by {
                reveal(gen_entry_valid_fields);
                assert(gen_entry_valid(key, prior_state, g_old));
            };
            assert(old_life.consumed <= l / 2);
        } else {
            assert(c.gen_consumed <= GenEntry::from_parts(prior_state.generations[g_old]).fixed@.key.first);
            assert(2 * GenEntry::from_parts(prior_state.generations[g_old]).fixed@.key.first <= l);
        }
    };
    assert(RESIZING == 1) by (compute);
    assert(INCREMENT == 2) by (compute);
    progress.positions_cover(state.tail);
    commit_finish_gen_entries(
        key, prior_state, *state, g_old, g_new, l, next_val, tail_stamp, write_stamp, e_inst,
        before, seen@, event.store_message_view, claim.installed().unwrap().1,
        old_life, old_link_point, life_new, meta_new, succ_new, consumer_start_new, link_word, link_handoff,
    );
    assert(gen_intervals_valid(state.generations)) by {
        reveal(gen_intervals_valid);
        assert forall |g1: nat, g2: nat|
            #[trigger] state.generations.contains_key(g1)
            && #[trigger] state.generations.contains_key(g2)
            && g1 < g2 implies {
            let e1 = GenEntry::from_parts(state.generations[g1]);
            let l1 = Life::from_parts(e1.life);
            let f2 = GenEntry::from_parts(state.generations[g2]).fixed@;
            &&& l1.frozen matches Some(fr)
            &&& l1.key.first < fr <= f2.key.first
            &&& l1.end == fr + 1
            &&& (e1.link_handoff matches Some(lh) ==> lh.value().next_gen <= g2)
        } by {
            if g2 == g_new {
                assert(prior_state.generations.contains_key(g1));
                assert(g1 <= g_old) by {
                    reveal(gen_entry_valid_fields);
                    assert(gen_entry_valid(key, prior_state, g1));
                };
                if g1 == g_old {
                    assert(old_life.frozen == Some(l / 2));
                    assert(old_life.key.first == GenEntry::from_parts(prior_state.generations[g_old]).fixed@.key.first) by {
                        reveal(gen_entry_valid_fields);
                        assert(gen_entry_valid(key, prior_state, g_old));
                    };
                    assert(2 * old_life.key.first < l);
                    assert(old_life.key.first < l / 2);
                    assert(old_life.end == l / 2 + 1);
                } else {
                    assert(gen_intervals_valid(prior_state.generations));
                    let e1 = GenEntry::from_parts(state.generations[g1]);
                    let l1 = Life::from_parts(e1.life);
                    let e_old = GenEntry::from_parts(prior_state.generations[g_old]);
                    assert(l1.frozen matches Some(fr1) && fr1 <= e_old.fixed@.key.first);
                    assert(2 * e_old.fixed@.key.first < l);
                    if e1.link_handoff.is_some() {
                        assert(e1.link_handoff.unwrap().value().next_gen <= g_old < g_new);
                    }
                }
            } else {
                assert(prior_state.generations.contains_key(g2));
                assert(g2 <= g_old) by {
                    reveal(gen_entry_valid_fields);
                    assert(gen_entry_valid(key, prior_state, g2));
                };
                assert(g1 < g_new);
                assert(prior_state.generations.contains_key(g1));
                assert(g1 != g_old);
                assert(state.generations[g1] == prior_state.generations[g1]);
                assert(gen_intervals_valid(prior_state.generations));
            }
        };
    };
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value())) by {
        reveal(pub_valid);
        assert forall |p: int| #[trigger] state.pub_table@.contains_key(p) implies {
            let (gp, mid, it, pv) = state.pub_table@[p];
            &&& 0 <= p
            &&& state.pub_slots_map.value().contains_key(p)
            &&& state.pub_slots_map.value()[p] == (gp, mid)
            &&& state.generations.contains_key(gp)
            &&& ({
                let eg = GenEntry::from_parts(state.generations[gp]);
                let lx = Life::from_parts(eg.life);
                let slot = eg.fixed@.key.index(p);
                &&& eg.fixed@.key.first <= p < lx.end
                &&& (lx.frozen matches Some(fr) ==> p < fr)
                &&& lx.marks.contains_key(p)
                &&& lx.marks[p].id() == mid
                &&& pv.contains(lx.marks[p]@.granted)
                &&& !(lx.state(p) is Claimed)
                &&& (lx.records.contains_key(p) ==> S::item(lx.records[p].0) == it)
                &&& (lx.state(p) is Published ==> {
                    let full = lx.with_link_word(eg.link_point@);
                    &&& full.messages[slot] matches Some(msg)
                    &&& full.points[slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f
                })
            })
        } by {
            assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
            let (gp, _, _, _) = state.pub_table@[p];
            assert(prior_state.generations.contains_key(gp));
            assert(gp != g_new);
        };
    };
    assert(active_gen_valid(key, *state)) by {
        assert(RESIZING == 1) by (compute);
        head_covered_live_at(
            prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int, head, head.tip(),
        );
        let covering = choose |t: nat| #![trigger prior_tails.positions()[t]]
            head.positions()[head.tip()] <= prior_tails.positions()[t]
            && view_covers_tail(
                prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int,
                head.word().hist().thread_view(head.tip()), t,
            );
        view_covers_tail_seen(
            prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int,
            head.word().hist().thread_view(head.tip()), covering,
        );
        prior_tails.positions_cover(prior_tail);
        assert(prior_tail.hist().contains_timestamp(covering));
        assert(covering < prior_tails.tip());
        assert(prior_tails.positions()[covering] < l + RESIZING);
        assert(head.positions()[head.tip()] <= l);
        assert(head_carries_vacated(life_new, head)) by {
            assert forall |h: nat, i: usize|
                #![trigger head.positions()[h], life_new.vacated[i]]
                head.positions().contains_key(h) && i < life_new.key.slots()
                && life_new.key.first <= life_new.vacated[i].ticket
                && 2 * life_new.vacated[i].ticket < head.positions()[h]
                implies head.word().hist().thread_view(h).contains(life_new.vacated[i].seen) by {
                assert(head.word().hist().contains_timestamp(h));
                assert(h <= head.tip());
                if h < head.tip() {
                    assert(head.positions()[h] <= head.positions()[head.tip()]);
                }
                assert(head.positions()[h] <= l);
                assert(2 * life_new.key.first == l);
            };
        };
    };
    assert(tail_views_valid(key, state.tail, progress, ledger, state.generations)) by {
        reveal(tail_views_valid);
        assert(tail_views_valid(key, prior_tail, prior_tails, prior_state.ledger@, prior_state.generations));
        assert forall |s: nat| #[trigger] progress.positions().contains_key(s)
            && state.tail.hist().value(s) & RESIZING == 0 implies {
            let gs = ledger.generation_at(s);
            let eg = GenEntry::from_parts(state.generations[gs]);
            &&& ledger.has_tail(s)
            &&& state.generations.contains_key(gs)
            &&& (gs == key.first_gen || state.tail.hist().thread_view(s).contains(eg.fixed@.key.initial))
            &&& (gs == key.first_gen || eg.successor.is_none()
                || (eg.successor.unwrap().get_timestamp(state.tail.hist().thread_view(s)) matches Some(f)
                    && eg.fixed@.successor_empty <= f))
        } by {
            if s != write_stamp {
                assert(prior_tails.positions().contains_key(s));
                assert(ledger.has_tail(s));
                let gs = ledger.generation_at(s);
                assert(GenEntry::from_parts(state.generations[gs]).fixed == GenEntry::from_parts(prior_state.generations[gs]).fixed);
                assert(GenEntry::from_parts(state.generations[gs]).successor == GenEntry::from_parts(prior_state.generations[gs]).successor);
            } else {
                ThreadView::contains_trans(event.store_message_view, before, meta_new.key.initial);
                succ_new.get_timestamp_monotonic(event.store_message_view, before);
            }
        };
    };
    assert(epoch_reuse_valid(key, *state));
    prior_tails.positions_cover(prior_tail);
    assert(prior_tails.positions().contains_key(tail_stamp));
    assert(progress.positions().contains_key(tail_stamp));
    let ghost freeze_ev = TicketEvidence { observation: TicketObservation {
        word: key.words.tail(), ticket: previous, stamp: tail_stamp,
        message: claim.freeze().store_message_view, seen: seen@,
    } };
    ThreadView::contains_trans(seen@, before, claim.freeze().store_message_view);
    assert(prior_tail.hist().get(tail_stamp) == Some((previous, claim.freeze().store_message_view)));
    assert(state.tail.hist().get(tail_stamp) == Some((previous, claim.freeze().store_message_view)));
    assert(state.tail.get_timestamp(seen@) matches Some(f) && tail_stamp <= f);
    assert(freeze_ev.recorded(state.tail, seen@));
    let tracked end_read = observations::register_word(
        &mut state.tail_reads, &state.tail_reads_inst, state.tail, progress.positions(), freeze_ev,
    );
    assert(logs_valid(key, *state));
    assert(cycle_valid(key, *state));
    assert(observer_valid(key, *state));

    let tracked mut grants = Map::tracked_empty();
    grants.tracked_insert(l / 2, (slot_grant, vac, gen_receipt));
    ((winner, Ghost(g_new), Ghost(meta_new), batch_inst, grants), end_read)
}

/// Commits a consumer head Release store inside `mp_publish_head_shared`, using the consumer's
/// internal covering tail stamp and returning an authenticated `HeadRead`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_head_release<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked consumer_tok: &mut ConsumerHeadTok,
    value: i64,
    pos: int,
    before: ThreadView,
    after: ThreadView,
    write: StoreData,
    tracked witness: &mut LiveWitness<T, S>,
) -> (tracked out: HeadRead)
    requires
        live_inv(key, prior_state),
        *old(state) == (LiveState { head: old(state).head, ..prior_state }),
        key.observer == witness_id(*old(witness)),
        old(witness).is_some() ==> prior_state.auth.unwrap()@ == old(witness).unwrap()@,
        old(consumer_tok).id() == key.consumer_id,
        before.contains(old(consumer_tok)@.head_view),
        before.contains(old(consumer_tok)@.gen_cover_view),
        old(consumer_tok)@.head_pos <= pos <= 2 * old(consumer_tok)@.gen_consumed,
        forall |i: usize| i < key.slots
            && #[trigger] old(consumer_tok)@.gen_vacated.contains_key(i)
            && 2 * old(consumer_tok)@.gen_vacated[i].ticket < pos
            ==> before.contains(old(consumer_tok)@.gen_vacated[i].seen),
        HeadRight::from_parts(old(state).head).valid(),
        HeadRight::from_parts(old(state).head).word().loc() == key.words.head(),
        HeadRight::from_parts(old(state).head).tip() == write.timestamp,
        HeadRight::from_parts(old(state).head).positions()
            == HeadRight::from_parts(prior_state.head).positions().insert(write.timestamp, pos),
        sees_latest(HeadRight::from_parts(old(state).head).word(), after, write.timestamp),
        write.order == Ordering::Release,
        store_release(HeadRight::from_parts(prior_state.head).word(), HeadRight::from_parts(old(state).head).word(),
            before, after, value, write.timestamp, write.message_view),
    ensures
        live_inv(key, *final(state)),
        final(state).tail == prior_state.tail,
        final(state).tails == prior_state.tails,
        final(state).epoch == prior_state.epoch,
        final(state).epochs == prior_state.epochs,
        final(state).head == old(state).head,
        witness_id(*final(witness)) == witness_id(*old(witness)),
        final(consumer_tok).id() == key.consumer_id,
        final(consumer_tok)@ == (ConsumerHeadState {
            head_tip: write.timestamp, head_pos: pos, head_view: after, ..old(consumer_tok)@
        }),
        observations::issued(out, key.head_reads),
        out.1@.0.observation().word == key.words.head(),
        out.1@.0.observation().ticket == value,
        out.1@.0.observation().stamp == write.timestamp,
        out.1@.0.observation().message == write.message_view,
        out.1@.0.observation().seen == after,
        out.1@.1 == pos,
        old(witness).is_some() ==> final(witness).unwrap()@ == final(state).snapshot(key),
{
    reveal(live_inv);
    let ghost head_after = HeadRight::from_parts(state.head);
    state.consumer_auth.agree(consumer_tok);
    let ghost prior_c = prior_state.consumer_auth@;
    let ghost covering = prior_c.gen_cover_stamp;
    ThreadView::contains_strict_contains(after, before);
    assert(write.message_view == after);
    ThreadView::contains_trans(write.message_view, before, prior_c.gen_cover_view);
    ThreadView::contains_trans(after, before, prior_c.head_view);
    ThreadView::contains_trans(after, prior_c.head_view, key.base);
    view_covers_tail_monotonic(
        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
        prior_c.gen_cover_view, write.message_view, covering,
    );

    let ghost prior_head = HeadRight::from_parts(prior_state.head);
    head_live_append_keeps(
        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
        prior_head, head_after, value, write.timestamp, write.message_view, covering,
    );
    observations::preserve_word(
        state.head_reads, state.head_reads_inst, prior_head.word(), prior_head.positions(),
        head_after.word(), head_after.positions(), value, write.timestamp, write.message_view, pos,
    );
    let ghost hr_ev = TicketEvidence { observation: TicketObservation {
        word: key.words.head(), ticket: value, stamp: write.timestamp,
        message: write.message_view, seen: after,
    } };
    assert(head_after.word().hist().get(write.timestamp) == Some((value, write.message_view)));
    assert(hr_ev.recorded(head_after.word(), after));
    let tracked out = observations::register_word(
        &mut state.head_reads, &state.head_reads_inst, head_after.word(), head_after.positions(), hr_ev,
    );
    state.consumer_auth.update(consumer_tok, ConsumerHeadState {
        head_tip: write.timestamp,
        head_pos: pos,
        head_view: after,
        ..prior_c
    });
    if witness.is_some() {
        let ghost snap = state.snapshot(key);
        state.auth.tracked_borrow_mut().update(witness.tracked_borrow_mut(), snap);
    }

    assert(words_valid(key, *state)) by {
        head_after.word().get_timestamp_loc(prior_head.word(), key.base);
    };
    assert(phase_valid(key, *state));
    assert(consumer_valid(key, *state));
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, *state, gx) by {
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
    };
    assert(gen_intervals_valid(state.generations));
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()));
    assert(active_gen_valid(key, *state)) by {
        if state.tail.hist().value(state.tails@.tip()) & RESIZING == 0 {
            let g = state.ledger@.generation_at(state.tails@.tip());
            let eg = GenEntry::from_parts(state.generations[g]);
            let life = Life::from_parts(eg.life);
            let c = prior_c;
            assert(life.valid() && life.key.slots() == key.slots
                && life.key.first == eg.fixed@.key.first && eg.fixed@.key.first <= life.consumed) by {
                reveal(gen_entry_valid_fields);
                assert(gen_entry_valid(key, prior_state, g));
            };
            assert(pos <= 2 * life.consumed) by {
                if c.gen_stamp == g {
                    assert(c.gen_consumed == life.consumed);
                } else {
                    assert(c.gen_consumed <= eg.fixed@.key.first);
                    assert(eg.fixed@.key.first <= life.consumed);
                }
            };
            assert(head_carries_vacated(life, head_after)) by {
                assert forall |h: nat, i: usize|
                    #![trigger head_after.positions()[h], life.vacated[i]]
                    head_after.positions().contains_key(h) && i < life.key.slots()
                    && life.key.first <= life.vacated[i].ticket
                    && 2 * life.vacated[i].ticket < head_after.positions()[h]
                    implies head_after.word().hist().thread_view(h).contains(life.vacated[i].seen) by {
                    if h != write.timestamp {
                        assert(prior_head.positions().contains_key(h));
                        assert(head_carries_vacated(life, prior_head));
                        assert(head_after.word().hist().thread_view(h) == prior_head.word().hist().thread_view(h));
                    } else {
                        assert(head_after.word().hist().thread_view(write.timestamp) == write.message_view);
                        if c.gen_stamp == g {
                            assert(c.gen_vacated == life.vacated);
                            life.slot_words(i);
                            assert(life.vacated.contains_key(i));
                            assert(before.contains(life.vacated[i].seen));
                            ThreadView::contains_trans(write.message_view, before, life.vacated[i].seen);
                        } else {
                            assert(pos <= 2 * eg.fixed@.key.first);
                            assert(2 * life.vacated[i].ticket >= 2 * eg.fixed@.key.first);
                        }
                    }
                };
            };
        }
    };
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations));
    assert(epoch_reuse_valid(key, *state)) by {
        assert forall |e: nat| #[trigger] state.epochs@.positions().contains_key(e) implies {
            state.epochs@.positions()[e] <= state.phase_auth@.epoch_reuse_floor + 2 * (key.slots as int - 1)
            || exists |h: nat| #[trigger] head_after.positions().contains_key(h)
                && state.epochs@.positions()[e] <= head_after.positions()[h] + key.words.window()
                && state.epoch.hist().thread_view(e).contains(head_after.word().hist().thread_view(h))
        } by {
            assert(epoch_reuse_valid(key, prior_state));
            if !(state.epochs@.positions()[e] <= state.phase_auth@.epoch_reuse_floor + 2 * (key.slots as int - 1)) {
                let h = choose |h: nat| #[trigger] prior_head.positions().contains_key(h)
                    && state.epochs@.positions()[e] <= prior_head.positions()[h] + key.words.window()
                    && state.epoch.hist().thread_view(e).contains(prior_head.word().hist().thread_view(h));
                assert(head_after.positions().contains_key(h));
                assert(head_after.word().hist().thread_view(h) == prior_head.word().hist().thread_view(h));
            }
        };
    };
    assert(logs_valid(key, *state));
    assert(cycle_valid(key, *state));
    assert(observer_valid(key, *state));
    out
}

/// Commits lending the consumer's current published slot (`Published -> Loaned`) inside `mp_consume_slot_shared`,
/// preserving `live_inv` and witnessing a covering unfrozen tail stamp `t` with `2 * (consumed + 1) <= tails[t]`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_lend_slot<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    g: nat,
    before_life: LiveSlots<T, S>,
    after_life: LiveSlots<T, S>,
    after_acq: ThreadView,
) -> (cover_stamp: nat)
    requires
        live_inv(key, prior_state),
        key.observer.is_none() || key.cursor_only,
        prior_state.generations.contains_key(g),
        g == prior_state.consumer_auth@.gen_stamp,
        ({
            let old_e = GenEntry::from_parts(prior_state.generations[g]);
            let new_e = GenEntry::from_parts(old(state).generations[g]);
            let lp = old_e.link_point@;
            &&& before_life == Life::from_parts(old_e.life)
            &&& after_life == Life::from_parts(new_e.life)
            &&& *old(state) == (LiveState { generations: old(state).generations, ..prior_state })
            &&& old(state).generations =~= prior_state.generations.insert(g, (
                (old_e.fixed, old_e.instance),
                ((after_life.spec_pack(), (old_e.link_point, old_e.link_word)),
                    (old_e.successor, (old_e.consumer_start, old_e.link_handoff))),
            ))
            &&& after_life.valid_with_link(lp)
            &&& after_life.loaned_word.is_none()
            &&& after_life.key == before_life.key
            &&& after_life.instance == before_life.instance
            &&& after_life.consumed == before_life.consumed
            &&& after_life.end == before_life.end
            &&& after_life.frozen == before_life.frozen
            &&& after_life.vacated == before_life.vacated
            &&& after_life.points == before_life.points
            &&& after_life.messages == before_life.messages
            &&& after_life.records == before_life.records.remove(before_life.consumed)
            &&& after_life.marks.dom() == before_life.marks.dom()
            &&& before_life.consumed < before_life.end
            &&& Some(before_life.consumed) != before_life.frozen
            &&& before_life.marks.contains_key(before_life.consumed)
            &&& after_life.state(before_life.consumed) is Loaned
            &&& after_life.marks[before_life.consumed].id() == before_life.marks[before_life.consumed].id()
            &&& after_life.marks[before_life.consumed]@.granted == before_life.marks[before_life.consumed]@.granted
            &&& after_acq.contains(before_life.marks[before_life.consumed]@.granted)
            &&& forall |p: int| before_life.marks.contains_key(p) && p != before_life.consumed ==>
                #[trigger] after_life.marks[p] == before_life.marks[p]
        }),
    ensures
        live_inv(key, *final(state)),
        *final(state) == *old(state),
        2 * (before_life.consumed + 1) <= final(state).tails@.positions()[cover_stamp],
        view_covers_tail(
            final(state).tails@, final(state).tail, final(state).epochs@, final(state).epoch,
            key.words.window() as int, after_acq, cover_stamp,
        ),
{
    reveal(live_inv);
    after_life.from_parts_spec_pack();
    let ghost pos = before_life.consumed;
    assert((exists |t: nat| #[trigger] prior_state.tails@.positions().contains_key(t)
        && 2 * (pos + 1) <= prior_state.tails@.positions()[t]
        && view_covers_tail(
            prior_state.tails@, prior_state.tail, prior_state.epochs@, prior_state.epoch,
            key.words.window() as int, before_life.marks[pos]@.granted, t,
        ))
        && before_life.key == guarded_key(
            GenEntry::from_parts(prior_state.generations[g]).fixed@.key,
            GenEntry::from_parts(prior_state.generations[g]).fixed@.owner,
            GenEntry::from_parts(prior_state.generations[g]).fixed@.share_id,
        )
    ) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior_state, g));
    };
    let ghost cov = choose |t: nat| #[trigger] prior_state.tails@.positions().contains_key(t)
        && 2 * (pos + 1) <= prior_state.tails@.positions()[t]
        && view_covers_tail(
            prior_state.tails@, prior_state.tail, prior_state.epochs@, prior_state.epoch,
            key.words.window() as int, before_life.marks[pos]@.granted, t,
        );
    view_covers_tail_monotonic(
        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
        before_life.marks[pos]@.granted, after_acq, cov,
    );
    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert(GenEntry::from_parts(state.generations[g]).fixed == GenEntry::from_parts(prior_state.generations[g]).fixed);
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior_state.generations));
    assert(words_valid(key, *state));
    assert(phase_valid(key, *state));
    assert(consumer_valid(key, *state));
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, *state, gx) by {
        reveal(gen_entry_valid_fields);
        if gx != g {
            assert(prior_state.generations.contains_key(gx));
            assert(state.generations[gx] == prior_state.generations[gx]);
            assert(gen_entry_valid(key, prior_state, gx));
        } else {
            assert(gen_entry_valid(key, prior_state, g));
            let f = GenEntry::from_parts(state.generations[g]).fixed@;
            assert forall |p: int| #[trigger] after_life.marks.contains_key(p) && Some(p) != after_life.frozen implies {
                &&& after_life.marks[p]@.granted.contains(f.key.initial)
                &&& exists |t: nat| #[trigger] state.tails@.positions().contains_key(t)
                    && 2 * (p + 1) <= state.tails@.positions()[t]
                    && view_covers_tail(
                        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                        after_life.marks[p]@.granted, t,
                    )
            } by {
                assert(before_life.marks.contains_key(p));
                if p != pos {
                    assert(after_life.marks[p] == before_life.marks[p]);
                }
            };
        }
    };
    assert(gen_intervals_valid(state.generations)) by {
        reveal(gen_intervals_valid);
        assert forall |g1: nat, g2: nat|
            #[trigger] state.generations.contains_key(g1)
            && #[trigger] state.generations.contains_key(g2)
            && g1 < g2 implies {
            let e1 = GenEntry::from_parts(state.generations[g1]);
            let l1 = Life::from_parts(e1.life);
            let f2 = GenEntry::from_parts(state.generations[g2]).fixed@;
            &&& l1.frozen matches Some(fr)
            &&& l1.key.first < fr <= f2.key.first
            &&& l1.end == fr + 1
            &&& (e1.link_handoff matches Some(lh) ==> lh.value().next_gen <= g2)
        } by {
            assert(prior_state.generations.contains_key(g1) && prior_state.generations.contains_key(g2));
            assert(gen_intervals_valid(prior_state.generations));
        };
    };
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value())) by {
        reveal(pub_valid);
        assert forall |p: int| #[trigger] state.pub_table@.contains_key(p) implies {
            let (gp, mid, it, pv) = state.pub_table@[p];
            &&& 0 <= p
            &&& state.pub_slots_map.value().contains_key(p)
            &&& state.pub_slots_map.value()[p] == (gp, mid)
            &&& state.generations.contains_key(gp)
            &&& ({
                let eg = GenEntry::from_parts(state.generations[gp]);
                let lx = Life::from_parts(eg.life);
                let slot = eg.fixed@.key.index(p);
                &&& eg.fixed@.key.first <= p < lx.end
                &&& (lx.frozen matches Some(fr) ==> p < fr)
                &&& lx.marks.contains_key(p)
                &&& lx.marks[p].id() == mid
                &&& pv.contains(lx.marks[p]@.granted)
                &&& !(lx.state(p) is Claimed)
                &&& (lx.records.contains_key(p) ==> S::item(lx.records[p].0) == it)
                &&& (lx.state(p) is Published ==> {
                    let full = lx.with_link_word(eg.link_point@);
                    &&& full.messages[slot] matches Some(msg)
                    &&& full.points[slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f
                })
            })
        } by {
            assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
            let (gp, _, _, _) = state.pub_table@[p];
            if gp == g {
                assert(before_life.marks.contains_key(p));
                if p != pos {
                    assert(after_life.marks[p] == before_life.marks[p]);
                } else {
                    assert(!after_life.records.contains_key(pos));
                }
            }
        };
    };
    assert(active_gen_valid(key, *state));
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations)) by {
        reveal(tail_views_valid);
        assert(tail_views_valid(key, prior_state.tail, prior_state.tails@, prior_state.ledger@, prior_state.generations));
        assert forall |s: nat| #[trigger] state.tails@.positions().contains_key(s)
            && state.tail.hist().value(s) & RESIZING == 0 implies {
            let gs = state.ledger@.generation_at(s);
            let eg = GenEntry::from_parts(state.generations[gs]);
            &&& state.ledger@.has_tail(s)
            &&& state.generations.contains_key(gs)
            &&& (gs == key.first_gen || state.tail.hist().thread_view(s).contains(eg.fixed@.key.initial))
            &&& (gs == key.first_gen || eg.successor.is_none()
                || (eg.successor.unwrap().get_timestamp(state.tail.hist().thread_view(s)) matches Some(f)
                    && eg.fixed@.successor_empty <= f))
        } by {
            let gs = state.ledger@.generation_at(s);
            assert(GenEntry::from_parts(state.generations[gs]).fixed == GenEntry::from_parts(prior_state.generations[gs]).fixed);
            assert(GenEntry::from_parts(state.generations[gs]).successor == GenEntry::from_parts(prior_state.generations[gs]).successor);
        };
    };
    assert(epoch_reuse_valid(key, *state));
    assert(logs_valid(key, *state));
    assert(cycle_valid(key, *state));
    assert(observer_valid(key, *state));
    cov
}

/// Commits taking and retiring the consumer's loaned slot (`Loaned -> Taken -> Retired`) inside
/// `mp_consume_slot_shared`, advancing `consumer_auth@.{gen_consumed, gen_vacated, gen_cover_*}`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_retire_slot<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked consumer_tok: &mut ConsumerHeadTok,
    g: nat,
    before_life: LiveSlots<T, S>,
    after_life: LiveSlots<T, S>,
    cover_view: ThreadView,
)
    requires
        live_inv(key, prior_state),
        key.observer.is_none() || key.cursor_only,
        old(consumer_tok).id() == key.consumer_id,
        prior_state.generations.contains_key(g),
        g == prior_state.consumer_auth@.gen_stamp,
        cover_view.contains(before_life.marks[before_life.consumed]@.granted),
        ({
            let old_e = GenEntry::from_parts(prior_state.generations[g]);
            let new_e = GenEntry::from_parts(old(state).generations[g]);
            let lp = old_e.link_point@;
            let slot = before_life.key.index(before_life.consumed);
            &&& before_life == Life::from_parts(old_e.life)
            &&& after_life == Life::from_parts(new_e.life)
            &&& *old(state) == (LiveState { generations: old(state).generations, ..prior_state })
            &&& old(state).generations =~= prior_state.generations.insert(g, (
                (old_e.fixed, old_e.instance),
                ((after_life.spec_pack(), (old_e.link_point, old_e.link_word)),
                    (old_e.successor, (old_e.consumer_start, old_e.link_handoff))),
            ))
            &&& after_life.valid_with_link(lp)
            &&& after_life.loaned_word.is_none()
            &&& after_life.key == before_life.key
            &&& after_life.instance == before_life.instance
            &&& after_life.consumed == before_life.consumed + 1
            &&& after_life.end == before_life.end
            &&& after_life.frozen == before_life.frozen
            &&& after_life.records == before_life.records
            &&& after_life.vacated == before_life.vacated.insert(
                slot,
                crate::queues::verus::growing_physical::life::Vacated { ticket: before_life.consumed, seen: after_life.floor },
            )
            &&& after_life.marks.dom() == before_life.marks.dom()
            &&& before_life.marks.contains_key(before_life.consumed)
            &&& Some(before_life.consumed) != before_life.frozen
            &&& after_life.state(before_life.consumed) is Retired
            &&& after_life.marks[before_life.consumed].id() == before_life.marks[before_life.consumed].id()
            &&& after_life.marks[before_life.consumed]@.granted == before_life.marks[before_life.consumed]@.granted
            &&& forall |p: int| before_life.marks.contains_key(p) && p != before_life.consumed ==>
                #[trigger] after_life.marks[p] == before_life.marks[p]
            &&& forall |i: usize| i < before_life.key.slots() && i != slot ==>
                #[trigger] after_life.with_link_word(lp).points[i]
                    == before_life.with_link_word(lp).points[i]
                && after_life.with_link_word(lp).messages[i]
                    == before_life.with_link_word(lp).messages[i]
        }),
    ensures
        live_inv(key, *final(state)),
        final(consumer_tok).id() == key.consumer_id,
        final(consumer_tok)@.head_tip == old(consumer_tok)@.head_tip,
        final(consumer_tok)@.head_pos == old(consumer_tok)@.head_pos,
        final(consumer_tok)@.head_view == old(consumer_tok)@.head_view,
        final(consumer_tok)@.cycle_floor == old(consumer_tok)@.cycle_floor,
        final(consumer_tok)@.gen_stamp == old(consumer_tok)@.gen_stamp,
        final(consumer_tok)@.gen_consumed == before_life.consumed + 1,
        final(consumer_tok)@.gen_vacated == after_life.vacated,
        final(consumer_tok)@.gen_cover_view == cover_view,
{
    reveal(live_inv);
    after_life.from_parts_spec_pack();
    state.consumer_auth.agree(consumer_tok);
    let ghost prior_c = prior_state.consumer_auth@;
    let ghost pos = before_life.consumed;
    let ghost slot = before_life.key.index(pos);
    assert((exists |t: nat| #[trigger] prior_state.tails@.positions().contains_key(t)
        && 2 * (pos + 1) <= prior_state.tails@.positions()[t]
        && view_covers_tail(
            prior_state.tails@, prior_state.tail, prior_state.epochs@, prior_state.epoch,
            key.words.window() as int, before_life.marks[pos]@.granted, t,
        ))
        && before_life.key == guarded_key(
            GenEntry::from_parts(prior_state.generations[g]).fixed@.key,
            GenEntry::from_parts(prior_state.generations[g]).fixed@.owner,
            GenEntry::from_parts(prior_state.generations[g]).fixed@.share_id,
        )
    ) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior_state, g));
    };
    let ghost cover_stamp = choose |t: nat| #[trigger] prior_state.tails@.positions().contains_key(t)
        && 2 * (pos + 1) <= prior_state.tails@.positions()[t]
        && view_covers_tail(
            prior_state.tails@, prior_state.tail, prior_state.epochs@, prior_state.epoch,
            key.words.window() as int, before_life.marks[pos]@.granted, t,
        );
    view_covers_tail_monotonic(
        prior_state.tails@, prior_state.tail, prior_state.epochs@, prior_state.epoch,
        key.words.window() as int, before_life.marks[pos]@.granted, cover_view, cover_stamp,
    );
    state.consumer_auth.update(consumer_tok, ConsumerHeadState {
        gen_consumed: pos + 1,
        gen_vacated: after_life.vacated,
        gen_cover_stamp: cover_stamp,
        gen_cover_view: cover_view,
        ..prior_c
    });
    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert(GenEntry::from_parts(state.generations[g]).fixed == GenEntry::from_parts(prior_state.generations[g]).fixed);
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior_state.generations));
    assert(words_valid(key, *state));
    assert(phase_valid(key, *state));
    assert(consumer_valid(key, *state)) by {
        reveal(gen_intervals_valid);
        let active_g = state.ledger@.generation_at(state.tails@.tip());
        if g < active_g {
            assert(gen_intervals_valid(prior_state.generations));
            assert(before_life.frozen matches Some(fr) && fr <= GenEntry::from_parts(prior_state.generations[active_g]).fixed@.key.first);
            assert(before_life.consumed < before_life.frozen.unwrap());
            assert(pos + 1 <= GenEntry::from_parts(state.generations[active_g]).fixed@.key.first);
        }
    };
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, *state, gx) by {
        reveal(gen_entry_valid_fields);
        if gx != g {
            assert(prior_state.generations.contains_key(gx));
            assert(state.generations[gx] == prior_state.generations[gx]);
            assert(gen_entry_valid(key, prior_state, gx));
        } else {
            assert(gen_entry_valid(key, prior_state, g));
            let f = GenEntry::from_parts(state.generations[g]).fixed@;
            assert forall |p: int| #[trigger] after_life.marks.contains_key(p) && Some(p) != after_life.frozen implies {
                &&& after_life.marks[p]@.granted.contains(f.key.initial)
                &&& exists |t: nat| #[trigger] state.tails@.positions().contains_key(t)
                    && 2 * (p + 1) <= state.tails@.positions()[t]
                    && view_covers_tail(
                        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                        after_life.marks[p]@.granted, t,
                    )
            } by {
                assert(before_life.marks.contains_key(p));
                if p != pos {
                    assert(after_life.marks[p] == before_life.marks[p]);
                }
            };
        }
    };
    assert(gen_intervals_valid(state.generations)) by {
        reveal(gen_intervals_valid);
        assert forall |g1: nat, g2: nat|
            #[trigger] state.generations.contains_key(g1)
            && #[trigger] state.generations.contains_key(g2)
            && g1 < g2 implies {
            let e1 = GenEntry::from_parts(state.generations[g1]);
            let l1 = Life::from_parts(e1.life);
            let f2 = GenEntry::from_parts(state.generations[g2]).fixed@;
            &&& l1.frozen matches Some(fr)
            &&& l1.key.first < fr <= f2.key.first
            &&& l1.end == fr + 1
            &&& (e1.link_handoff matches Some(lh) ==> lh.value().next_gen <= g2)
        } by {
            assert(prior_state.generations.contains_key(g1) && prior_state.generations.contains_key(g2));
            assert(gen_intervals_valid(prior_state.generations));
        };
    };
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value())) by {
        reveal(pub_valid);
        assert forall |p: int| #[trigger] state.pub_table@.contains_key(p) implies {
            let (gp, mid, it, pv) = state.pub_table@[p];
            &&& 0 <= p
            &&& state.pub_slots_map.value().contains_key(p)
            &&& state.pub_slots_map.value()[p] == (gp, mid)
            &&& state.generations.contains_key(gp)
            &&& ({
                let eg = GenEntry::from_parts(state.generations[gp]);
                let lx = Life::from_parts(eg.life);
                let p_slot = eg.fixed@.key.index(p);
                &&& eg.fixed@.key.first <= p < lx.end
                &&& (lx.frozen matches Some(fr) ==> p < fr)
                &&& lx.marks.contains_key(p)
                &&& lx.marks[p].id() == mid
                &&& pv.contains(lx.marks[p]@.granted)
                &&& !(lx.state(p) is Claimed)
                &&& (lx.records.contains_key(p) ==> S::item(lx.records[p].0) == it)
                &&& (lx.state(p) is Published ==> {
                    let full = lx.with_link_word(eg.link_point@);
                    &&& full.messages[p_slot] matches Some(msg)
                    &&& full.points[p_slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f
                })
            })
        } by {
            assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
            let (gp, _, _, _) = state.pub_table@[p];
            if gp == g {
                assert(before_life.marks.contains_key(p));
                if p != pos {
                    assert(after_life.marks[p] == before_life.marks[p]);
                    if after_life.state(p) is Published {
                        let lp = GenEntry::from_parts(state.generations[g]).link_point@;
                        assert(before_life.valid_with_link(lp)) by {
                            reveal(gen_entry_valid_fields);
                            assert(gen_entry_valid(key, prior_state, g));
                        };
                        let full_before = before_life.with_link_word(lp);
                        assert(full_before.valid());
                        assert(full_before.live(p) && full_before.live(pos));
                        let p_slot = before_life.key.index(p);
                        before_life.key.index_is_mod(p);
                        if p_slot == slot {
                            full_before.key.same_slot_same_position(p, pos);
                            assert(false);
                        }
                        assert(p_slot != slot);
                    }
                } else {
                    assert(after_life.state(pos) is Retired);
                }
            }
        };
    };
    assert(active_gen_valid(key, *state)) by {
        let active_g = state.ledger@.generation_at(state.tails@.tip());
        if state.tail.hist().value(state.tails@.tip()) & RESIZING == 0 && active_g == g {
            let head = HeadRight::from_parts(state.head);
            assert(head_carries_vacated(after_life, head)) by {
                assert forall |h: nat, i: usize|
                    #![trigger head.positions()[h], after_life.vacated[i]]
                    head.positions().contains_key(h) && i < after_life.key.slots()
                    && after_life.key.first <= after_life.vacated[i].ticket
                    && 2 * after_life.vacated[i].ticket < head.positions()[h]
                    implies head.word().hist().thread_view(h).contains(after_life.vacated[i].seen) by {
                    if i == slot {
                        assert(head.word().hist().contains_timestamp(h));
                        assert(h <= head.tip());
                        if h < head.tip() {
                            assert(head.positions()[h] <= head.positions()[head.tip()]);
                        }
                        assert(head.positions()[head.tip()] <= 2 * pos);
                        assert(after_life.vacated[slot].ticket == pos);
                        assert(false);
                    } else {
                        assert(after_life.vacated[i] == before_life.vacated[i]);
                        assert(head_carries_vacated(before_life, head));
                    }
                };
            };
        }
    };
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations)) by {
        reveal(tail_views_valid);
        assert(tail_views_valid(key, prior_state.tail, prior_state.tails@, prior_state.ledger@, prior_state.generations));
        assert forall |s: nat| #[trigger] state.tails@.positions().contains_key(s)
            && state.tail.hist().value(s) & RESIZING == 0 implies {
            let gs = state.ledger@.generation_at(s);
            let eg = GenEntry::from_parts(state.generations[gs]);
            &&& state.ledger@.has_tail(s)
            &&& state.generations.contains_key(gs)
            &&& (gs == key.first_gen || state.tail.hist().thread_view(s).contains(eg.fixed@.key.initial))
            &&& (gs == key.first_gen || eg.successor.is_none()
                || (eg.successor.unwrap().get_timestamp(state.tail.hist().thread_view(s)) matches Some(f)
                    && eg.fixed@.successor_empty <= f))
        } by {
            let gs = state.ledger@.generation_at(s);
            assert(GenEntry::from_parts(state.generations[gs]).fixed == GenEntry::from_parts(prior_state.generations[gs]).fixed);
            assert(GenEntry::from_parts(state.generations[gs]).successor == GenEntry::from_parts(prior_state.generations[gs]).successor);
        };
    };
    assert(epoch_reuse_valid(key, *state));
    assert(logs_valid(key, *state));
    assert(cycle_valid(key, *state));
    assert(observer_valid(key, *state));
}

/// Proves that observing a tail value distinct from `pos_ticket` and `pos_ticket | RESIZING`
/// guarantees that a generation frozen at `consumed` has already completed `commit_finish`,
/// and that `loaded_ts >= g_next.born_tail_stamp`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn frozen_tail_past_reopen<T, S: SlotStorage<T>>(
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
        state.generations.contains_key(g),
        g == state.consumer_auth@.gen_stamp,
        consumed == state.consumer_auth@.gen_consumed,
        Life::from_parts(GenEntry::from_parts(state.generations[g]).life).frozen == Some(consumed),
        represents(pos_ticket, 2 * consumed),
        pos_ticket & RESIZING == 0,
        state.tails@.positions().contains_key(loaded_ts),
        state.tail.hist().get_value(loaded_ts) == Some(loaded_val),
        state.consumer_auth@.gen_cover_stamp <= loaded_ts,
        loaded_val != pos_ticket,
        loaded_val != (pos_ticket | RESIZING),
    ensures
        ({
            let eg = GenEntry::from_parts(state.generations[g]);
            &&& g < state.ledger@.generation_at(state.tails@.tip())
            &&& eg.link_handoff.is_some()
            &&& eg.link_word.is_some()
            &&& ({
                let g_next = eg.link_handoff.unwrap().value().next_gen;
                let eg_next = GenEntry::from_parts(state.generations[g_next]);
                &&& state.generations.contains_key(g_next)
                &&& g < g_next <= state.ledger@.generation_at(state.tails@.tip())
                &&& eg_next.fixed@.key.first == consumed
                &&& eg_next.consumer_start.is_some()
                &&& eg_next.fixed@.born_tail_stamp <= loaded_ts
            })
        }),
{
    reveal(live_inv);
    assert(RESIZING == 1) by (compute);
    let ghost active_g = state.ledger@.generation_at(state.tails@.tip());
    let ghost cover_s = state.consumer_auth@.gen_cover_stamp;
    state.tails@.positions_cover(state.tail);
    view_covers_tail_seen(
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
            one_ticket_per_position(loaded_val, pos_ticket, 2 * consumed);
        }
    };
    assert(state.tails@.positions()[loaded_ts] != 2 * consumed + 1) by {
        if state.tails@.positions()[loaded_ts] == 2 * consumed + 1 {
            one_ticket_per_position(loaded_val, pos_ticket | RESIZING, 2 * consumed + 1);
        }
    };
    assert(2 * consumed + 2 <= state.tails@.positions()[loaded_ts]);
    if g == active_g {
        assert(active_gen_valid(key, state));
        assert(state.tail.hist().value(state.tails@.tip()) & RESIZING != 0);
        assert(state.tails@.positions()[state.tails@.tip()] == 2 * consumed + 1);
        assert(loaded_ts <= state.tails@.tip());
        if loaded_ts < state.tails@.tip() {
            assert(state.tails@.positions()[loaded_ts] < state.tails@.positions()[state.tails@.tip()]);
        }
        assert(false);
    }
    assert(g < active_g);
    reveal(gen_entry_valid_fields);
    assert(gen_entry_valid(key, state, g));
    let ghost eg = GenEntry::from_parts(state.generations[g]);
    let ghost lh = eg.link_handoff.unwrap().value();
    let ghost g_next = lh.next_gen;
    let ghost eg_next = GenEntry::from_parts(state.generations[g_next]);
    assert(g_next <= active_g) by {
        reveal(gen_intervals_valid);
        assert(gen_intervals_valid(state.generations));
    };
    assert(state.tails@.positions()[lh.freeze_stamp] == 2 * consumed + 1);
    assert(lh.freeze_stamp < loaded_ts) by {
        if loaded_ts <= lh.freeze_stamp {
            if loaded_ts < lh.freeze_stamp {
                assert(state.tails@.positions()[loaded_ts] < state.tails@.positions()[lh.freeze_stamp]);
            }
            assert(state.tails@.positions()[loaded_ts] <= 2 * consumed + 1);
        }
    };
    assert(eg_next.fixed@.born_tail_stamp == lh.freeze_stamp + 1 <= loaded_ts);
}

/// Commits crossing a frozen `LINK` generation boundary from `g` to `g_next` inside `mp_consume_slot_shared`,
/// installing `g_next`'s `ConsumerGenStart` into `cursor`, minting a `LiveGenReceipt` for `g_next`,
/// advancing `consumer_auth@` onto `g_next`, and returning `g`'s successor word permission so the
/// consumer can load the next chunk pointer.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_cross_link<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked cursor: &mut ConsumerCursor<T, S>,
    old_share: vstd::resource::frac_opt::Frac<LiveLease<T, S>>,
    g: nat,
    g_next: nat,
    loaded_ts: nat,
    tracked after_view: ViewSeen,
) -> (tracked next_succ: (AtomicPointsTo<*mut Chunk<T, S>>, Ghost<nat>))
    requires
        live_inv(key, *old(state)),
        key.observer.is_none() || key.cursor_only,
        !key.words.bounded(),
        key.consumer_cursor_borrowed(*old(cursor), old_share, after_view@),
        g == old(cursor).head_tok@.gen_stamp,
        old(state).generations.contains_key(g),
        old(state).generations.contains_key(g_next),
        g < g_next <= old(state).ledger@.generation_at(old(state).tails@.tip()),
        ({
            let eg = GenEntry::from_parts(old(state).generations[g]);
            let eg_next = GenEntry::from_parts(old(state).generations[g_next]);
            &&& Life::from_parts(eg.life).frozen == Some(old(cursor).head_tok@.gen_consumed)
            &&& eg.link_handoff.is_some()
            &&& eg.link_handoff.unwrap().value().next_gen == g_next
            &&& eg_next.consumer_start.is_some()
            &&& old(state).tails@.positions().contains_key(loaded_ts)
            &&& eg_next.fixed@.born_tail_stamp <= loaded_ts
            &&& after_view@.contains(old(state).tail.hist().thread_view(loaded_ts))
        }),
    ensures
        live_inv(key, *final(state)),
        final(cursor).head_tok.id() == key.consumer_id,
        final(cursor).head_tok@.head_tip == old(cursor).head_tok@.head_tip,
        final(cursor).head_tok@.head_pos == old(cursor).head_tok@.head_pos,
        final(cursor).head_tok@.head_view == old(cursor).head_tok@.head_view,
        final(cursor).head_tok@.cycle_floor == old(cursor).head_tok@.cycle_floor,
        final(cursor).head_tok@.gen_stamp == g_next,
        final(cursor).head_tok@.gen_consumed == old(cursor).head_tok@.gen_consumed,
        g < final(cursor).head_tok@.gen_stamp,
        final(cursor).head_chunk == old(cursor).head_chunk,
        observations::gen_issued(final(cursor).gen_receipt, key.gen_log),
        final(cursor).gen_receipt.1@.0 == g_next,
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
    reveal(live_inv);
    let ghost prior = *state;
    state.consumer_auth.agree(&cursor.head_tok);
    observations::authenticate_gen(&state.gen_log, &state.gen_log_inst, &cursor.gen_receipt, gen_fixed_map(state.generations));
    let ghost prior_c = state.consumer_auth@;
    let ghost fr = prior_c.gen_consumed;
    let ghost eg_before = GenEntry::from_parts(prior.generations[g]);
    let ghost eg_next_before = GenEntry::from_parts(prior.generations[g_next]);
    let ghost f_next = eg_next_before.fixed@;
    let ghost born_ts = f_next.born_tail_stamp;
    assert(INCREMENT == 2) by (compute);
    assert({
        let active_g = prior.ledger@.generation_at(prior.tails@.tip());
        let lh_va = eg_before.link_handoff.unwrap();
        let lh = lh_va.value();
        let cs_va = eg_next_before.consumer_start.unwrap();
        let l_next = Life::from_parts(eg_next_before.life);
        &&& g_next != key.first_gen
        &&& f_next.key.first == fr
        &&& prior.tails@.positions().contains_key(born_ts)
        &&& prior.tails@.positions()[born_ts] == 2 * f_next.key.first + INCREMENT
        &&& prior.tail.hist().value(born_ts) & RESIZING == 0
        &&& prior.tail.hist().thread_view(born_ts).contains(f_next.key.initial)
        &&& prior.tail.hist().thread_view(born_ts).contains(f_next.owner.1@.initialized_at())
        &&& prior.tail.hist().thread_view(born_ts).contains(lh_va.thread_view())
        &&& prior.tail.hist().thread_view(born_ts).contains(lh.succ_stored_at)
        &&& lh.successor.loc() == eg_before.fixed@.owner.1@.chunk_value().successor_location()
        &&& lh.successor.hist().is_max_timestamp(lh.succ_stamp)
        &&& lh.successor.hist().get_value(lh.succ_stamp) == Some(f_next.pointer)
        &&& (lh.successor.get_timestamp(lh.succ_stored_at) matches Some(sf) && lh.succ_stamp <= sf)
        &&& prior.tail.hist().thread_view(born_ts).contains(cs_va.thread_view())
        &&& cs_va.value().0.valid(f_next.share_id, remaining(key.slots))
        &&& cs_va.value().0.resource() == f_next.owner
        &&& cs_va.value().1.id() == f_next.key.reader
        &&& cs_va.value().1@ == (Reader { consumed: f_next.key.first, floor: f_next.key.initial, hold: Hold::Free, taken: None, lent: None })
        &&& f_next.owner.0 == Some(f_next.owner.1@)
        &&& f_next.owner.1@.binds(f_next.pointer)
        &&& f_next.owner.1@.chunk_value().slot_values().len() == key.slots
        &&& f_next.key.slots() == key.slots
        &&& eg_next_before.instance == f_next.instance
        &&& l_next.instance == f_next.instance
        &&& l_next.key == guarded_key(f_next.key, f_next.owner, f_next.share_id)
        &&& l_next.valid_with_link(eg_next_before.link_point@)
        &&& (g_next < active_g ==> eg_next_before.link_handoff.is_some() && eg_next_before.link_word.is_some())
    }) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior, g));
        assert(gen_entry_valid(key, prior, g_next));
    };
    assert(born_ts <= loaded_ts);
    tail_views_monotone_at(state.tails@, state.tail, born_ts, loaded_ts);
    assert(state.tail.hist().thread_view(loaded_ts).contains(state.tail.hist().thread_view(born_ts)));
    ThreadView::contains_trans(after_view@, state.tail.hist().thread_view(loaded_ts), state.tail.hist().thread_view(born_ts));
    ThreadView::contains_trans(after_view@, state.tail.hist().thread_view(born_ts), f_next.key.initial);
    ThreadView::contains_trans(after_view@, state.tail.hist().thread_view(born_ts), f_next.owner.1@.initialized_at());

    let tracked old_parts = state.generations.tracked_remove(g);
    let tracked mut old_entry = GenEntry::unpack(old_parts);
    let tracked lh_va = old_entry.link_handoff.tracked_take();
    let tracked _old_lw = old_entry.link_word.tracked_take();
    old_entry.link_handoff = None;
    old_entry.link_word = None;
    state.generations.tracked_insert(g, old_entry.pack());
    ThreadView::contains_trans(after_view@, state.tail.hist().thread_view(born_ts), lh_va.thread_view());
    let tracked lh = lh_va.into_inner(after_view);
    ThreadView::contains_trans(after_view@, state.tail.hist().thread_view(born_ts), lh.succ_stored_at);
    lh.successor.get_timestamp_monotonic(after_view@, lh.succ_stored_at);
    let tracked succ_word = lh.successor;
    let ghost succ_stamp = lh.succ_stamp;

    let tracked next_parts = state.generations.tracked_remove(g_next);
    let tracked mut next_entry = GenEntry::unpack(next_parts);
    let tracked cs_va = next_entry.consumer_start.tracked_take();
    ThreadView::contains_trans(after_view@, state.tail.hist().thread_view(born_ts), cs_va.thread_view());
    let tracked (share_next, reader_next, entry_next) = cs_va.into_inner(after_view);
    let tracked life_next = Life::unpack(next_entry.life, next_entry.instance.clone());
    let ghost full_next = life_next.with_link_word(next_entry.link_point@);
    assert(full_next.valid());
    assert(full_next.rights_valid());
    life_next.reader.agree(&reader_next);
    assert(life_next.consumed == f_next.key.first == fr);
    assert(life_next.floor == f_next.key.initial);
    let ghost vacated_next = life_next.vacated;
    assert forall |i: usize| i < key.slots && #[trigger] vacated_next.contains_key(i) implies
        after_view@.contains(vacated_next[i].seen) by {
        let full_next = life_next.with_link_word(next_entry.link_point@);
        assert(full_next.valid());
        full_next.slot_words(i);
        ThreadView::contains_trans(after_view@, f_next.key.initial, vacated_next[i].seen);
    };
    next_entry.life = life_next.pack();
    next_entry.consumer_start = None;
    state.generations.tracked_insert(g_next, next_entry.pack());

    assert(state.generations.dom() =~= prior.generations.dom());
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior.generations));
    let tracked gen_receipt_next = observations::register_gen(
        &mut state.gen_log, &state.gen_log_inst, gen_fixed_map(state.generations), g_next, f_next,
    );
    view_covers_tail_from_message(
        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
        after_view@, born_ts,
    );
    state.consumer_auth.update(&mut cursor.head_tok, ConsumerHeadState {
        gen_stamp: g_next,
        gen_consumed: fr,
        gen_vacated: vacated_next,
        gen_cover_stamp: born_ts,
        gen_cover_view: after_view@,
        ..prior_c
    });
    cursor.share = Some(share_next);
    cursor.reader = reader_next;
    cursor.entry = Some(entry_next);
    cursor.gen_receipt = gen_receipt_next;

    assert(words_valid(key, *state));
    assert(phase_valid(key, *state));
    assert(consumer_valid(key, *state)) by {
        reveal(gen_intervals_valid);
        let active_g = state.ledger@.generation_at(state.tails@.tip());
        if g_next < active_g {
            assert(gen_intervals_valid(prior.generations));
            assert(f_next.key.first <= GenEntry::from_parts(prior.generations[active_g]).fixed@.key.first);
            assert(GenEntry::from_parts(state.generations[g_next]).link_handoff.is_some());
            assert(GenEntry::from_parts(state.generations[g_next]).link_word.is_some());
        }
        assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) && g_next < gx implies
            GenEntry::from_parts(state.generations[gx]).consumer_start.is_some() by {
            assert(g < gx);
            assert(gx != g_next);
            assert(gx != g);
            assert(state.generations[gx] == prior.generations[gx]);
        };
    };
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, *state, gx) by {
        reveal(gen_entry_valid_fields);
        if gx != g_next && gx != g {
            assert(prior.generations.contains_key(gx));
            assert(state.generations[gx] == prior.generations[gx]);
            assert(gen_entry_valid(key, prior, gx));
        } else if gx == g {
            assert(gen_entry_valid(key, prior, g));
            assert(!(state.consumer_auth@.gen_stamp <= g));
        } else {
            assert(gen_entry_valid(key, prior, g_next));
        }
    };
    assert(gen_intervals_valid(state.generations)) by {
        reveal(gen_intervals_valid);
        assert forall |g1: nat, g2: nat|
            #[trigger] state.generations.contains_key(g1)
            && #[trigger] state.generations.contains_key(g2)
            && g1 < g2 implies {
            let e1 = GenEntry::from_parts(state.generations[g1]);
            let l1 = Life::from_parts(e1.life);
            let f2 = GenEntry::from_parts(state.generations[g2]).fixed@;
            &&& l1.frozen matches Some(fr1)
            &&& l1.key.first < fr1 <= f2.key.first
            &&& l1.end == fr1 + 1
            &&& (e1.link_handoff matches Some(lh) ==> lh.value().next_gen <= g2)
        } by {
            assert(prior.generations.contains_key(g1) && prior.generations.contains_key(g2));
            assert(gen_intervals_valid(prior.generations));
        };
    };
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value())) by {
        reveal(pub_valid);
        assert forall |p: int| #[trigger] state.pub_table@.contains_key(p) implies {
            let (gp, mid, it, pv) = state.pub_table@[p];
            &&& 0 <= p
            &&& state.pub_slots_map.value().contains_key(p)
            &&& state.pub_slots_map.value()[p] == (gp, mid)
            &&& state.generations.contains_key(gp)
            &&& ({
                let eg = GenEntry::from_parts(state.generations[gp]);
                let lx = Life::from_parts(eg.life);
                let p_slot = eg.fixed@.key.index(p);
                &&& eg.fixed@.key.first <= p < lx.end
                &&& (lx.frozen matches Some(fr1) ==> p < fr1)
                &&& lx.marks.contains_key(p)
                &&& lx.marks[p].id() == mid
                &&& pv.contains(lx.marks[p]@.granted)
                &&& !(lx.state(p) is Claimed)
                &&& (lx.records.contains_key(p) ==> S::item(lx.records[p].0) == it)
                &&& (lx.state(p) is Published ==> {
                    let full = lx.with_link_word(eg.link_point@);
                    &&& full.messages[p_slot] matches Some(msg)
                    &&& full.points[p_slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f
                })
            })
        } by {
            assert(pub_valid(key, prior.generations, prior.pub_table@, prior.pub_slots_map.value()));
        };
    };
    assert(active_gen_valid(key, *state));
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations)) by {
        reveal(tail_views_valid);
        assert(tail_views_valid(key, prior.tail, prior.tails@, prior.ledger@, prior.generations));
        assert forall |s: nat| #[trigger] state.tails@.positions().contains_key(s)
            && state.tail.hist().value(s) & RESIZING == 0 implies {
            let gs = state.ledger@.generation_at(s);
            let eg = GenEntry::from_parts(state.generations[gs]);
            &&& state.ledger@.has_tail(s)
            &&& state.generations.contains_key(gs)
            &&& (gs == key.first_gen || state.tail.hist().thread_view(s).contains(eg.fixed@.key.initial))
            &&& (gs == key.first_gen || eg.successor.is_none()
                || (eg.successor.unwrap().get_timestamp(state.tail.hist().thread_view(s)) matches Some(f)
                    && eg.fixed@.successor_empty <= f))
        } by {
            let gs = state.ledger@.generation_at(s);
            assert(GenEntry::from_parts(state.generations[gs]).fixed == GenEntry::from_parts(prior.generations[gs]).fixed);
            assert(GenEntry::from_parts(state.generations[gs]).successor == GenEntry::from_parts(prior.generations[gs]).successor);
        };
    };
    assert(epoch_reuse_valid(key, *state));
    assert(logs_valid(key, *state));
    assert(cycle_valid(key, *state));
    assert(observer_valid(key, *state));
    (succ_word, Ghost(succ_stamp))
}

} // verus!
