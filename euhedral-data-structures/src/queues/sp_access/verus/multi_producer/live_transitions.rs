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
use super::head_cover::{head_append_keeps, head_covered_after_tail_write, head_covered_at};
use super::live::{
    ConsumerGenStart, ConsumerHeadState, ConsumerHeadTok, CycleObserver, FreezeCustody,
    FrozenLinkHandoff, GenEntry, GenEntryParts, GenFixed, HeadRead, LiveBatch, LiveGrant, LiveKey,
    LiveSample, LiveSlots, LiveState, LiveWitness, ResizePhase, ResizePhaseTok, active_gen_valid,
    consumer_valid, cycle_valid, epoch_authorizes_next_claim, epoch_reuse_valid, gen_entry_valid,
    gen_fixed_map, head_carries_vacated, live_inv, logs_valid, observer_valid, phase_valid,
    tail_views_valid, witness_id, words_valid,
};
use super::observations::{self, GenLog, TailRead};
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
use crate::queues::verus::growing_physical::life::Life;
use crate::queues::verus::growing_physical::loan;
use crate::queues::verus::growing_physical::shares::guarded_key;
use crate::queues::verus::growing_physical::tickets::TicketInstance;
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents, sees_latest};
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

broadcast use {group_view_history, group_thread_view_axioms, ticket_observation};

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
        final(life).vacated == old(life).vacated,
        final(life).floor == old(life).floor,
        final(life).link_view == old(life).link_view,
        final(life).reader@ == old(life).reader@,
        forall |p: int| #[trigger] out.contains_key(p) <==> old(life).end <= p < end,
        forall |p: int| #[trigger] out.contains_key(p) ==> key.grant_ok(*winner, generation, meta, p, out[p], seen@),
    decreases end - old(life).end,
{
    reveal(live_inv);
    if life.end == end {
        return Map::tracked_empty();
    }
    let p = life.end;
    epoch_authorizes_next_claim(key, prior_state, *life, credit, seen@);
    meta.key.index_is_mod(p);
    assert(0 <= p % meta.key.slots() < meta.key.slots()) by (nonlinear_arith)
        requires meta.key.slots() > 0;
    let tracked (slot_grant, vac) = ledger.claim_live_slot(
        winner, generation, meta.owner, life, meta.key, meta.share_id, seen,
    );
    let tracked receipt = observations::register_gen(gen_log, gen_log_inst, gen_map, generation, meta);
    let tracked mut rest = take_live_interval(
        key, prior_state, ledger, winner, generation, meta, credit, gen_map,
        gen_log, gen_log_inst, life, seen, end,
    );
    rest.tracked_insert(p, (slot_grant, vac, receipt));
    rest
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
    before: ThreadView,
    current: i64,
    next: i64,
    count: i64,
    event: UpdateData,
) -> (tracked out: (LiveBatch<T, S>, TailRead))
    requires
        live_inv(key, prior_state),
        *old(state) == (LiveState { tail: old(state).tail, ..prior_state }),
        key.observer == witness_id(*old(witness)),
        old(witness).is_some() ==> prior_state.auth.unwrap()@ == old(witness).unwrap()@,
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
        witness_id(*final(witness)) == witness_id(*old(witness)),
        final(budget).instance_id() == key.cycle.id(),
        final(budget).count() == old(budget).count() - count as nat,
        out.0.0 == winner,
        out.0.1@ == prior_state.ledger@.generation_at(prior_state.tails@.tip()),
        key.batch_ok(out.0, sample.chunk.1@.1, sample.tail.1@.1, count as int, seen@),
        observations::issued(out.1, key.tail_reads),
        out.1.1@.0.observation().ticket == next,
        out.1.1@.0.observation().ticket & RESIZING == 0,
        out.1.1@.0.observation().seen == seen@,
        out.1.1@.1 == sample.tail.1@.1 + count,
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
    assert(prior_tail.hist().value(tail_stamp) == current);
    assert(prior_tail.hist().thread_view(tail_stamp) == event.load_message_view);
    assert(seen@.contains(event.load_message_view));

    let tracked spent = budget.split(count as nat);
    state.cycle_inst.spend_tail(count as nat, &mut state.cycle_tail, spent);

    claim_keeps(
        prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int,
        progress, state.tail, before, seen@, current, next, event, sample.epoch.1@.0, end_pos,
    );
    head_covered_after_tail_write(
        prior_tails, prior_tail, progress, state.tail, head, next, write_stamp,
        event.store_message_view, end_pos,
    );
    observations::preserve_word(
        state.tail_reads, state.tail_reads_inst, prior_tail, prior_tails.positions(),
        state.tail, progress.positions(), next, write_stamp, event.store_message_view, end_pos,
    );

    let tracked mut ledger = ChunkGenerations::unpack_ledger(state.ledger);
    let ghost chunk_before = sample.chunk.1@.2;
    ThreadView::contains_trans(chunk_before, sample.tail.1@.0.observation().seen, sample.tail.1@.0.observation().message);
    ThreadView::contains_trans(chunk_before, sample.tail.1@.0.observation().seen, key.base);
    ThreadView::contains_trans(chunk_before, key.base, ledger.base());
    ledger.sampled_generation(chunk_pt, prior_tail, tail_stamp, chunk_before, sample.chunk.1@.0, sample.chunk.1@.1);
    assert(sample.chunk.1@.0 == g);
    assert(gen_entry_valid(key, prior_state, g));
    let ghost prior_meta = GenEntry::from_parts(prior_state.generations[g]).fixed@;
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
    let tracked GenEntry { fixed, instance: entry_inst, life: parts, link_point, successor, consumer_start, link_handoff } =
        GenEntry::unpack(entry_parts);
    let ghost meta = fixed@;
    let tracked mut life = Life::unpack(parts, entry_inst.clone());
    assert(meta == prior_meta);
    assert(meta.pointer == sample.chunk.1@.1);
    ThreadView::contains_trans(seen@, before, key.base);
    if g == key.first_gen {
        ThreadView::contains_trans(seen@, key.base, meta.key.initial);
    } else {
        assert(tail_views_valid(key, prior_state));
        assert(prior_tail.hist().thread_view(tail_stamp).contains(meta.key.initial));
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
        fixed, instance: entry_inst, life: life.pack(), link_point, successor, consumer_start, link_handoff,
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
    };
    assert(phase_valid(key, *state)) by {
        if !key.words.bounded() {
            if !key.base.contains(state.take.unwrap()@.view) {
                assert(prior_tail.hist().thread_view(tail_stamp).contains(state.take.unwrap()@.view));
                ThreadView::contains_trans(event.store_message_view, event.load_message_view, state.take.unwrap()@.view);
            }
        }
    };
    assert(consumer_valid(key, *state));
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, *state, gx) by {
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
        let f = GenEntry::from_parts(state.generations[gx]).fixed@;
        assert(ledger.knows(gx));
        assert(ledger.has_tail(f.born_tail_stamp));
        prior_tails.positions_cover(prior_tail);
        assert(prior_tail.hist().contains_timestamp(f.born_tail_stamp));
        assert(f.born_tail_stamp != write_stamp);
        if gx != g {
            assert(state.generations[gx] == prior_state.generations[gx]);
        }
    };
    assert(active_gen_valid(key, *state));
    assert(tail_views_valid(key, *state)) by {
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
    assert(logs_valid(key, *state));
    assert(cycle_valid(key, *state));
    assert(observer_valid(key, *state));
    ((winner, Ghost(g), Ghost(meta), batch_inst, grants), end_read)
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
    head_covered_at(state.tails@, state.tail, head, h_stamp);
    let covering = choose |t: nat| #![trigger state.tails@.positions()[t]]
        state.tails@.positions().contains_key(t) && state.tail.hist().value(t) & RESIZING == 0
        && head.positions()[h_stamp] <= state.tails@.positions()[t]
        && head.word().hist().thread_view(h_stamp).contains(state.tail.hist().thread_view(t));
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
    assert(words_valid(key, *state)) by {
        assert(prior_epoch.hist().contains_timestamp(key.first_epoch_stamp));
        assert(key.first_epoch_stamp != write_stamp);
        state.epoch.get_timestamp_loc(prior_epoch, key.base);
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
    assert(consumer_valid(key, *state));
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, *state, gx) by {
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
    };
    assert(active_gen_valid(key, *state));
    assert(tail_views_valid(key, *state));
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
            &&& custody.phase@.installed_epoch.is_none()
            &&& custody.phase@.staged_gen.is_none()
            &&& custody.phase@.staged_lease.is_none()
            &&& custody.phase@.staged_view.is_none()
            &&& custody.head_read == head_read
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
    assert(prior_tail.hist().value(tail_stamp) == current);
    assert(prior_tail.hist().thread_view(tail_stamp) == event.load_message_view);
    assert(seen@.contains(event.load_message_view));

    let tracked spent = budget.split(RESIZING as nat);
    state.cycle_inst.spend_tail(RESIZING as nat, &mut state.cycle_tail, spent);

    frozen_append_keeps(
        prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int,
        progress, state.tail, current | RESIZING, write_stamp, event.store_message_view, l + RESIZING,
    );
    head_covered_after_tail_write(
        prior_tails, prior_tail, progress, state.tail, head, current | RESIZING, write_stamp,
        event.store_message_view, l + RESIZING,
    );
    observations::preserve_word(
        state.tail_reads, state.tail_reads_inst, prior_tail, prior_tails.positions(),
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
    assert(gen_entry_valid(key, prior_state, g_old));
    let ghost prior_meta = GenEntry::from_parts(prior_state.generations[g_old]).fixed@;
    assert(prior_meta.pointer == sample.chunk.1@.1) by {
        ledger.identity(g_old).binds_pointer(prior_meta.pointer);
        ledger.identity(g_old).binds_pointer(sample.chunk.1@.1);
    };
    ThreadView::contains_trans(seen@, before, chunk_before);
    ThreadView::contains_trans(seen@, chunk_before, ledger.identity(g_old).initialized_at());
    ledger.advance(chunk_pt, prior_tail, state.tail, before, seen@, current, current | RESIZING, event);

    let tracked entry_parts = state.generations.tracked_remove(g_old);
    let tracked GenEntry { fixed, instance: entry_inst, life: parts, link_point: _, successor: opt_succ, consumer_start, link_handoff } =
        GenEntry::unpack(entry_parts);
    let ghost meta = fixed@;
    let tracked mut life = Life::unpack(parts, entry_inst.clone());
    assert(meta == prior_meta);
    assert(meta.pointer == sample.chunk.1@.1);
    ThreadView::contains_trans(seen@, before, key.base);
    if g_old == key.first_gen {
        ThreadView::contains_trans(seen@, key.base, meta.key.initial);
    } else {
        assert(tail_views_valid(key, prior_state));
        assert(prior_tail.hist().thread_view(tail_stamp).contains(meta.key.initial));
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
        assert(tail_views_valid(key, prior_state));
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
        successor: None, consumer_start, link_handoff,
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
    };
    assert(phase_valid(key, *state)) by {
        assert(event.store_message_view.contains(seen@));
        state.epoch.get_timestamp_monotonic(event.store_message_view, seen@);
        state.epoch.get_timestamp_monotonic(seen@, before);
        assert(state.epoch.get_timestamp(event.store_message_view) matches Some(ef) && epoch_stamp <= ef);
        tip_sees_install(
            prior_tails, prior_tail, state.epochs@, state.epoch, key.words.window() as int,
            prior_tail.hist().thread_view(tail_stamp),
        );
        state.epoch.get_timestamp_monotonic(event.store_message_view, prior_tail.hist().thread_view(tail_stamp));
    };
    assert(consumer_valid(key, *state));
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, *state, gx) by {
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
        let f = GenEntry::from_parts(state.generations[gx]).fixed@;
        assert(ledger.knows(gx));
        assert(ledger.has_tail(f.born_tail_stamp));
        prior_tails.positions_cover(prior_tail);
        assert(prior_tail.hist().contains_timestamp(f.born_tail_stamp));
        assert(f.born_tail_stamp != write_stamp);
        if gx != g_old {
            assert(state.generations[gx] == prior_state.generations[gx]);
        }
    };
    assert(active_gen_valid(key, *state));
    assert(tail_views_valid(key, *state)) by {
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
    assert(epoch_reuse_valid(key, *state));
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
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
        let f = GenEntry::from_parts(state.generations[gx]).fixed@;
        assert(ledger.knows(gx));
        assert(ledger.has_tail(f.born_tail_stamp));
    };
    assert(active_gen_valid(key, *state));
    assert(tail_views_valid(key, *state));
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
    epoch_append_keeps(
        state.tails@, state.tail, prior_epochs, prior_epoch, key.words.window() as int,
        epochs_after, state.epoch, stored, write.timestamp, write.message_view, new_pos,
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
    assert(consumer_valid(key, *state));
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, *state, gx) by {
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
    };
    assert(active_gen_valid(key, *state));
    assert(tail_views_valid(key, *state));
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
    head_covered_after_tail_write(
        prior_tails, prior_tail, progress, state.tail, head, next_val, write_stamp,
        event.store_message_view, l + INCREMENT,
    );
    observations::preserve_word(
        state.tail_reads, state.tail_reads_inst, prior_tail, prior_tails.positions(),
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
        successor: Some(succ_new),
        consumer_start: Some(consumer_start_new),
        link_handoff: None,
    };
    assert(!prior_state.generations.contains_key(g_new)) by {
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
    };
    assert(phase_valid(key, *state)) by {
        ThreadView::contains_trans(event.store_message_view, before, take@.view);
    };
    assert(consumer_valid(key, *state)) by {
        let c = state.consumer_auth@;
        assert(c.gen_stamp <= g_old);
        assert(c.gen_stamp < g_new);
        if c.gen_stamp == g_old {
            assert(c.gen_consumed == old_life.consumed);
            assert(old_life.frozen == Some(l / 2));
            assert(old_life.consumed <= l / 2);
        } else {
            assert(c.gen_consumed <= GenEntry::from_parts(prior_state.generations[g_old]).fixed@.key.first);
            assert(2 * GenEntry::from_parts(prior_state.generations[g_old]).fixed@.key.first <= l);
        }
    };
    assert(RESIZING == 1) by (compute);
    assert(INCREMENT == 2) by (compute);
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, *state, gx) by {
        if gx == g_new {
            assert(prior_state.tails@.positions().contains_key(key.first_tail_stamp));
            assert(prior_state.ledger@.has_tail(key.first_tail_stamp));
            assert(prior_state.ledger@.generation_at(key.first_tail_stamp) == key.first_gen);
            assert(prior_state.generations.contains_key(key.first_gen)) by {
                assert(tail_views_valid(key, prior_state));
                prior_tails.positions_cover(prior_tail);
                assert(represents(prior_tail.hist().value(key.first_tail_stamp), 0));
                assert(prior_tail.hist().value(key.first_tail_stamp) == 0);
                assert(0i64 & RESIZING == 0) by (compute);
            };
            assert(gen_entry_valid(key, prior_state, key.first_gen));
            assert(key.first_gen <= g_old);
            assert(g_new != key.first_gen);
            assert(ledger.knows(g_new));
            assert(ledger.has_tail(write_stamp));
            assert(ledger.generation_at(write_stamp) == g_new);
            assert(meta_new.born_tail_stamp == write_stamp);
            assert(state.tail.hist().thread_view(write_stamp) == event.store_message_view);
            ThreadView::contains_trans(event.store_message_view, before, meta_new.key.initial);
            succ_new.get_timestamp_monotonic(event.store_message_view, before);
        } else {
            assert(prior_state.generations.contains_key(gx));
            assert(gen_entry_valid(key, prior_state, gx));
            let f = GenEntry::from_parts(state.generations[gx]).fixed@;
            assert(ledger.knows(gx));
            assert(ledger.has_tail(f.born_tail_stamp));
            prior_tails.positions_cover(prior_tail);
            assert(prior_tail.hist().contains_timestamp(f.born_tail_stamp));
            assert(f.born_tail_stamp != write_stamp);
            if gx != g_old {
                assert(state.generations[gx] == prior_state.generations[gx]);
            }
        }
    };
    assert(active_gen_valid(key, *state)) by {
        assert(RESIZING == 1) by (compute);
        head_covered_at(prior_tails, prior_tail, head, head.tip());
        let covering = choose |t: nat| #![trigger prior_tails.positions()[t]]
            prior_tails.positions().contains_key(t) && prior_tail.hist().value(t) & RESIZING == 0
            && head.positions()[head.tip()] <= prior_tails.positions()[t]
            && head.word().hist().thread_view(head.tip()).contains(prior_tail.hist().thread_view(t));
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
    assert(tail_views_valid(key, *state)) by {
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

/// Commits a consumer head Release store inside `mp_publish_head_shared`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_head_release<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked consumer_tok: &mut ConsumerHeadTok,
    tracked covering_read: &TailRead,
    value: i64,
    pos: int,
    before: ThreadView,
    after: ThreadView,
    write: StoreData,
    tracked witness: &mut LiveWitness<T, S>,
)
    requires
        live_inv(key, prior_state),
        *old(state) == (LiveState { head: old(state).head, ..prior_state }),
        key.observer == witness_id(*old(witness)),
        old(witness).is_some() ==> prior_state.auth.unwrap()@ == old(witness).unwrap()@,
        old(consumer_tok).id() == key.consumer_id,
        observations::issued(*covering_read, key.tail_reads),
        covering_read.1@.0.observation().ticket & RESIZING == 0,
        pos <= covering_read.1@.1,
        before.contains(covering_read.1@.0.observation().seen),
        pos <= 2 * old(consumer_tok)@.gen_consumed,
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
        witness_id(*final(witness)) == witness_id(*old(witness)),
        final(consumer_tok).id() == key.consumer_id,
        final(consumer_tok)@ == (ConsumerHeadState {
            head_tip: write.timestamp, head_pos: pos, head_view: after, ..old(consumer_tok)@
        }),
        old(witness).is_some() ==> final(witness).unwrap()@ == final(state).snapshot(key),
{
    reveal(live_inv);
    let ghost head_after = HeadRight::from_parts(state.head);
    state.consumer_auth.agree(consumer_tok);
    observations::authenticate_word(
        &state.tail_reads, &state.tail_reads_inst, covering_read,
        state.tail, state.tails@.positions(), before,
    );
    let ghost covering = covering_read.1@.0.observation().stamp;
    ThreadView::contains_strict_contains(write.message_view, before);
    ThreadView::contains_trans(write.message_view, before, covering_read.1@.0.observation().seen);
    ThreadView::contains_trans(write.message_view, covering_read.1@.0.observation().seen,
        covering_read.1@.0.observation().message);
    assert(write.message_view.contains(state.tail.hist().thread_view(covering)));

    let ghost prior_head = HeadRight::from_parts(prior_state.head);
    head_append_keeps(
        state.tails@, state.tail, prior_head, head_after, value, write.timestamp, write.message_view, covering,
    );
    observations::preserve_word(
        state.head_reads, state.head_reads_inst, prior_head.word(), prior_head.positions(),
        head_after.word(), head_after.positions(), value, write.timestamp, write.message_view, pos,
    );
    state.consumer_auth.update(consumer_tok, ConsumerHeadState {
        head_tip: write.timestamp,
        head_pos: pos,
        head_view: after,
        ..prior_state.consumer_auth@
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
    assert(active_gen_valid(key, *state)) by {
        if state.tail.hist().value(state.tails@.tip()) & RESIZING == 0 {
            let g = state.ledger@.generation_at(state.tails@.tip());
            let eg = GenEntry::from_parts(state.generations[g]);
            let life = Life::from_parts(eg.life);
            let c = prior_state.consumer_auth@;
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
    assert(tail_views_valid(key, *state));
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
}

} // verus!
